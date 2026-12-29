{-# OPTIONS --safe --without-K #-}

-- The free group on reduced words over letters with an involution.
--
-- Letters carry a decidable equality and an involution `flip` (the
-- inverse of a generator).  A word is reduced when no letter is followed
-- by its flip.  Multiplication cancels at the junction: `mulL` pushes the
-- letters of the left factor one by one onto the right factor.  The
-- carrier is the type of reduced words, with equality of the underlying
-- lists.  Associativity follows from `push-mul`; the inverse of a word
-- is its reverse with every letter flipped.
--
-- Reference: D. L. Johnson, Presentations of Groups, 2nd ed., CUP 1997,
-- ch. 2 (normal form for free groups).

module Combinatorics.FreeWord where

open import Algebra using (Group)
open import Algebra.Structures using (IsGroup; IsMonoid; IsSemigroup; IsMagma)
open import Relation.Binary using (IsEquivalence)
open import Function using (_∘_; id)
open import Data.List using (List; []; _∷_; _++_; reverse; map)
open import Data.List.Properties using (++-assoc; ++-identityʳ; map-++; reverse-++; reverse-involutive; unfold-reverse; reverse-map; map-∘; map-id; map-cong)
open import Data.Product using (Σ; _,_; proj₁; proj₂)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Nullary using (Dec; yes; no; ¬_)
open import Relation.Binary using (DecidableEquality)
open import Relation.Binary.PropositionalEquality
  using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst)

module Words {L : Set} (_≟_ : DecidableEquality L) (flip : L → L)
         (flip-flip : ∀ a → flip (flip a) ≡ a) where

  data Red : List L → Set where
    nil  : Red []
    sing : ∀ {a} → Red (a ∷ [])
    cons : ∀ {a b l} → b ≢ flip a → Red (b ∷ l) → Red (a ∷ b ∷ l)

  red-tail : ∀ {a l} → Red (a ∷ l) → Red l
  red-tail sing = nil
  red-tail (cons _ r) = r

  -- push a l: cons a, cancelling against a head equal to flip a
  pushD : (a b : L) → List L → Dec (b ≡ flip a) → List L
  pushD a b l (yes _) = l
  pushD a b l (no _)  = a ∷ b ∷ l

  push : L → List L → List L
  push a [] = a ∷ []
  push a (b ∷ l) = pushD a b l (b ≟ flip a)

  mulL : List L → List L → List L
  mulL [] h = h
  mulL (a ∷ g) h = push a (mulL g h)

  invL : List L → List L
  invL g = reverse (map flip g)

  private
    pushD-no : ∀ {a b l} (d : Dec (b ≡ flip a)) → b ≢ flip a → pushD a b l d ≡ a ∷ b ∷ l
    pushD-no (yes p) n = ⊥-elim (n p)
    pushD-no (no _) n = refl

    pushD-yes : ∀ {a b l} (d : Dec (b ≡ flip a)) → b ≡ flip a → pushD a b l d ≡ l
    pushD-yes (yes _) p = refl
    pushD-yes (no n) p = ⊥-elim (n p)

  push-red : ∀ {a l} → Red l → Red (push a l)
  push-red {a} nil = sing
  push-red {a} (sing {b}) = go (b ≟ flip a)
    where go : (d : Dec (b ≡ flip a)) → Red (pushD a b [] d)
          go (yes _) = nil
          go (no n) = cons n sing
  push-red {a} (cons {b} {c} {l} n r) = go (b ≟ flip a)
    where go : (d : Dec (b ≡ flip a)) → Red (pushD a b (c ∷ l) d)
          go (yes _) = r
          go (no m) = cons m (cons n r)

  mulL-red : ∀ {h} g → Red h → Red (mulL g h)
  mulL-red [] r = r
  mulL-red (a ∷ g) r = push-red (mulL-red g r)

  push-cancel : ∀ a l → push (flip a) (a ∷ l) ≡ l
  push-cancel a l = pushD-yes (a ≟ flip (flip a)) (sym (flip-flip a))

  push-cons : ∀ {a l} → Red (a ∷ l) → push a l ≡ a ∷ l
  push-cons sing = refl
  push-cons (cons n _) = pushD-no (_ ≟ _) n

  -- cancelling twice returns a reduced word
  push-push : ∀ {y} a → Red y → push a (push (flip a) y) ≡ y
  push-push {[]} a nil = pushD-yes (flip a ≟ flip a) refl
  push-push {c ∷ y} a r = go (c ≟ flip (flip a))
    where
    go : (d : Dec (c ≡ flip (flip a))) → push a (pushD (flip a) c y d) ≡ c ∷ y
    go (yes p) = subst (λ t → push a y ≡ t ∷ y) (sym q)
                       (push-cons (subst (λ t → Red (t ∷ y)) q r))
      where q = trans p (flip-flip a)
    go (no n) = pushD-yes (flip a ≟ flip a) refl

  -- the pushed word multiplies as pushing the product
  push-mul : ∀ {k x} a → Red x → Red k → mulL (push a x) k ≡ push a (mulL x k)
  push-mul {x = []} a nil rk = refl
  push-mul {k} {b ∷ x} a rx rk = go (b ≟ flip a)
    where
    go : (d : Dec (b ≡ flip a)) → mulL (pushD a b x d) k ≡ push a (push b (mulL x k))
    go (no n) = refl
    go (yes p) = sym (trans (cong (λ t → push a (push t (mulL x k))) p)
                            (push-push a (mulL-red x rk)))

  mulL-assoc : ∀ g {h k} → Red h → Red k → mulL (mulL g h) k ≡ mulL g (mulL h k)
  mulL-assoc [] rh rk = refl
  mulL-assoc (a ∷ g) rh rk =
    trans (push-mul a (mulL-red g rh) rk) (cong (push a) (mulL-assoc g rh rk))

  mulL-++ : ∀ g g' h → mulL (g ++ g') h ≡ mulL g (mulL g' h)
  mulL-++ [] g' h = refl
  mulL-++ (a ∷ g) g' h = cong (push a) (mulL-++ g g' h)

  mulL-idʳ : ∀ {g} → Red g → mulL g [] ≡ g
  mulL-idʳ nil = refl
  mulL-idʳ {a ∷ g} r = trans (cong (push a) (mulL-idʳ (red-tail r))) (push-cons r)

  mulL-invˡ : ∀ g → mulL (invL g) g ≡ []
  mulL-invˡ [] = refl
  mulL-invˡ (a ∷ g) =
    trans (cong (λ t → mulL t (a ∷ g)) (unfold-reverse (flip a) (map flip g)))
      (trans (mulL-++ (invL g) (flip a ∷ []) (a ∷ g))
        (trans (cong (mulL (invL g)) (push-cancel a g)) (mulL-invˡ g)))

  invL-invL : ∀ g → invL (invL g) ≡ g
  invL-invL g =
    trans (cong reverse (reverse-map flip (map flip g)))
      (trans (reverse-involutive (map flip (map flip g)))
        (trans (sym (map-∘ g)) (trans (map-cong flip-flip g) (map-id g))))

  invL-cons : ∀ a g → invL (a ∷ g) ≡ invL g ++ (flip a ∷ [])
  invL-cons a g = unfold-reverse (flip a) (map flip g)

  red-snoc : ∀ l {a x} → Red (l ++ a ∷ []) → x ≢ flip a → Red (l ++ a ∷ x ∷ [])
  red-snoc [] _ n = cons n sing
  red-snoc (b ∷ []) (cons m _) n = cons m (cons n sing)
  red-snoc (b ∷ c ∷ l) (cons m r) n = cons m (red-snoc (c ∷ l) r n)

  invL-red : ∀ {g} → Red g → Red (invL g)
  invL-red nil = nil
  invL-red sing = sing
  invL-red {a ∷ b ∷ l} (cons n r) =
    subst Red (sym (trans (invL-cons a (b ∷ l))
                          (trans (cong (_++ flip a ∷ []) (invL-cons b l)) (++-assoc (invL l) _ _))))
      (red-snoc (invL l) (subst Red (invL-cons b l) (invL-red r))
        (λ p → n (trans (sym (flip-flip b)) (sym p))))

  red-prefix : ∀ p {q} → Red (p ++ q) → Red p
  red-prefix [] _ = nil
  red-prefix (b ∷ []) _ = sing
  red-prefix (b ∷ c ∷ p) (cons n r) = cons n (red-prefix (c ∷ p) r)

  red-suffix : ∀ p {q} → Red (p ++ q) → Red q
  red-suffix [] r = r
  red-suffix (b ∷ p) r = red-suffix p (red-tail r)

  -- joining two reduced words whose adjacent letters do not cancel
  red-join : ∀ p {x y q} → Red (p ++ x ∷ []) → Red (y ∷ q) → y ≢ flip x →
             Red (p ++ x ∷ y ∷ q)
  red-join [] _ r n = cons n r
  red-join (b ∷ []) (cons m _) r n = cons m (cons n r)
  red-join (b ∷ c ∷ p) (cons m r') r n = cons m (red-join (c ∷ p) r' r n)

  mulL-append : ∀ p {q} → Red (p ++ q) → mulL p q ≡ p ++ q
  mulL-append [] r = refl
  mulL-append (a ∷ p) r = trans (cong (push a) (mulL-append p (red-tail r))) (push-cons r)

  cancel-prefix : ∀ y z → mulL (invL y) (y ++ z) ≡ z
  cancel-prefix [] z = refl
  cancel-prefix (b ∷ y) z =
    trans (cong (λ t → mulL t (b ∷ y ++ z)) (invL-cons b y))
      (trans (mulL-++ (invL y) (flip b ∷ []) (b ∷ y ++ z))
        (trans (cong (mulL (invL y)) (push-cancel b (y ++ z))) (cancel-prefix y z)))

  -- longest common beginning of l and m: l = y ++ x, m = y ++ z
  data Cancel (l m : List L) : Set where
    cancel : ∀ x y z → l ≡ y ++ x → m ≡ y ++ z → Red (invL x ++ z) → Cancel l m

  exists-cancel : ∀ l {m} → Red (invL l) → Red m → Cancel l m
  exists-cancel [] _ rm = cancel [] [] _ refl refl rm
  exists-cancel (a ∷ l) {m} hl rm = step m rm (invL-cons a l)
    where
    hl' : Red (invL l ++ flip a ∷ [])
    hl' = subst Red (invL-cons a l) hl

    step : ∀ m → Red m → invL (a ∷ l) ≡ invL l ++ flip a ∷ [] → Cancel (a ∷ l) m
    step [] rm' _ = cancel (a ∷ l) [] [] refl refl (subst Red (sym (++-identityʳ (invL (a ∷ l)))) hl)
    step (c ∷ m') rm' _ = go (c ≟ a)
      where
      go : Dec (c ≡ a) → Cancel (a ∷ l) (c ∷ m')
      go (yes p) with exists-cancel l (red-prefix (invL l) hl') (red-tail (subst (λ t → Red (t ∷ m')) p rm'))
      ... | cancel x y z el em r = cancel x (a ∷ y) z (cong (a ∷_) el)
                                     (trans (cong (_∷ m') p) (cong (a ∷_) em)) r
      go (no n) = cancel (a ∷ l) [] (c ∷ m') refl refl
        (subst Red (sym (trans (cong (_++ c ∷ m') (invL-cons a l)) (++-assoc (invL l) _ _)))
          (red-join (invL l) hl' rm' (λ p → n (trans p (flip-flip a)))))

  FreeGroup : Group _ _
  FreeGroup = record
    { Carrier = Σ (List L) Red
    ; _≈_ = λ x y → proj₁ x ≡ proj₁ y
    ; _∙_ = λ x y → mulL (proj₁ x) (proj₁ y) , mulL-red (proj₁ x) (proj₂ y)
    ; ε = [] , nil
    ; _⁻¹ = λ x → invL (proj₁ x) , invL-red (proj₂ x)
    ; isGroup = record
      { isMonoid = record
        { isSemigroup = record
          { isMagma = record
            { isEquivalence = record { refl = refl ; sym = sym ; trans = trans }
            ; ∙-cong = cong₂ mulL
            }
          ; assoc = λ x y z → mulL-assoc (proj₁ x) (proj₂ y) (proj₂ z)
          }
        ; identity = (λ _ → refl) , (λ x → mulL-idʳ (proj₂ x))
        }
      ; inverse = (λ x → mulL-invˡ (proj₁ x))
                , (λ x → trans (cong (λ t → mulL t (invL (proj₁ x))) (sym (invL-invL (proj₁ x)))) (mulL-invˡ (invL (proj₁ x))))
      ; ⁻¹-cong = cong invL
      }
    }
