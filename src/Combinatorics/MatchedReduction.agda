{-# OPTIONS --safe --without-K #-}

-- Every matched word reduces by planar chords and crossing pairs.
--
-- A word over darts is matched when each dart occurs once and the partner `fl d` of every
-- letter d occurs too (`Closed`).  The relation `Reduces` of `Combinatorics.ChordReduction`
-- deletes a crossing pair only at the start of a word.  Here the crossing step has a prefix P:
--   P x A y B x⁻¹ C y⁻¹ E  ↦  P C B A E.
-- It is the same step, since the value of the word is (value of P)·(value of the rest)·[a,b].
-- Every nonempty matched word has an adjacent pair d (fl d), or a crossing pair, and removing the
-- two or four letters leaves a matched word.  Hence `matched-reduces`: every matched word has a
-- trace `Reduces n w` for some n.  The number n of crossing steps is not claimed to be minimal.
--
-- Reference: J. R. Munkres, Elements of Algebraic Topology, §§ 4–6 (normal form of a surface word).

open import Data.List.Base using (List)
open import Relation.Binary.Definitions using (DecidableEquality)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)

module Combinatorics.MatchedReduction {D : Set} (_≟_ : DecidableEquality D) (fl : D → D)
  (fl-inv : ∀ d → fl (fl d) ≡ d) (fl-free : ∀ d → fl d ≢ d) where

open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using (List; []; _∷_; _++_; length)
open import Data.List.Properties using (++-assoc; length-++)
open import Data.List.Membership.Propositional using (_∈_; find; lose)
open import Data.List.Membership.Propositional.Properties using (∈-∃++; ∈-++⁺ʳ; ∈-++⁺ˡ; ∈-++⁻)
open import Data.List.Membership.DecPropositional _≟_ using (_∈?_)
open import Data.List.Relation.Unary.Any as Any using (Any; here; there; any?)
open import Data.List.Relation.Unary.All as All using (All; []; _∷_)
open import Data.List.Relation.Unary.All.Properties using (++⁻ˡ; ++⁻ʳ)
open import Data.List.Relation.Unary.AllPairs using (AllPairs; _∷_; [])
open import Data.List.Relation.Unary.Unique.Propositional using (Unique)
import Data.List.Relation.Unary.Unique.Setoid.Properties as USP
open import Data.List.Relation.Binary.Permutation.Propositional using (_↭_; refl; prep; ↭-sym; ↭-trans; ↭-reflexive; ↭⇒↭ₛ′)
open import Data.List.Relation.Binary.Permutation.Propositional.Properties
  using (shift; ++-comm; ++⁺ˡ; ++⁺ʳ; ↭-length; ∈-resp-↭)
import Data.List.Relation.Binary.Permutation.Setoid.Properties as PSP
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _≤_; _<_; z≤n; s≤s)
open import Data.Nat.Properties using (≤-trans; m≤n+m; m≤m+n; +-suc; +-monoˡ-≤)
open import Data.Nat.Induction using (<-rec)
open import Data.Product.Base using (Σ; _×_; _,_; ∃)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality
  using (refl; sym; trans; cong; subst; setoid; isEquivalence)
open import Relation.Nullary using (Dec; yes; no; ¬_)

------------------------------------------------------------------------
-- Traces with a prefix in the crossing step

data Reduces : ℕ → List D → Set where
  nil   : Reduces 0 []
  adj   : ∀ {n A C} d → Reduces n (A ++ C) → Reduces n (A ++ d ∷ fl d ∷ C)
  cross : ∀ {n} P x y A B C E → Reduces n (P ++ C ++ B ++ A ++ E) →
          Reduces (suc n) (P ++ x ∷ A ++ y ∷ B ++ fl x ∷ C ++ fl y ∷ E)

------------------------------------------------------------------------
-- Matched words

record Closed (w : List D) : Set where
  field
    uniq : Unique w
    clos : ∀ {z} → z ∈ w → fl z ∈ w

open Closed

uniq-split : ∀ (a b : List D) → Unique (a ++ b) →
             Unique a × Unique b × (∀ {z} → z ∈ a → z ∈ b → ⊥)
uniq-split [] b u = [] , u , λ ()
uniq-split (z ∷ a) b (p ∷ u) with uniq-split a b u
... | ua , ub , dj = ++⁻ˡ a p ∷ ua , ub , λ { (here refl) zb → All.lookup (++⁻ʳ a p) zb refl
                                              ; (there za) zb → dj za zb }

-- Removing a fl-closed set of letters from a matched word leaves a matched word.
closed-rest : ∀ {w ds rest : List D} → Closed w → w ↭ ds ++ rest → (∀ {d} → d ∈ ds → fl d ∈ ds) →
              Closed rest
closed-rest {w} {ds} {rest} cw p cds = record { uniq = ur ; clos = cl }
  where
  u : Unique (ds ++ rest)
  u = PSP.Unique-resp-↭ (setoid D) (↭⇒↭ₛ′ isEquivalence p) (uniq cw)
  ur : Unique rest
  ur with uniq-split ds rest u
  ... | _ , x , _ = x
  cl : ∀ {z} → z ∈ rest → fl z ∈ rest
  cl {z} zr with ∈-resp-↭ p (clos cw (∈-resp-↭ (↭-sym p) (∈-++⁺ʳ ds zr)))
  ... | q = go (split q)
    where
    split : fl z ∈ ds ++ rest → fl z ∈ ds ⊎ fl z ∈ rest
    split = ∈-++⁻ ds
    go : fl z ∈ ds ⊎ fl z ∈ rest → fl z ∈ rest
    go (inj₂ r) = r
    go (inj₁ d) with uniq-split ds rest u
    ... | _ , _ , dj = ⊥-elim (dj (subst (_∈ ds) (fl-inv z) (cds d)) zr)

------------------------------------------------------------------------
-- One reduction step

data Step : ℕ → List D → List D → Set where
  adj-step : ∀ {w w'} P d Q → w ≡ P ++ d ∷ fl d ∷ Q → w' ≡ P ++ Q → Step 0 w w'
  cross-step : ∀ {w w'} P x y A B C E →
    w ≡ P ++ x ∷ A ++ y ∷ B ++ fl x ∷ C ++ fl y ∷ E → w' ≡ P ++ C ++ B ++ A ++ E →
    Step 1 w w'

step-reduces : ∀ {k n w w'} → Step k w w' → Reduces n w' → Reduces (k + n) w
step-reduces (adj-step P d Q refl refl) r = adj {A = P} d r
step-reduces (cross-step P x y A B C E refl refl) r = cross P x y A B C E r

-- The deleted letters, closed under fl.
step-ds : ∀ {k w w'} → Step k w w' →
  Σ (List D) λ ds → w ↭ ds ++ w' × (∀ {d} → d ∈ ds → fl d ∈ ds) × 1 ≤ length ds
step-ds (adj-step {w} {w'} P d Q refl refl) =
  d ∷ fl d ∷ [] ,
  ↭-trans (shift d P (fl d ∷ Q)) (prep d (shift (fl d) P Q)) ,
  (λ { (here refl) → there (here refl)
     ; (there (here refl)) → here (fl-inv _) ; (there (there ())) }) , s≤s z≤n
step-ds (cross-step P x y A B C E refl refl) =
  x ∷ y ∷ fl x ∷ fl y ∷ [] , perm ,
  (λ { (here refl) → there (there (here refl))
     ; (there (here refl)) → there (there (there (here refl)))
     ; (there (there (here refl))) → here (fl-inv _)
     ; (there (there (there (here refl)))) → there (here (fl-inv _))
     ; (there (there (there (there ())))) }) , s≤s z≤n
  where
  -- peel the four letters in order of occurrence
  p1 : P ++ x ∷ A ++ y ∷ B ++ fl x ∷ C ++ fl y ∷ E ↭ x ∷ (P ++ A ++ y ∷ B ++ fl x ∷ C ++ fl y ∷ E)
  p1 = shift x P _
  e2 : P ++ A ++ y ∷ B ++ fl x ∷ C ++ fl y ∷ E ≡ (P ++ A) ++ y ∷ B ++ fl x ∷ C ++ fl y ∷ E
  e2 = sym (++-assoc P A _)
  p2 : P ++ A ++ y ∷ B ++ fl x ∷ C ++ fl y ∷ E ↭ y ∷ ((P ++ A) ++ B ++ fl x ∷ C ++ fl y ∷ E)
  p2 = ↭-trans (↭-reflexive e2) (shift y (P ++ A) _)
  e3 : (P ++ A) ++ B ++ fl x ∷ C ++ fl y ∷ E ≡ ((P ++ A) ++ B) ++ fl x ∷ C ++ fl y ∷ E
  e3 = sym (++-assoc (P ++ A) B _)
  p3 : (P ++ A) ++ B ++ fl x ∷ C ++ fl y ∷ E ↭ fl x ∷ (((P ++ A) ++ B) ++ C ++ fl y ∷ E)
  p3 = ↭-trans (↭-reflexive e3) (shift (fl x) ((P ++ A) ++ B) _)
  e4 : ((P ++ A) ++ B) ++ C ++ fl y ∷ E ≡ (((P ++ A) ++ B) ++ C) ++ fl y ∷ E
  e4 = sym (++-assoc ((P ++ A) ++ B) C _)
  p4 : ((P ++ A) ++ B) ++ C ++ fl y ∷ E ↭ fl y ∷ ((((P ++ A) ++ B) ++ C) ++ E)
  p4 = ↭-trans (↭-reflexive e4) (shift (fl y) (((P ++ A) ++ B) ++ C) E)
  -- reorder the remaining blocks
  blocks : (((P ++ A) ++ B) ++ C) ++ E ↭ P ++ C ++ B ++ A ++ E
  blocks = ↭-trans (↭-reflexive eL) (↭-trans (++⁺ʳ E (++⁺ˡ P mid)) (↭-reflexive eR))
    where
    mid : A ++ B ++ C ↭ C ++ B ++ A
    mid = ↭-trans (++-comm A (B ++ C))
          (↭-trans (++⁺ʳ A (++-comm B C)) (↭-reflexive (++-assoc C B A)))
    eL : (((P ++ A) ++ B) ++ C) ++ E ≡ (P ++ A ++ B ++ C) ++ E
    eL = cong (_++ E) (trans (cong (_++ C) (++-assoc P A B)) (trans (++-assoc P (A ++ B) C) (cong (P ++_) (++-assoc A B C))))
    eR : (P ++ C ++ B ++ A) ++ E ≡ P ++ C ++ B ++ A ++ E
    eR = trans (++-assoc P (C ++ B ++ A) E) (cong (P ++_) (trans (++-assoc C (B ++ A) E) (cong (C ++_) (++-assoc B A E))))
  perm = ↭-trans p1 (prep x (↭-trans p2 (prep y (↭-trans p3 (prep (fl x) (↭-trans p4 (prep (fl y) blocks)))))))

------------------------------------------------------------------------
-- A step in context, and the search for a step

step-ctx : ∀ {k A A'} (L R : List D) → Step k A A' → Step k (L ++ A ++ R) (L ++ A' ++ R)
step-ctx {A = A} L R (adj-step {w' = w'} P d Q refl refl) =
  adj-step (L ++ P) d (Q ++ R)
    (trans (cong (L ++_) (++-assoc P (d ∷ fl d ∷ Q) R)) (sym (++-assoc L P _)))
    (trans (cong (L ++_) (++-assoc P Q R)) (sym (++-assoc L P _)))
step-ctx L R (cross-step P x y A B C E refl refl) =
  cross-step (L ++ P) x y A B C (E ++ R)
    (trans (cong (L ++_) (trans (++-assoc P _ R) (cong (P ++_) (cong (x ∷_) shape))))
           (sym (++-assoc L P _)))
    (trans (cong (L ++_) (trans (++-assoc P _ R) (cong (P ++_) shape')))
           (sym (++-assoc L P _)))
  where
  shape : (A ++ y ∷ B ++ fl x ∷ C ++ fl y ∷ E) ++ R ≡ A ++ y ∷ B ++ fl x ∷ C ++ fl y ∷ E ++ R
  shape = trans (++-assoc A _ R) (cong (A ++_) (cong (y ∷_)
            (trans (++-assoc B _ R) (cong (B ++_) (cong (fl x ∷_)
              (trans (++-assoc C _ R) refl))))))
  shape' : (C ++ B ++ A ++ E) ++ R ≡ C ++ B ++ A ++ E ++ R
  shape' = trans (++-assoc C _ R) (cong (C ++_) (trans (++-assoc B _ R)
             (cong (B ++_) (++-assoc A E R))))

inner-closed : ∀ {x} (A C : List D) → Closed (x ∷ A ++ fl x ∷ C) →
               ¬ Any (λ y → fl y ∈ C) A → Closed A
inner-closed {x} A C cw ¬a = record { uniq = ua ; clos = cl }
  where
  hd : All (x ≢_) (A ++ fl x ∷ C)
  hd with uniq cw
  ... | h ∷ _ = h
  tl : Unique (A ++ fl x ∷ C)
  tl with uniq cw
  ... | _ ∷ t = t
  ua : Unique A
  ua with uniq-split A _ tl
  ... | u , _ = u
  dj : ∀ {z} → z ∈ A → z ∈ fl x ∷ C → ⊥
  dj with uniq-split A _ tl
  ... | _ , _ , d = d
  cl : ∀ {y} → y ∈ A → fl y ∈ A
  cl {y} yA with clos cw (there (∈-++⁺ˡ yA))
  ... | here e = ⊥-elim (dj (subst (_∈ A) (trans (sym (fl-inv y)) (cong fl e)) yA)
                           (here refl))
  ... | there m with ∈-++⁻ A m
  ... | inj₁ m' = m'
  ... | inj₂ (here e) = ⊥-elim (All.lookup hd (∈-++⁺ˡ (subst (_∈ A) (trans (sym (fl-inv y)) (trans (cong fl e) (fl-inv x))) yA)) refl)
  ... | inj₂ (there m') = ⊥-elim (¬a (lose {P = λ y → fl y ∈ _} yA m'))

Find : ℕ → Set
Find n = ∀ x w0 → length (x ∷ w0) ≡ n → Closed (x ∷ w0) →
         Σ ℕ λ k → Σ (List D) λ w' → Step k (x ∷ w0) w'

length-inner : ∀ x (A C : List D) → length A < length (x ∷ A ++ fl x ∷ C)
length-inner x A C rewrite length-++ A {fl x ∷ C} = s≤s (m≤m+n _ _)

find-step : ∀ n → Find n
find-step = <-rec Find go
  where
  go : ∀ n → (∀ {m} → m < n → Find m) → Find n
  go n ih x w0 len cw with clos cw (here refl)
  ... | here e = ⊥-elim (fl-free x e)
  ... | there fx with ∈-∃++ fx
  go n ih x .(A ++ fl x ∷ C) len cw | there fx | A , C , refl with any? (λ y → fl y ∈? C) A
  ... | yes anyp = cross-case A C anyp
    where
    cross-case : ∀ (A C : List D) → Any (λ y → fl y ∈ C) A →
                 Σ ℕ λ k → Σ (List D) λ w' → Step k (x ∷ A ++ fl x ∷ C) w'
    cross-case A C a with find a
    ... | y , yA , fyC with ∈-∃++ yA | ∈-∃++ fyC
    ... | A1 , A2 , refl | C1 , C2 , refl =
          1 , _ , cross-step [] x y A1 A2 C1 C2 (cong (x ∷_) (++-assoc A1 (y ∷ A2) _)) refl
  ... | no ¬a with A | inner-closed A C cw ¬a | length-inner x A C
  ... | [] | _ | _ = 0 , _ , adj-step [] x C refl refl
  ... | a ∷ A0 | cA | lt with ih (subst (length (a ∷ A0) <_) len lt) a A0 refl cA
  ... | k , w'' , st = k , _ , step-ctx (x ∷ []) (fl x ∷ C) st

matched-reduces : ∀ w → Closed w → Σ ℕ λ n → Reduces n w
matched-reduces w = <-rec (λ n → ∀ w → length w ≡ n → Closed w → Σ ℕ λ n → Reduces n w) go (length w) w refl
  where
  go : ∀ n → (∀ {m} → m < n → ∀ w → length w ≡ m → Closed w → Σ ℕ λ n → Reduces n w) →
       ∀ w → length w ≡ n → Closed w → Σ ℕ λ n → Reduces n w
  go n ih [] _ _ = 0 , nil
  go n ih (x ∷ w0) len cw with find-step (length (x ∷ w0)) x w0 refl cw
  ... | k , w' , st with step-ds st
  ... | ds , p , cds , 1≤ds with ih lt w' refl (closed-rest cw p cds)
    where
    eq : length (x ∷ w0) ≡ length ds + length w'
    eq = trans (↭-length p) (length-++ ds)
    lt : length w' < n
    lt = subst (length w' <_) (trans (sym eq) len) (+-monoˡ-≤ (length w') 1≤ds)
  ... | n' , r = k + n' , step-reduces st r
