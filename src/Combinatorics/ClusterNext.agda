{-# OPTIONS --safe --without-K #-}
-- Existence of the joining rule of a stage.
--
-- Every cluster picks the last name, in the order of the stage, among its own and those of the heavy neighbours
-- that stay (`Combinatorics.ClusterMerge.Rule`). The rule refers to the choices of the later names only, so it is
-- solved from the last name backwards. This is the Lean `nextName` (abc-lean, SurfaceMap/Division.lean), where
-- it is a well-founded recursion; here it is an induction on the number of names processed.
open import Data.Nat.Base using (ℕ)

module Combinatorics.ClusterNext (nN : ℕ) where

open import Data.Nat.Base using (zero; suc; _+_; _*_; _∸_; _≤_; _<_; z≤n; s≤s)
open import Data.Nat.Properties as ℕP using (<-irrefl; <-trans; <-≤-trans; ≤-<-trans; <⇒≤; _≟_; _<?_; ∸-monoʳ-<; m+[n∸m]≡n; +-monoˡ-≤)
open import Data.Fin.Base using (Fin; toℕ)
open import Data.Fin.Properties using (toℕ<n; any?; toℕ-injective)
import Data.Fin.Properties
open import Data.Bool.Base using (Bool; true; false)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂; ∃-syntax)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Nullary.Decidable using (Dec; yes; no; _⊎?_; _×?_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; sym; trans; subst; subst₂)
open import Relation.Binary.Definitions using (tri<; tri≈; tri>)
open import Combinatorics.ClusterMerge using (module Stage)
open Stage nN

true≢false : true ≡ false → ⊥
true≢false ()

-- Prec s is a strict total order on names, decreasing in the rank, which counts the names that come later.
module Order (s : ℕ) where
  irrefl : ∀ {x} → Prec s x x → ⊥
  irrefl (inj₁ (_ , p)) = <-irrefl refl p
  irrefl (inj₂ (_ , p)) = <-irrefl refl p

  trans' : ∀ {x y z} → Prec s x y → Prec s y z → Prec s x z
  trans' (inj₁ (e , p)) (inj₁ (_ , q)) = inj₁ (e , <-trans p q)
  trans' (inj₁ (e , p)) (inj₂ (e' , q)) = ⊥-elim (true≢false (trans (sym e) e'))
  trans' (inj₂ (e , p)) (inj₁ (e' , q)) = ⊥-elim (true≢false (trans (sym e') e))
  trans' (inj₂ (e , p)) (inj₂ (_ , q)) = inj₂ (e , <-trans q p)

  asym : ∀ {x y} → Prec s x y → Prec s y x → ⊥
  asym p q = irrefl (trans' p q)

  total : ∀ {x y : N} → (x ≡ y → ⊥) → Prec s x y ⊎ Prec s y x
  total {x} {y} ne with <-cmp-fin x y | even-cases s
    where
      <-cmp-fin : (x y : N) → toℕ x < toℕ y ⊎ (toℕ y < toℕ x ⊎ x ≡ y)
      <-cmp-fin x y with ℕP.<-cmp (toℕ x) (toℕ y)
      ... | tri< a _ _ = inj₁ a
      ... | tri≈ _ b _ = inj₂ (inj₂ (toℕ-injective b))
      ... | tri> _ _ c = inj₂ (inj₁ c)
  ... | inj₁ a | inj₁ h = inj₁ (inj₁ (h , a))
  ... | inj₁ a | inj₂ h = inj₂ (inj₂ (h , a))
  ... | inj₂ (inj₁ c) | inj₁ h = inj₂ (inj₁ (h , c))
  ... | inj₂ (inj₁ c) | inj₂ h = inj₁ (inj₂ (h , c))
  ... | inj₂ (inj₂ q) | _ = ⊥-elim (ne q)

  prec-dec : ∀ x y → Dec (Prec s x y)
  prec-dec x y with even-cases s
  ... | inj₁ h with toℕ x ℕP.<? toℕ y
  ...   | yes p = yes (inj₁ (h , p))
  ...   | no ¬p = no λ { (inj₁ (_ , p)) → ¬p p ; (inj₂ (e , _)) → true≢false (trans (sym h) e) }
  prec-dec x y | inj₂ h with toℕ y ℕP.<? toℕ x
  ...   | yes p = yes (inj₂ (h , p))
  ...   | no ¬p = no λ { (inj₁ (e , _)) → true≢false (trans (sym e) h) ; (inj₂ (_ , p)) → ¬p p }

  rk : Bool → N → ℕ
  rk true x = nN ∸ suc (toℕ x)
  rk false x = toℕ x

  rank : N → ℕ
  rank x = rk (even? s) x

  rank-prec : ∀ {x y} → Prec s x y → rank y < rank x
  rank-prec {x} {y} (inj₁ (e , p)) = subst₂ _<_ (sym (cong (λ b → rk b y) e)) (sym (cong (λ b → rk b x) e)) (∸-monoʳ-< (s≤s p) (toℕ<n y))
  rank-prec {x} {y} (inj₂ (e , p)) = subst₂ _<_ (sym (cong (λ b → rk b y) e)) (sym (cong (λ b → rk b x) e)) p

  rank-lt : ∀ x → rank x < nN
  rank-lt x with even-cases s
  ... | inj₂ h = subst (_< nN) (sym (cong (λ b → rk b x) h)) (toℕ<n x)
  ... | inj₁ h = subst (_< nN) (sym (cong (λ b → rk b x) h))
                   (subst (suc (nN ∸ suc (toℕ x)) ≤_) (m+[n∸m]≡n (toℕ<n x)) (+-monoˡ-≤ (nN ∸ suc (toℕ x)) (s≤s z≤n)))

  -- A maximal element of a decidable set, above a given element.
  max-exists : (Q : N → Set) → (∀ m → Dec (Q m)) → ∀ k x → rank x < k → Q x →
               ∃[ y ] Q y × (y ≡ x ⊎ Prec s x y) × (∀ m → Q m → Prec s y m → ⊥)
  max-exists Q dec zero x ()
  max-exists Q dec (suc k) x lt qx with any? {P = λ m → Q m × Prec s x m} (λ m → dec m ×? prec-dec x m)
  ... | no none = x , qx , inj₁ refl , λ m qm p → none (m , qm , p)
  ... | yes (m , qm , p) with max-exists Q dec k m (<-≤-trans (rank-prec p) (ℕP.≤-pred lt)) qm
  ...   | y , qy , rel , mx = y , qy , inj₂ (via rel) , mx
    where via : (y ≡ m ⊎ Prec s m y) → Prec s x y
          via (inj₁ refl) = p
          via (inj₂ q) = trans' p q

module Build (G : ℕ) (vc : N → ℕ) (e : Mat) (s : ℕ) where
  open Order s

  Hv : N → N → Set
  Hv = Heavy G vc e

  -- The rule at a name n, with the choices of the later names only.
  record Core (n : N) (f : N → N) : Set where
    field
      mem'  : f n ≡ n ⊎ (Prec s n (f n) × f (f n) ≡ f n × Hv n (f n))
      last' : ∀ m → Prec s n m → f m ≡ m → Hv n m → Prec s (f n) m → ⊥

  Inv : ℕ → (N → N) → Set
  Inv k f = ∀ n → rank n < k → Core n f

  -- The last name among n and the later heavy neighbours that stay.
  record Pick (n : N) (f : N → N) (y : N) : Set where
    field
      mem'  : y ≡ n ⊎ (Prec s n y × f y ≡ y × Hv n y)
      last' : ∀ m → Prec s n m → f m ≡ m → Hv n m → Prec s y m → ⊥

  pick : ∀ n f → ∃[ y ] Pick n f y
  pick n f with max-exists Q dec (suc (rank n)) n (ℕP.n<1+n _) (inj₁ refl)
    where
      Q : N → Set
      Q m = m ≡ n ⊎ (Prec s n m × f m ≡ m × Hv n m)
      dec : ∀ m → Dec (Q m)
      dec m = (m Data.Fin.Properties.≟ n) ⊎? (prec-dec n m ×? ((f m Data.Fin.Properties.≟ m) ×? (mass G vc e n ℕP.<? 48 * G * e n m)))
  ... | y , qy , rel , mx = y , record { mem' = qy ; last' = λ m p fm hm q → mx m (inj₂ (p , fm , hm)) q }

  -- One more name is processed: the rank k joins the names that satisfy the rule.
  step : ∀ k f → Inv k f → ∃[ f' ] Inv (suc k) f'
  step k f inv = f' , inv'
    where
      f' : N → N
      f' n with rank n ℕP.≟ k
      ... | yes _ = proj₁ (pick n f)
      ... | no _ = f n

      f'-lt : ∀ n → rank n < k → f' n ≡ f n
      f'-lt n lt with rank n ℕP.≟ k
      ... | yes p = ⊥-elim (<-irrefl p lt)
      ... | no _ = refl

      f'-eq : ∀ n → rank n ≡ k → f' n ≡ proj₁ (pick n f)
      f'-eq n h with rank n ℕP.≟ k
      ... | yes _ = refl
      ... | no ¬h = ⊥-elim (¬h h)

      old : ∀ n → rank n < k → Core n f' 
      old n lt = record { mem' = mem1 ; last' = last1 }
        where
          C = inv n lt
          eqn : f' n ≡ f n
          eqn = f'-lt n lt
          mem1 : f' n ≡ n ⊎ (Prec s n (f' n) × f' (f' n) ≡ f' n × Hv n (f' n))
          mem1 with Core.mem' C
          ... | inj₁ p = inj₁ (trans eqn p)
          ... | inj₂ (pr , ff , hv) =
                inj₂ (subst (Prec s n) (sym eqn) pr
                     , trans (cong f' eqn) (trans (f'-lt (f n) (<-trans (rank-prec pr) lt)) (trans ff (sym eqn)))
                     , subst (Hv n) (sym eqn) hv)
          last1 : ∀ m → Prec s n m → f' m ≡ m → Hv n m → Prec s (f' n) m → ⊥
          last1 m p fm hm q = Core.last' C m p (trans (sym (f'-lt m r)) fm) hm (subst (λ x → Prec s x m) eqn q)
            where r = <-trans (rank-prec p) lt

      new : ∀ n → rank n ≡ k → Core n f'
      new n h = record { mem' = mem1 ; last' = last1 }
        where
          y = proj₁ (pick n f)
          P = proj₂ (pick n f)
          eqn : f' n ≡ y
          eqn = f'-eq n h
          mem1 : f' n ≡ n ⊎ (Prec s n (f' n) × f' (f' n) ≡ f' n × Hv n (f' n))
          mem1 with Pick.mem' P
          ... | inj₁ p = inj₁ (trans eqn p)
          ... | inj₂ (pr , fy , hv) =
                inj₂ (subst (Prec s n) (sym eqn) pr
                     , trans (cong f' eqn) (trans (f'-lt y (subst (rank y <_) h (rank-prec pr))) (trans fy (sym eqn)))
                     , subst (Hv n) (sym eqn) hv)
          last1 : ∀ m → Prec s n m → f' m ≡ m → Hv n m → Prec s (f' n) m → ⊥
          last1 m p fm hm q = Pick.last' P m p (trans (sym (f'-lt m r)) fm) hm (subst (λ x → Prec s x m) eqn q)
            where r = subst (rank m <_) h (rank-prec p)

      inv' : Inv (suc k) f'
      inv' n lt with ℕP.m≤n⇒m<n∨m≡n (ℕP.≤-pred lt)
      ... | inj₁ lt' = old n lt'
      ... | inj₂ h = new n h

  build : ∀ k → ∃[ f ] Inv k f
  build zero = (λ n → n) , λ n ()
  build (suc k) = step k (proj₁ (build k)) (proj₂ (build k))

  -- The joining rule of the stage s exists.
  exists-rule : ∃[ next ] Rule G vc e s next
  exists-rule = f , record { mem = mem1 ; last = last1 }
    where
      f = proj₁ (build nN)
      C : ∀ n → Core n f
      C n = proj₂ (build nN) n (rank-lt n)

      mem1 : ∀ n → f n ≡ n ⊎ (f (f n) ≡ f n × Hv n (f n))
      mem1 n with Core.mem' (C n)
      ... | inj₁ p = inj₁ p
      ... | inj₂ (_ , ff , hv) = inj₂ (ff , hv)

      -- The choice of n is n itself or comes later.
      self : ∀ n → Prec s (f n) n → ⊥
      self n q with Core.mem' (C n)
      ... | inj₁ p = irrefl (subst (λ x → Prec s x n) p q)
      ... | inj₂ (pr , _) = asym pr q

      last1 : ∀ n m → (m ≡ n ⊎ (f m ≡ m × Hv n m)) → Prec s (f n) m → ⊥
      last1 n m (inj₁ refl) q = self n q
      last1 n m (inj₂ (fm , hm)) q with Stage.eq-dec nN m n
      ... | inj₁ refl = self n q
      ... | inj₂ ne with total ne
      ...   | inj₂ pnm = Core.last' (C n) m pnm fm hm q
      ...   | inj₁ pmn with Core.mem' (C n)
      ...     | inj₁ p = asym pmn (subst (λ x → Prec s x m) p q)
      ...     | inj₂ (pr , _) = asym pmn (trans' pr q)
