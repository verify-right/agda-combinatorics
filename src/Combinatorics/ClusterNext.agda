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
