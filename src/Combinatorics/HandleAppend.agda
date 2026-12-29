{-# OPTIONS --safe --without-K #-}

-- A product of two handle words is a handle word, up to the group equality.
-- `Handles` is a concrete product of commutators: there is no congruence
-- constructor. Addition of the lengths recurses on the left, so the index
-- `n + suc m` is transported along `n + suc m ≡ suc (n + m)`.

module Combinatorics.HandleAppend where

open import Algebra using (Group)
open import Data.Nat.Base using (_+_)
open import Data.Nat.Properties using (+-identityʳ; +-suc)
open import Data.Product.Base using (Σ; _×_; _,_)
open import Relation.Binary.PropositionalEquality as ≡ using (subst)
open import Combinatorics.Quasimorphism using (comm; Handles; module Handles)

module _ {c ℓ} (G : Group c ℓ) where
  open Group G renaming (_∙_ to _*_)
  open import Relation.Binary.Reasoning.Setoid setoid

  -- Induction on the second handle word.
  handles-++ : ∀ {n m g k} →
               Handles G n g → Handles G m k →
               Σ Carrier (λ p → p ≈ g * k × Handles G (n + m) p)
  handles-++ {n = n} {g = g} h Handles.nil =
    g , sym (identityʳ g) , subst (λ i → Handles G i g) (≡.sym (+-identityʳ n)) h
  handles-++ {n = n} {g = g} h (Handles.snoc {n = m} {g = k} a b hk)
    with handles-++ h hk
  ... | p , eq , hp =
    p * comm G a b
    , (begin
         p * comm G a b        ≈⟨ ∙-congʳ eq ⟩
         (g * k) * comm G a b  ≈⟨ assoc _ _ _ ⟩
         g * (k * comm G a b)  ∎)
    , subst (λ i → Handles G i (p * comm G a b)) (≡.sym (+-suc n m))
        (Handles.snoc a b hp)
