{-# OPTIONS --safe --without-K #-}
-- Every orbit of an injective map on Fin n has a least element.
--
-- Result (`orbit-rep`): for injective π and every x there is r with πʳ x least in its orbit
-- (`Combinatorics.Orbit.Least`). Together with `Combinatorics.Orbit.least-unique` this makes the least element a
-- canonical representative: the number of orbits equals the number of least points (the cycle count of
-- `Combinatorics.OrbitCount`). Proof: choose the minimum of x, πx, …, πⁿx by induction on the length of the list;
-- every iterate coincides with one of them (`iter-reduce`).
--
-- Compare `Arithmetic.CycleDecomposition` (base points through a global period, with an affine application).
module Combinatorics.OrbitRep where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _+_; _<_; _≤_; z≤n)
import Data.Nat.Properties as ℕP
open import Data.Fin.Base using (Fin; toℕ)
open import Data.Product.Base using (∃; _×_; _,_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Function.Definitions using (Injective)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; sym; trans; subst)
open import Combinatorics.Orbit

private variable n : ℕ

split : ∀ {j m} → j ≤ suc m → j ≤ m ⊎ j ≡ suc m
split j≤ with ℕP.m≤n⇒m<n∨m≡n j≤
... | inj₁ j<  = inj₁ (ℕP.≤-pred j<)
... | inj₂ e = inj₂ e

-- A minimum among the first m + 1 iterates.
min-upto : {π : Fin n → Fin n} (m : ℕ) (x : Fin n) →
           ∃ λ r → r ≤ m × ∀ j → j ≤ m → toℕ (iter r π x) ≤ toℕ (iter j π x)
min-upto zero x = 0 , z≤n , λ { zero z≤n → ℕP.≤-refl }
min-upto {π = π} (suc m) x with min-upto {π = π} m x
... | r , r≤m , best with ℕP.≤-total (toℕ (iter r π x)) (toℕ (iter (suc m) π x))
...   | inj₁ le = r , ℕP.m≤n⇒m≤1+n r≤m , λ j j≤ → go j (split j≤)
  where
    go : ∀ j → j ≤ m ⊎ j ≡ suc m → toℕ (iter r π x) ≤ toℕ (iter j π x)
    go j (inj₁ jm) = best j jm
    go .(suc m) (inj₂ refl) = le
...   | inj₂ ge = suc m , ℕP.≤-refl , λ j j≤ → go j (split j≤)
  where
    go : ∀ j → j ≤ m ⊎ j ≡ suc m → toℕ (iter (suc m) π x) ≤ toℕ (iter j π x)
    go j (inj₁ jm) = ℕP.≤-trans ge (best j jm)
    go .(suc m) (inj₂ refl) = ℕP.≤-refl

orbit-rep : {π : Fin n → Fin n} → Injective _≡_ _≡_ π → ∀ x → ∃ λ r → Least π (iter r π x)
orbit-rep {n} {π} inj x with min-upto {π = π} n x
... | r , _ , best = r , least
  where
    least : Least π (iter r π x)
    least k with iter-reduce inj x (k + r)
    ... | r' , r'<n , e = subst (λ t → toℕ (iter r π x) ≤ toℕ t) (sym (trans (sym (iter-+ k r π x)) e)) (best r' (ℕP.<⇒≤ r'<n))
