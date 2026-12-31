{-# OPTIONS --safe --without-K #-}
-- The Möbius function of the chain 0 < 1 < 2.
module BurnsidePosetExamples where

open import Data.Bool.Base using (Bool; true)
open import Data.Fin.Base using (Fin; zero; suc; toℕ)
import Data.Fin.Properties as FP
open import Data.Integer.Base using (+_; -[1+_])
import Data.Integer.Properties as ℤP
import Data.Nat.Base
open Data.Nat.Base using (_≤ᵇ_)
import Data.Nat.Properties as ℕP
open import Data.Bool.Properties using (T-≡)
open import Function.Bundles using (Equivalence)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
import Combinatorics.PosetMobius as PM

le : Fin 3 → Fin 3 → Bool
le x y = toℕ x ≤ᵇ toℕ y

private
  to : ∀ (x y : Fin 3) → le x y ≡ true → Data.Nat.Base._≤_ (toℕ x) (toℕ y)
  to x y h = ℕP.≤ᵇ⇒≤ (toℕ x) (toℕ y) (Equivalence.from T-≡ h)

open PM ℤP.+-*-commutativeRing le
  (λ x → Equivalence.to T-≡ (ℕP.≤⇒≤ᵇ (ℕP.≤-refl {toℕ x})))
  (λ x y h h′ → FP.toℕ-injective (ℕP.≤-antisym (to x y h) (to y x h′)))
  (λ x y z h h′ → Equivalence.to T-≡ (ℕP.≤⇒≤ᵇ (ℕP.≤-trans (to x y h) (to y z h′))))

_ : μ zero zero ≡ + 1
_ = refl

_ : μ zero (suc zero) ≡ -[1+ 0 ]
_ = refl

_ : μ zero (suc (suc zero)) ≡ + 0
_ = refl
