{-# OPTIONS --safe --without-K #-}
-- A fixed point is the least element of its own orbit, so fixed π ≤ cycles π.
module Combinatorics.CyclesFixed where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _+_; _≤_; z≤n; s≤s)
import Data.Nat.Properties as ℕP
open import Data.Fin.Base using (Fin; toℕ)
open import Data.Bool.Base using (true; false)
open import Data.Empty using (⊥)
open import Relation.Nullary using (yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; trans; sym)
open import Algebra.Properties.CommutativeMonoid.Sum ℕP.+-0-commutativeMonoid using (sum)
import Data.Fin.Properties as FP
open import Combinatorics.Orbit using (iter; Least)
open import Combinatorics.OrbitCount
open Count using (cycles; sum-≤)
open import Combinatorics.OrbitCountFixed using (fixed; fixedB)

private variable n : ℕ

iter-fixed : (π : Fin n → Fin n) (x : Fin n) → π x ≡ x → ∀ k → iter k π x ≡ x
iter-fixed π x h zero = refl
iter-fixed π x h (suc k) = trans (cong π (iter-fixed π x h k)) h

fixed≤cycles : (π : Fin n → Fin n) → fixed π ≤ cycles π
fixed≤cycles {n} π = sum-≤ (λ x → bit (fixedB π x)) (λ x → bit (leastB π x)) pt
  where
    pt : ∀ x → bit (fixedB π x) ≤ bit (leastB π x)
    pt x with π x FP.≟ x
    ... | no _ = z≤n
    ... | yes h rewrite leastB-complete {π = π} x (λ k → ℕP.≤-reflexive (cong toℕ (sym (iter-fixed π x h k)))) = s≤s z≤n
