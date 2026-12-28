{-# OPTIONS --safe --without-K #-}
-- Orbit count of a permutation with fixed points.
--
-- If a permutation π of Fin n has no orbit of size 2, then 3 · cycles π ≤ n + 2 · fixed π, where `fixed π` is the
-- number of fixed points. Fixed points are the padding darts of the padded model (`Combinatorics.DartDeletion`):
-- the orbits of size at least 3 satisfy 3 · (cycles π − fixed π) ≤ n − fixed π. At a fixed point x the three
-- bits for x, πx, π²x add up to at most 3 = 1 + 2; elsewhere to at most 1 (`at-most-one-at`).
module Combinatorics.OrbitCountFixed where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _+_; _*_; _≤_; z≤n; s≤s)
import Data.Nat.Properties as ℕP
open import Data.Fin.Base using (Fin)
import Data.Fin.Properties as FP
open import Data.Fin.Permutation using (Permutation; _⟨$⟩ʳ_; _⟨$⟩ˡ_)
import Data.Fin.Permutation as Perm
open import Data.Bool.Base using (Bool; true; false)
open import Data.Empty using (⊥)
open import Relation.Nullary using (yes; no)
open import Function.Definitions using (Injective)
open import Relation.Nullary.Decidable using (does)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; sym; trans)
open import Combinatorics.OrbitCount
open Count using (cycles; sum-≤; sum-const1)
open import Algebra.Properties.CommutativeMonoid.Sum ℕP.+-0-commutativeMonoid using (sum; sum-permute; ∑-distrib-+)
import Data.Nat.Solver as NS
open NS.+-*-Solver

fixedB : {n : ℕ} → (Fin n → Fin n) → Fin n → Bool
fixedB π x = does (π x FP.≟ x)

fixed : {n : ℕ} → (Fin n → Fin n) → ℕ
fixed {n} π = sum {n} (λ x → bit (fixedB π x))

bit≤1 : ∀ b → bit b ≤ 1
bit≤1 true  = s≤s z≤n
bit≤1 false = z≤n

three-cycles-fixed≤ : ∀ {n} (p : Permutation n n) →
                      (∀ x → p ⟨$⟩ʳ (p ⟨$⟩ʳ x) ≡ x → p ⟨$⟩ʳ x ≡ x) →
                      3 * cycles (p ⟨$⟩ʳ_) ≤ n + 2 * fixed (p ⟨$⟩ʳ_)
three-cycles-fixed≤ {n} p n2 =
  ℕP.≤-trans (ℕP.≤-reflexive total) (ℕP.≤-trans bound (ℕP.≤-reflexive (trans split' eq)))
  where
    f : Fin n → Fin n
    f = p ⟨$⟩ʳ_
    inj : Injective _≡_ _≡_ f
    inj {x} {y} e = trans (sym (Perm.inverseˡ p)) (trans (cong (p ⟨$⟩ˡ_) e) (Perm.inverseˡ p))
    A : Fin n → ℕ
    A x = bit (leastB f x)
    S : ℕ
    S = cycles f
    F : Fin n → ℕ
    F x = bit (fixedB f x)
    s1 : S ≡ sum {n} (λ x → A (f x))
    s1 = sum-permute A p
    s2 : sum {n} (λ x → A (f x)) ≡ sum {n} (λ x → A (f (f x)))
    s2 = sum-permute (λ x → A (f x)) p
    split : sum {n} (λ x → A x + A (f x) + A (f (f x))) ≡ S + sum {n} (λ x → A (f x)) + sum {n} (λ x → A (f (f x)))
    split = trans (∑-distrib-+ (λ x → A x + A (f x)) (λ x → A (f (f x))))
                  (cong (_+ sum {n} (λ x → A (f (f x)))) (∑-distrib-+ A (λ x → A (f x))))
    total : 3 * S ≡ sum {n} (λ x → A x + A (f x) + A (f (f x)))
    total = trans (solve 1 (λ s → con 3 :* s := s :+ s :+ s) refl S)
              (trans (trans (cong (λ t → t + S + S) refl)
                       (trans (cong (λ t → S + t + S) s1) (cong (λ t → S + sum {n} (λ x → A (f x)) + t) (trans s1 s2))))
                     (sym split))
    pt : ∀ x → A x + A (f x) + A (f (f x)) ≤ 1 + (F x + F x)
    pt x with f x FP.≟ x
    ... | yes _ = ℕP.+-mono-≤ (ℕP.+-mono-≤ (bit≤1 (leastB f x)) (bit≤1 (leastB f (f x)))) (bit≤1 (leastB f (f (f x))))
    ... | no nx = ℕP.≤-trans (at-most-one-at inj x nx (λ q → nx (n2 x q))) (ℕP.m≤m+n 1 _)
    bound : sum {n} (λ x → A x + A (f x) + A (f (f x))) ≤ sum {n} (λ x → 1 + (F x + F x))
    bound = sum-≤ _ _ pt
    split' : sum {n} (λ x → 1 + (F x + F x)) ≡ sum {n} (λ _ → 1) + (fixed f + fixed f)
    split' = trans (∑-distrib-+ (λ _ → 1) (λ x → F x + F x)) (cong (sum {n} (λ _ → 1) +_) (∑-distrib-+ F F))
    eq : sum {n} (λ _ → 1) + (fixed f + fixed f) ≡ n + 2 * fixed f
    eq = trans (cong (_+ (fixed f + fixed f)) (sum-const1 n)) (cong (n +_) (solve 1 (λ x → x :+ x := con 2 :* x) refl (fixed f)))
