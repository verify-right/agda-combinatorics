{-# OPTIONS --safe --without-K #-}
-- Orbit count of a permutation with fixed points and orbits of size 2.
--
-- For a permutation π of Fin n, 3 · cycles π ≤ n + 2 · fixed π + two π, where `two π` is the number of points
-- in orbits of size exactly 2 (`Combinatorics.OrbitCountFixed` is the case two π = 0).
-- At a point x in an orbit of size 2, the bits for x, πx, π²x = x add up to at most 2 = 1 + 1,
-- since one of x, πx is not least.
module Combinatorics.OrbitCountTwo where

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

open import Combinatorics.OrbitCountFixed using (fixedB; fixed; bit≤1)
open import Relation.Nullary using (Dec)
open import Data.Empty using (⊥-elim)
open import Combinatorics.Orbit using (least-unique)

pair≤1 : ∀ a b → (a ≡ true → b ≡ true → ⊥) → bit a + bit b ≤ 1
pair≤1 false false _ = z≤n
pair≤1 false true  _ = s≤s z≤n
pair≤1 true  false _ = s≤s z≤n
pair≤1 true  true  h = ⊥-elim (h refl refl)

-- 1 at the points of orbits of size exactly 2.
twoAt : {n : ℕ} → (Fin n → Fin n) → Fin n → ℕ
twoAt f x = go (f x FP.≟ x) (f (f x) FP.≟ x)
  where
    go : Dec _ → Dec _ → ℕ
    go (no _) (yes _) = 1
    go _      _       = 0

two : {n : ℕ} → (Fin n → Fin n) → ℕ
two {n} f = sum {n} (twoAt f)

three-cycles-two≤ : ∀ {n} (p : Permutation n n) → 3 * cycles (p ⟨$⟩ʳ_) ≤ n + 2 * fixed (p ⟨$⟩ʳ_) + two (p ⟨$⟩ʳ_)
three-cycles-two≤ {n} p =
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
    T : Fin n → ℕ
    T = twoAt f
    pt : ∀ x → A x + A (f x) + A (f (f x)) ≤ 1 + (F x + F x) + T x
    pt x with f x FP.≟ x | f (f x) FP.≟ x
    ... | yes _ | _ = ℕP.≤-trans (ℕP.+-mono-≤ (ℕP.+-mono-≤ (bit≤1 (leastB f x)) (bit≤1 (leastB f (f x)))) (bit≤1 (leastB f (f (f x))))) (ℕP.m≤m+n 3 _)
    ... | no nx | no n2 = ℕP.≤-trans (at-most-one-at inj x nx n2) (s≤s z≤n)
    ... | no nx | yes q = ℕP.≤-trans (ℕP.≤-reflexive (cong (λ t → A x + A (f x) + A t) q))
                            (ℕP.+-mono-≤ (pair≤1 (leastB f x) (leastB f (f x)) ab) (bit≤1 (leastB f x)))
      where
        ab : leastB f x ≡ true → leastB f (f x) ≡ true → ⊥
        ab hx hy = nx (sym (least-unique inj (leastB-sound inj x hx) (leastB-sound inj (f x) hy) 1 refl))
    bound : sum {n} (λ x → A x + A (f x) + A (f (f x))) ≤ sum {n} (λ x → 1 + (F x + F x) + T x)
    bound = sum-≤ _ _ pt
    split' : sum {n} (λ x → 1 + (F x + F x) + T x) ≡ sum {n} (λ _ → 1) + (fixed f + fixed f) + two f
    split' = trans (∑-distrib-+ (λ x → 1 + (F x + F x)) T)
               (cong (_+ two f) (trans (∑-distrib-+ (λ _ → 1) (λ x → F x + F x)) (cong (sum {n} (λ _ → 1) +_) (∑-distrib-+ F F))))
    eq : sum {n} (λ _ → 1) + (fixed f + fixed f) + two f ≡ n + 2 * fixed f + two f
    eq = cong (_+ two f) (trans (cong (_+ (fixed f + fixed f)) (sum-const1 n)) (cong (n +_) (solve 1 (λ x → x :+ x := con 2 :* x) refl (fixed f))))
