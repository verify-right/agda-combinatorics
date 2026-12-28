{-# OPTIONS --safe --without-K #-}
-- Orbits of an injective map on Fin n.
--
-- Result (`periodic`): for an injective π : Fin n → Fin n every x returns to itself, πᵏ x = x for some k with
-- 0 < k ≤ n. Proof: the n + 1 points x, πx, …, πⁿx lie in a set of n points, so πⁱ x = πʲ x for some i < j
-- (pigeonhole principle, `Data.Fin.Properties.pigeonhole`). The iterate πⁱ is injective, hence x = π^{j−i} x.
--
-- Reference: standard; see e.g. Stanley, Enumerative Combinatorics vol. 1, §1.3 (cycle structure of a permutation).
module Combinatorics.Orbit where

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _<_; _≤_; z≤n; s≤s)
import Data.Nat.Properties as ℕP
open import Data.Fin.Base using (Fin; toℕ; fromℕ<; inject₁)
import Data.Fin.Properties as FP
open import Data.Product.Base using (∃; _×_; _,_)
open import Function.Base using (_∘_; id)
open import Function.Definitions using (Injective)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; sym; trans)

private variable n : ℕ

iter : {A : Set} → ℕ → (A → A) → A → A
iter zero    f = id
iter (suc k) f = f ∘ iter k f

iter-+ : ∀ {A : Set} (i j : ℕ) (f : A → A) x → iter (i + j) f x ≡ iter i f (iter j f x)
iter-+ zero    j f x = refl
iter-+ (suc i) j f x = cong f (iter-+ i j f x)

iter-inj : {π : Fin n → Fin n} → Injective _≡_ _≡_ π → ∀ k → Injective _≡_ _≡_ (iter k π)
iter-inj inj zero    e = e
iter-inj inj (suc k) e = iter-inj inj k (inj e)

gap : ∀ i j → i < j → ∃ λ d → j ≡ i + suc d
gap zero    (suc j) (s≤s _) = j , refl
gap (suc i) (suc j) (s≤s h) with gap i j h
... | d , e = d , cong suc e

-- Every point of an injective self-map of Fin n is periodic with period in 1 … n.
periodic : {π : Fin n → Fin n} → Injective _≡_ _≡_ π → ∀ x →
           ∃ λ k → suc k ≤ n × iter (suc k) π x ≡ x
periodic {n} {π} inj x with FP.pigeonhole (ℕP.n<1+n n) (λ t → iter (toℕ t) π x)
... | i , j , i<j , e with gap (toℕ i) (toℕ j) i<j
... | d , jd = d , bound , period
  where
    bound : suc d ≤ n
    bound = ℕP.≤-trans (ℕP.m≤n+m (suc d) (toℕ i))
              (ℕP.≤-trans (ℕP.≤-reflexive (sym jd)) (ℕP.≤-pred (FP.toℕ<n j)))
    e' : iter (toℕ i) π (iter (suc d) π x) ≡ iter (toℕ i) π x
    e' = trans (sym (iter-+ (toℕ i) (suc d) π x))
           (trans (cong (λ m → iter m π x) (sym jd)) (sym e))
    period : iter (suc d) π x ≡ x
    period = iter-inj inj (toℕ i) e'
