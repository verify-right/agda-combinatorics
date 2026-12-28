{-# OPTIONS --safe --without-K #-}
-- Orbits of an injective map on Fin n.
--
-- Result (`periodic`): for an injective π : Fin n → Fin n every x returns to itself, πᵏ x = x for some k with
-- 0 < k ≤ n. Proof: the n + 1 points x, πx, …, πⁿx lie in a set of n points, so πⁱ x = πʲ x for some i < j
-- (pigeonhole principle, `Data.Fin.Properties.pigeonhole`). The iterate πⁱ is injective, hence x = π^{j−i} x.
--
-- Reference: standard; see e.g. Stanley, Enumerative Combinatorics vol. 1, §1.3 (cycle structure of a permutation).
module Combinatorics.Orbit where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _+_; _<_; _≤_; z≤n; s≤s)
import Data.Nat.Properties as ℕP
open import Data.Fin.Base using (Fin; toℕ; fromℕ<; inject₁)
import Data.Fin.Properties as FP
open import Data.Product.Base using (∃; _×_; _,_)
open import Function.Base using (_∘_; id)
open import Function.Definitions using (Injective)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; sym; trans; subst)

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

-- Iterates beyond the period repeat: if πᵖ x = x then π^(p + k) x = πᵏ x.
iter-period : {π : Fin n → Fin n} {x : Fin n} {p : ℕ} → iter p π x ≡ x → ∀ k → iter (p + k) π x ≡ iter k π x
iter-period {π = π} {x} {p} h k = trans (iter-+ p k π x) (trans comm (cong (iter k π) h))
  where
    comm : iter p π (iter k π x) ≡ iter k π (iter p π x)
    comm = trans (sym (iter-+ p k π x)) (trans (cong (λ m → iter m π x) (ℕP.+-comm p k)) (iter-+ k p π x))

le-gap : ∀ a k → a ≤ k → ∃ λ m → k ≡ a + m
le-gap zero    k       _        = k , refl
le-gap (suc a) (suc k) (s≤s h) with le-gap a k h
... | m , e = m , cong suc e

-- Every iterate of x is one of the first n iterates.
iter-reduce : {π : Fin n → Fin n} → Injective _≡_ _≡_ π → ∀ x k → ∃ λ r → r < n × iter k π x ≡ iter r π x
iter-reduce {n} {π} inj x k0 with periodic inj x
... | d , le , per = <-rec _ step k0
  where
    open import Data.Nat.Induction using (<-rec)
    open import Data.Nat.Properties using (_≤?_)
    open import Relation.Nullary using (yes; no)
    P : ℕ → Set
    P k = ∃ λ r → r < n × iter k π x ≡ iter r π x
    subst-< : ∀ {k m} → k ≡ suc d + m → m < k
    subst-< e' = ℕP.≤-trans (s≤s (ℕP.m≤n+m _ d)) (ℕP.≤-reflexive (sym e'))
    step : ∀ k → (∀ {j} → j < k → P j) → P k
    step k ih with suc d ≤? k
    ... | no ¬le = k , ℕP.<-≤-trans (ℕP.≰⇒> ¬le) le , refl
    ... | yes ge with le-gap (suc d) k ge
    ...   | m , e with ih {m} (subst-< e)
    ...     | r , lt , eq = r , lt , trans (trans (cong (λ t → iter t π x) e) (iter-period {π = π} {x} {suc d} per m)) eq

-- Representatives. x is least in its orbit when toℕ x ≤ toℕ (πᵏ x) for every k.
Least : (Fin n → Fin n) → Fin n → Set
Least π x = ∀ k → toℕ x ≤ toℕ (iter k π x)

-- A periodic point returns to itself after every multiple of its period.
iter-mult : {π : Fin n → Fin n} {x : Fin n} {p : ℕ} → iter p π x ≡ x → ∀ k → iter (k ℕ.* p) π x ≡ x
iter-mult {π = π} {x} {p} h zero    = refl
iter-mult {π = π} {x} {p} h (suc k) = trans (iter-period {π = π} {x} {p} h (k ℕ.* p)) (iter-mult h k)

-- Two least points of one orbit coincide.
least-unique : {π : Fin n → Fin n} → Injective _≡_ _≡_ π → ∀ {x y} → Least π x → Least π y →
               ∀ k → iter k π x ≡ y → x ≡ y
least-unique {n} {π} inj {x} {y} lx ly k e with periodic inj x
... | d , _ , per with le-gap k (k ℕ.* suc d) (ℕP.m≤m*n k (suc d))
... | j , kj = FP.toℕ-injective (ℕP.≤-antisym (subst (toℕ x ≤_) (cong toℕ e) (lx k)) (ly' j))
  where
    xy : iter j π y ≡ x
    xy = trans (cong (iter j π) (sym e))
           (trans (sym (iter-+ j k π x))
             (trans (cong (λ m → iter m π x) (trans (ℕP.+-comm j k) (sym kj)))
                    (iter-mult per k)))
    ly' : ∀ j → toℕ y ≤ toℕ x
    ly' _ = subst (toℕ y ≤_) (cong toℕ xy) (ly j)
