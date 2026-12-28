{-# OPTIONS --safe --without-K #-}
-- Counting cycles of a permutation without short cycles.
--
-- `cycles π` is the number of points that are least in their orbit. If π has no fixed point and no point of
-- period two, then at most one of x, πx, π²x is least in its orbit, because two least points of one orbit
-- coincide (`Combinatorics.Orbit.least-unique`). Summing over x, and reindexing the sums of πx and π²x by the
-- permutation π (`Algebra.Properties.CommutativeMonoid.Sum.sum-permute`), gives
--     3 · cycles π ≤ n          (`three-cycles≤`).
-- For the face permutation of a map this says that 3F ≤ 2E when every face has at least three darts.
module Combinatorics.OrbitCount where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _+_; _≤_; z≤n; s≤s; _<_)
import Data.Bool.Properties as BP
open import Function.Bundles using (Equivalence)
import Data.Nat.Properties as ℕP
open import Data.Fin.Base using (Fin; toℕ)
import Data.Fin.Properties as FP
open import Data.Bool.Base using (Bool; true; false; _∧_)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Empty using (⊥-elim)
open import Relation.Binary.Definitions using (tri<; tri≈; tri>)
open import Function.Definitions using (Injective)
open import Relation.Nullary.Decidable using (does; yes; no)
open import Relation.Nullary using (Dec)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; sym; trans; subst)
open import Combinatorics.Orbit

private variable n : ℕ

testB : Fin n → Fin n → Bool
testB x y = toℕ x ℕ.≤ᵇ toℕ y

testB-sound : (x y : Fin n) → testB x y ≡ true → toℕ x ≤ toℕ y
testB-sound x y h = ℕP.≤ᵇ⇒≤ (toℕ x) (toℕ y) (Equivalence.from BP.T-≡ h)

testB-complete : (x y : Fin n) → toℕ x ≤ toℕ y → testB x y ≡ true
testB-complete x y h = Equivalence.to BP.T-≡ (ℕP.≤⇒≤ᵇ h)

-- Test of Least on the first m iterates.
leastUpTo : (π : Fin n → Fin n) → Fin n → ℕ → Bool
leastUpTo π x zero    = true
leastUpTo π x (suc k) = testB x (iter k π x) ∧ leastUpTo π x k

leastB : (π : Fin n → Fin n) → Fin n → Bool
leastB {n} π x = leastUpTo π x n

∧-true : ∀ {a b} → a ∧ b ≡ true → (a ≡ true) × (b ≡ true)
∧-true {true} {true} _ = refl , refl

∧-intro : ∀ {a b} → a ≡ true → b ≡ true → a ∧ b ≡ true
∧-intro refl refl = refl

upTo-sound : (π : Fin n → Fin n) (x : Fin n) → ∀ m → leastUpTo π x m ≡ true →
             ∀ r → r < m → toℕ x ≤ toℕ (iter r π x)
upTo-sound π x (suc m) h r (s≤s r≤m) with ∧-true {testB x (iter m π x)} h | ℕP.<-cmp r m
... | t , _    | tri< lt _ _ = upTo-sound π x m (proj₂ (∧-true {testB x (iter m π x)} h)) r lt
... | t , _    | tri≈ _ refl _ = testB-sound x (iter r π x) t
... | t , _    | tri> _ _ gt = ⊥-elim (ℕP.<⇒≱ gt r≤m)

upTo-complete : (π : Fin n → Fin n) (x : Fin n) → ∀ m → (∀ r → r < m → toℕ x ≤ toℕ (iter r π x)) →
                leastUpTo π x m ≡ true
upTo-complete π x zero    h = refl
upTo-complete π x (suc m) h =
  ∧-intro (testB-complete x (iter m π x) (h m ℕP.≤-refl))
          (upTo-complete π x m (λ r lt → h r (ℕP.m<n⇒m<1+n lt)))

-- With injective π, the bounded test is equivalent to Least.
leastB-sound : {π : Fin n → Fin n} → Injective _≡_ _≡_ π → ∀ x → leastB π x ≡ true → Least π x
leastB-sound {n} {π} inj x h k with iter-reduce inj x k
... | r , lt , e = subst (λ y → toℕ x ≤ toℕ y) (sym e) (upTo-sound π x n h r lt)

leastB-complete : {π : Fin n → Fin n} → ∀ x → Least π x → leastB π x ≡ true
leastB-complete {n} {π} x l = upTo-complete π x n (λ r _ → l r)
