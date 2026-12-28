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
open import Data.Empty using (⊥; ⊥-elim)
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

bit : Bool → ℕ
bit true  = 1
bit false = 0

at-most-one-bool : ∀ a b c → (a ≡ true → b ≡ true → ⊥) → (a ≡ true → c ≡ true → ⊥) → (b ≡ true → c ≡ true → ⊥) →
                   bit a + bit b + bit c ≤ 1
at-most-one-bool false false false _ _ _ = z≤n
at-most-one-bool false false true  _ _ _ = s≤s z≤n
at-most-one-bool false true  false _ _ _ = s≤s z≤n
at-most-one-bool true  false false _ _ _ = s≤s z≤n
at-most-one-bool true  true  _     h _ _ = ⊥-elim (h refl refl)
at-most-one-bool true  false true  _ h _ = ⊥-elim (h refl refl)
at-most-one-bool false true  true  _ _ h = ⊥-elim (h refl refl)

-- At most one of x, πx, π²x is least in its orbit, when π has no orbit of size 1 or 2.
at-most-one-at : {π : Fin n → Fin n} → Injective _≡_ _≡_ π → ∀ x →
                 (π x ≡ x → ⊥) → (π (π x) ≡ x → ⊥) →
                 bit (leastB π x) + bit (leastB π (π x)) + bit (leastB π (π (π x))) ≤ 1
at-most-one-at {π = π} inj x n1 n2 = at-most-one-bool _ _ _ ab ac bc
  where
    ab : leastB π x ≡ true → leastB π (π x) ≡ true → ⊥
    ab hx hy = n1 (sym (least-unique inj (leastB-sound inj x hx) (leastB-sound inj (π x) hy) 1 refl))
    ac : leastB π x ≡ true → leastB π (π (π x)) ≡ true → ⊥
    ac hx hz = n2 (sym (least-unique inj (leastB-sound inj x hx) (leastB-sound inj (π (π x)) hz) 2 refl))
    bc : leastB π (π x) ≡ true → leastB π (π (π x)) ≡ true → ⊥
    bc hy hz = n1 (sym (inj (least-unique inj (leastB-sound inj (π x) hy) (leastB-sound inj (π (π x)) hz) 1 refl)))

at-most-one : {π : Fin n → Fin n} → Injective _≡_ _≡_ π →
              (∀ x → π x ≡ x → ⊥) → (∀ x → π (π x) ≡ x → ⊥) → ∀ x →
              bit (leastB π x) + bit (leastB π (π x)) + bit (leastB π (π (π x))) ≤ 1
at-most-one inj n1 n2 x = at-most-one-at inj x (n1 x) (n2 x)

-- Counting.
module Count where
  open import Algebra.Properties.CommutativeMonoid.Sum ℕP.+-0-commutativeMonoid using (sum; sum-permute; ∑-distrib-+)
  open import Data.Fin.Permutation using (Permutation; _⟨$⟩ʳ_; _⟨$⟩ˡ_)
  import Data.Fin.Permutation as Perm
  open import Data.Nat.Base using (_*_)
  import Data.Nat.Solver as NS
  open NS.+-*-Solver

  cycles : (Fin n → Fin n) → ℕ
  cycles {n} π = sum {n} (λ x → bit (leastB π x))

  sum-≤ : ∀ {m} (f g : Fin m → ℕ) → (∀ i → f i ≤ g i) → sum {m} f ≤ sum {m} g
  sum-≤ {zero}  f g h = z≤n
  sum-≤ {suc m} f g h = ℕP.+-mono-≤ (h Data.Fin.Base.zero) (sum-≤ (λ i → f (Data.Fin.Base.suc i)) (λ i → g (Data.Fin.Base.suc i)) (λ i → h (Data.Fin.Base.suc i)))
    where open import Data.Fin.Base using ()

  sum-const1 : ∀ m → sum {m} (λ _ → 1) ≡ m
  sum-const1 zero    = refl
  sum-const1 (suc m) = cong suc (sum-const1 m)

  -- Main count: a permutation without orbits of size 1 or 2 has 3 · cycles ≤ n.
  three-cycles≤ : (p : Permutation n n) →
                  (∀ x → p ⟨$⟩ʳ x ≡ x → ⊥) → (∀ x → p ⟨$⟩ʳ (p ⟨$⟩ʳ x) ≡ x → ⊥) →
                  3 * cycles (p ⟨$⟩ʳ_) ≤ n
  three-cycles≤ {n} p n1 n2 = ℕP.≤-trans (ℕP.≤-reflexive total) (ℕP.≤-trans bound (ℕP.≤-reflexive (sum-const1 n)))
    where
      f : Fin n → Fin n
      f = p ⟨$⟩ʳ_
      inj : Injective _≡_ _≡_ f
      inj {x} {y} e = trans (sym (Perm.inverseˡ p)) (trans (cong (p ⟨$⟩ˡ_) e) (Perm.inverseˡ p))
      A : Fin n → ℕ
      A x = bit (leastB f x)
      S : ℕ
      S = sum {n} A
      s1 : S ≡ sum {n} (λ x → A (f x))
      s1 = sum-permute A p
      s2 : sum {n} (λ x → A (f x)) ≡ sum {n} (λ x → A (f (f x)))
      s2 = sum-permute (λ x → A (f x)) p
      split : sum {n} (λ x → A x + A (f x) + A (f (f x))) ≡ S + sum {n} (λ x → A (f x)) + sum {n} (λ x → A (f (f x)))
      split = trans (∑-distrib-+ (λ x → A x + A (f x)) (λ x → A (f (f x))))
                    (cong (_+ sum {n} (λ x → A (f (f x)))) (∑-distrib-+ A (λ x → A (f x))))
      total : 3 * S ≡ sum {n} (λ x → A x + A (f x) + A (f (f x)))
      total = trans (solve 1 (λ s → con 3 :* s := s :+ s :+ s) refl S)
                (trans (cong₂' s1 s2) (sym split))
        where
          cong₂' : S ≡ sum {n} (λ x → A (f x)) → sum {n} (λ x → A (f x)) ≡ sum {n} (λ x → A (f (f x))) →
                   S + S + S ≡ S + sum {n} (λ x → A (f x)) + sum {n} (λ x → A (f (f x)))
          cong₂' a b = trans (cong (λ t → t + S + S) refl)
                         (trans (cong (λ t → S + t + S) a) (cong (λ t → S + sum {n} (λ x → A (f x)) + t) (trans a b)))
      bound : sum {n} (λ x → A x + A (f x) + A (f (f x))) ≤ sum {n} (λ _ → 1)
      bound = sum-≤ _ _ (at-most-one inj n1 n2)
