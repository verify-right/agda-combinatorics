{-# OPTIONS --safe --without-K #-}
-- The cycle count of a product of permutations with disjoint supports.
--
-- Let f, g be injective self-maps of Fin n such that every point moved by one is fixed by the other.  Then
--     cycles (f ∘ g) + n = cycles f + cycles g                                   (`cycles-disjoint`).
-- At a point x fixed by g the orbit of x under f ∘ g is its orbit under f (the f-orbit of a g-fixed point consists of
-- g-fixed points when f is injective), and x is least in its g-orbit; symmetrically at a point fixed by f.  So, pointwise,
-- the least-in-orbit bits satisfy bit (f ∘ g) + 1 = bit f + bit g.  Summing gives the formula, where n is the sum of the 1's.
module Combinatorics.DisjointCycles where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _+_)
import Data.Nat.Properties as ℕP
open import Data.Nat.Tactic.RingSolver using (solve-∀)
open import Data.Fin.Base using (Fin; toℕ)
import Data.Fin.Properties as FP
open import Data.Bool.Base using (Bool; true; false; _∧_)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Product.Base using (_×_; _,_; proj₁)
open import Function.Base using (_∘_)
open import Function.Definitions using (Injective)
open import Relation.Nullary using (yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; cong₂; sym; trans)
open import Algebra.Properties.CommutativeMonoid.Sum ℕP.+-0-commutativeMonoid using (sum; sum-cong-≗; ∑-distrib-+)
open import Combinatorics.Orbit using (iter)
open import Combinatorics.OrbitCount
open Count using (cycles; sum-const1)

private variable n : ℕ

-- the least-in-orbit test depends only on the iterates
leastUpTo-iter : {f g : Fin n → Fin n} (x : Fin n) → (∀ k → iter k f x ≡ iter k g x) → ∀ m → leastUpTo f x m ≡ leastUpTo g x m
leastUpTo-iter x h zero = refl
leastUpTo-iter x h (suc m) = cong₂ _∧_ (cong (testB x) (h m)) (leastUpTo-iter x h m)

-- a fixed point is least in its orbit
leastUpTo-fixed : {f : Fin n → Fin n} (x : Fin n) → (∀ k → iter k f x ≡ x) → ∀ m → leastUpTo f x m ≡ true
leastUpTo-fixed x h zero = refl
leastUpTo-fixed x h (suc m) rewrite h m = ∧-intro (testB-complete x x ℕP.≤-refl) (leastUpTo-fixed x h m)

-- a g-fixed point has a g-fixed image under f, when f is injective and g fixes what f moves
stable : {f g : Fin n → Fin n} → Injective _≡_ _≡_ f → (∀ x → (f x ≡ x → ⊥) → g x ≡ x) → ∀ y → g y ≡ y → g (f y) ≡ f y
stable {f = f} {g} fi hf y gy with f y FP.≟ y
... | yes e = trans (cong g e) (trans gy (sym e))
... | no ne with f (f y) FP.≟ f y
...   | yes e′ = ⊥-elim (ne (fi e′))
...   | no ne′ = hf (f y) ne′

-- if g fixes x, the orbit of x under f ∘ g is its orbit under f, inside the g-fixed points
orbit-fixed : {f g : Fin n → Fin n} → Injective _≡_ _≡_ f → (∀ x → (f x ≡ x → ⊥) → g x ≡ x) → ∀ x → g x ≡ x →
              ∀ k → (iter k (f ∘ g) x ≡ iter k f x) × (g (iter k f x) ≡ iter k f x)
orbit-fixed fi hf x gx zero = refl , gx
orbit-fixed {f = f} {g} fi hf x gx (suc k) with orbit-fixed fi hf x gx k
... | e , gk = trans (cong (f ∘ g) e) (cong f gk) , stable fi hf _ gk

-- if f fixes x, the orbit of x under f ∘ g is its orbit under g, inside the f-fixed points
orbit-fixed′ : {f g : Fin n → Fin n} → Injective _≡_ _≡_ g → (∀ x → (g x ≡ x → ⊥) → f x ≡ x) → ∀ x → f x ≡ x →
               ∀ k → (iter k (f ∘ g) x ≡ iter k g x) × (f (iter k g x) ≡ iter k g x)
orbit-fixed′ gi hg x fx zero = refl , fx
orbit-fixed′ {f = f} {g} gi hg x fx (suc k) with orbit-fixed′ gi hg x fx k
... | e , fk = trans (cong (f ∘ g) e) (stable gi hg _ fk) , stable gi hg _ fk

module _ {f g : Fin n → Fin n} (fi : Injective _≡_ _≡_ f) (gi : Injective _≡_ _≡_ g)
  (hf : ∀ x → (f x ≡ x → ⊥) → g x ≡ x) (hg : ∀ x → (g x ≡ x → ⊥) → f x ≡ x) where

  -- pointwise bit identity
  bit-disjoint : ∀ x → bit (leastB (f ∘ g) x) + 1 ≡ bit (leastB f x) + bit (leastB g x)
  bit-disjoint x with g x FP.≟ x
  ... | yes gx = cong₂ _+_ (cong bit (leastUpTo-iter x (λ k → proj₁ (orbit-fixed fi hf x gx k)) n))
                   (cong bit (sym (leastUpTo-fixed x (λ k → fixedIter gx k) n)))
    where
      fixedIter : g x ≡ x → ∀ k → iter k g x ≡ x
      fixedIter e zero = refl
      fixedIter e (suc k) = trans (cong g (fixedIter e k)) e
  ... | no gn = trans (ℕP.+-comm _ 1) (cong₂ _+_ (sym (cong bit (leastUpTo-fixed x (λ k → fixedIter (hg x gn) k) n)))
                   (cong bit (leastUpTo-iter x (λ k → proj₁ (orbit-fixed′ gi hg x (hg x gn) k)) n)))
    where
      fixedIter : f x ≡ x → ∀ k → iter k f x ≡ x
      fixedIter e zero = refl
      fixedIter e (suc k) = trans (cong f (fixedIter e k)) e

  cycles-disjoint : cycles (f ∘ g) + n ≡ cycles f + cycles g
  cycles-disjoint = trans (cong₂ _+_ refl (sym (sum-const1 n)))
    (trans (sym (∑-distrib-+ {n} (λ x → bit (leastB (f ∘ g) x)) (λ _ → 1)))
      (trans (sum-cong-≗ {n} bit-disjoint) (∑-distrib-+ {n} (λ x → bit (leastB f x)) (λ x → bit (leastB g x)))))
