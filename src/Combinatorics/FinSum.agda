{-# OPTIONS --safe --without-K #-}
-- Finite sums over Fin n with values in ℕ, and the indicator δ of equality.
--
-- Only the laws needed for counting clusters are proved: linearity, monotonicity, exchange of two sums,
-- evaluation at a point (`Σ-δ`) and summing along the fibres of a function (`Σ-fiber`).
module Combinatorics.FinSum where

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _≤_; z≤n; s≤s)
open import Data.Nat.Properties as ℕP using (+-mono-≤; *-monoʳ-≤; ≤-refl; ≤-trans; m≤m+n; m≤n+m; +-identityʳ; *-zeroʳ; *-identityˡ; *-distribˡ-+; *-comm)
open import Data.Nat.Solver using (module +-*-Solver)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Fin.Properties using (_≟_)
import Data.Fin.Properties
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Nullary.Decidable using (does)
open import Function.Base using (_∘_)
open import Relation.Nullary.Decidable using (yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; cong₂; sym; trans)
open +-*-Solver

Σ : (n : ℕ) → (Fin n → ℕ) → ℕ
Σ zero f = 0
Σ (suc n) f = f zero + Σ n (f ∘ suc)

private variable n m : ℕ

Σ-cong : {f g : Fin n → ℕ} → (∀ i → f i ≡ g i) → Σ n f ≡ Σ n g
Σ-cong {zero} h = refl
Σ-cong {suc n} h = cong₂ _+_ (h zero) (Σ-cong (h ∘ suc))

Σ-mono : {f g : Fin n → ℕ} → (∀ i → f i ≤ g i) → Σ n f ≤ Σ n g
Σ-mono {zero} h = z≤n
Σ-mono {suc n} h = +-mono-≤ (h zero) (Σ-mono (h ∘ suc))

Σ-+ : (f g : Fin n → ℕ) → Σ n (λ i → f i + g i) ≡ Σ n f + Σ n g
Σ-+ {zero} f g = refl
Σ-+ {suc n} f g = trans (cong (f zero + g zero +_) (Σ-+ (f ∘ suc) (g ∘ suc)))
  (solve 4 (λ a b c d → a :+ b :+ (c :+ d) := a :+ c :+ (b :+ d)) refl (f zero) (g zero) (Σ n (f ∘ suc)) (Σ n (g ∘ suc)))

Σ-* : (c : ℕ) (f : Fin n → ℕ) → Σ n (λ i → c * f i) ≡ c * Σ n f
Σ-* {zero} c f = sym (*-zeroʳ c)
Σ-* {suc n} c f = trans (cong (c * f zero +_) (Σ-* c (f ∘ suc))) (sym (*-distribˡ-+ c (f zero) (Σ n (f ∘ suc))))

Σ-0 : Σ n (λ _ → 0) ≡ 0
Σ-0 {zero} = refl
Σ-0 {suc n} = Σ-0 {n}

-- Exchange of two sums.
Σ-swap : (f : Fin n → Fin m → ℕ) → Σ n (λ i → Σ m (f i)) ≡ Σ m (λ j → Σ n (λ i → f i j))
Σ-swap {zero} {m} f = sym (Σ-0 {m})
Σ-swap {suc n} {m} f = trans (cong (Σ m (f zero) +_) (Σ-swap (f ∘ suc))) (sym (Σ-+ (f zero) (λ j → Σ n (λ i → f (suc i) j))))

-- Each term is below the sum.
Σ-≥ : (f : Fin n → ℕ) (i : Fin n) → f i ≤ Σ n f
Σ-≥ f zero = m≤m+n _ _
Σ-≥ f (suc i) = ≤-trans (Σ-≥ (f ∘ suc) i) (m≤n+m _ _)

-- Indicator of equality.
δ : Fin n → Fin n → ℕ
δ zero zero = 1
δ zero (suc y) = 0
δ (suc x) zero = 0
δ (suc x) (suc y) = δ x y

δ-≡ : {x y : Fin n} → x ≡ y → δ x y ≡ 1
δ-≡ {x = zero} refl = refl
δ-≡ {x = suc x} refl = δ-≡ {x = x} refl

δ-≢ : {x y : Fin n} → (x ≡ y → ⊥) → δ x y ≡ 0
δ-≢ {x = zero} {zero} ne = ⊥-elim (ne refl)
δ-≢ {x = zero} {suc y} ne = refl
δ-≢ {x = suc x} {zero} ne = refl
δ-≢ {x = suc x} {suc y} ne = δ-≢ (λ e → ne (cong suc e))

δ-sym : (x y : Fin n) → δ x y ≡ δ y x
δ-sym zero zero = refl
δ-sym zero (suc y) = refl
δ-sym (suc x) zero = refl
δ-sym (suc x) (suc y) = δ-sym x y

-- Evaluation at a point.
Σ-δ : (K : Fin n → ℕ) (j : Fin n) → Σ n (λ x → δ x j * K x) ≡ K j
Σ-δ {suc n} K zero = trans (cong₂ _+_ (*-identityˡ (K zero)) rest) (+-identityʳ (K zero))
  where
    rest : Σ n (λ x → δ (suc x) zero * K (suc x)) ≡ 0
    rest = trans (Σ-cong {n} {λ x → δ (suc x) zero * K (suc x)} {λ _ → 0} (λ x → refl)) (Σ-0 {n})
Σ-δ {suc n} K (suc j) = trans (cong (_+ Σ n (λ x → δ (suc x) (suc j) * K (suc x))) (refl {x = 0})) (Σ-δ (K ∘ suc) j)

-- Summing along the fibres of f : Fin m → Fin n.
Σ-fiber : (f : Fin m → Fin n) (K : Fin n → Fin m → ℕ) →
          Σ n (λ x → Σ m (λ i → δ (f i) x * K x i)) ≡ Σ m (λ i → K (f i) i)
Σ-fiber {m} {n} f K = trans (Σ-swap (λ x i → δ (f i) x * K x i))
  (Σ-cong (λ i → trans (Σ-cong (λ x → cong (_* K x i) (δ-sym (f i) x))) (Σ-δ (λ x → K x i) (f i))))
