{-# OPTIONS --safe --without-K #-}
-- Monic irreducible polynomials over F_q are counted by Lyndon words, with no extra hypothesis.
--
-- Let F be a field on Fin q. Let I_d = Σ_{i < q^d} irrI (d-1) i be the number of monic irreducible
-- polynomials of degree d over F (`irrI e i` is the indicator that `monicAt (suc e) i` is
-- irreducible). The Gauss identity `Algebra.Polynomial.MonicGauss.gauss-identity` says
--
--     Σ_{d ∣ N} d · I_d = q^N        (N ≥ 1).
--
-- Rewriting it in the divisor-sum form `D` of `Combinatorics.DivisorSumInversion` gives the
-- hypothesis `gauss` of `Combinatorics.IrreducibleCount.irreducible-count`, whose conclusion is
-- I_N = lyndon q N for N ≥ 1. The only hypotheses are the field axioms on Fin q.
--
-- References: Lidl and Niederreiter, Finite Fields, 2nd ed., Theorem 3.25; Gauss, Disquisitiones
-- Arithmeticae (1801), §341.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)

module Combinatorics.IrreducibleCountGauss {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isFieldF : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverseF : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (1≢0F : 𝟙 ≢ 𝟘)
  where

open import Data.Nat.Base using (zero; suc; _*_; _+_; _^_)
import Data.Nat.Properties as ℕP
import Data.Nat.Divisibility as DivN
open import Data.Nat.Solver using (module +-*-Solver)
open import Data.Fin.Base using (toℕ)
import Data.Fin.Base as F
open import Data.Fin.Properties using (_≟_)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong)
open import Relation.Nullary using (Dec; yes; no)
open import Relation.Nullary.Decidable using (does)
open import Function.Base using (_∘_)
open import Algebra.Properties.Monoid.Sum ℕP.+-0-monoid using (sum)
open import Combinatorics.Quasimorphism using (bit)
open import Combinatorics.FinSum using (Σ; Σ-cong; Σ-*)
open import Combinatorics.DivisorSumInversion using (D)
open import Combinatorics.IrreducibleCount using (irreducible-count)
open import Combinatorics.Necklace using (lyndon)
open import Algebra.Polynomial.MonicGauss isFieldF _≟_ inverseF 1≢0F {q = q} (λ x → x) (λ x → x) (λ _ → refl) (λ _ → refl)
  using (gauss-identity)
open import Algebra.Polynomial.MonicDivisorSum isFieldF _≟_ inverseF 1≢0F {q = q} (λ x → x) (λ x → x) (λ _ → refl) (λ _ → refl)
  using (irrI)
open import Algebra.Polynomial.MonicMultiples isFieldF _≟_ inverseF 1≢0F {q = q} (λ x → x) (λ x → x) (λ _ → refl) (λ _ → refl)
  using (ind)
open +-*-Solver

-- The stdlib sum and FinSum.Σ both split off the first term, so they agree.
sum≡Σ : ∀ {n} (f : Fin n → ℕ) → sum f ≡ Σ n f
sum≡Σ {zero} f = refl
sum≡Σ {suc n} f = cong (f F.zero +_) (sum≡Σ (f ∘ F.suc))

-- Pulling out a factor on the right.
Σ-mul-r : ∀ {n} (f : Fin n → ℕ) (c : ℕ) → Σ n (λ i → f i * c) ≡ Σ n f * c
Σ-mul-r f c = trans (Σ-cong (λ i → ℕP.*-comm (f i) c)) (trans (Σ-* c f) (ℕP.*-comm c (Σ _ f)))

-- The indicator `ind` of a decidable proposition is the Boolean indicator `bit (does _)`.
ind-bit : ∀ {Q : Set} (d : Dec Q) → ind d ≡ bit (does d)
ind-bit (yes _) = refl
ind-bit (no _) = refl

-- I_d as a function of d, with I_0 = 0.
Irr : ℕ → ℕ
Irr zero = 0
Irr (suc e) = Σ (q ^ suc e) (irrI e)

-- The inner sum of `gauss-identity` at N, as a function of the index e : Fin (N+1), with e+1 the degree.
gfun : (N : ℕ) → Fin (suc N) → ℕ
gfun N e = sum (λ i → irrI (toℕ e) i * (suc (toℕ e) * ind (DivN._∣?_ (suc (toℕ e)) (suc N))))

-- Gauss identity in the form Σ_{e < N+1} I_{e+1} · (e+1) · [e+1 ∣ N+1] = q^(N+1).
gauss-Σ : ∀ N → Σ (suc N) (λ e → Irr (suc (toℕ e)) * (suc (toℕ e) * ind (DivN._∣?_ (suc (toℕ e)) (suc N))))
  ≡ q ^ suc N
gauss-Σ N = trans (Σ-cong {f = h} {g = gfun N} inner) (trans (sym (sum≡Σ (gfun N))) (gauss-identity N))
  where
  h : Fin (suc N) → ℕ
  h e = Irr (suc (toℕ e)) * (suc (toℕ e) * ind (DivN._∣?_ (suc (toℕ e)) (suc N)))
  inner : ∀ e → h e ≡ gfun N e
  inner e = sym (trans (sum≡Σ (λ i → irrI (toℕ e) i * (suc (toℕ e) * ind (DivN._∣?_ (suc (toℕ e)) (suc N)))))
    (Σ-mul-r (irrI (toℕ e)) (suc (toℕ e) * ind (DivN._∣?_ (suc (toℕ e)) (suc N)))))

-- Splitting off the zero term of the divisor sum D.
D-split : ∀ N → D Irr (suc N) ≡ Σ (suc N) (λ e → bit (does (DivN._∣?_ (suc (toℕ e)) (suc N))) * (suc (toℕ e) * Irr (suc (toℕ e))))
D-split N = cong (λ x → x + Σ (suc N) (λ e → bit (does (DivN._∣?_ (suc (toℕ e)) (suc N))) * (suc (toℕ e) * Irr (suc (toℕ e)))))
  (ℕP.*-zeroʳ (bit (does (DivN._∣?_ 0 (suc N)))))

-- Commutativity of a product of three naturals, by the ring solver.
swap3 : ∀ a b x → a * (b * x) ≡ x * (b * a)
swap3 a b x = solve 3 (λ a b x → a :* (b :* x) := x :* (b :* a)) refl a b x

-- The divisor sum of I equals q^(N+1).
D-gauss : ∀ N → D Irr (suc N) ≡ q ^ suc N
D-gauss N = trans (trans (D-split N) (Σ-cong term)) (gauss-Σ N)
  where
  term : ∀ (e : Fin (suc N)) → bit (does (DivN._∣?_ (suc (toℕ e)) (suc N))) * (suc (toℕ e) * Irr (suc (toℕ e)))
    ≡ Irr (suc (toℕ e)) * (suc (toℕ e) * ind (DivN._∣?_ (suc (toℕ e)) (suc N)))
  term e = trans (swap3 (bit (does (DivN._∣?_ (suc (toℕ e)) (suc N)))) (suc (toℕ e)) (Irr (suc (toℕ e))))
    (cong (λ z → Irr (suc (toℕ e)) * (suc (toℕ e) * z)) (sym (ind-bit (DivN._∣?_ (suc (toℕ e)) (suc N)))))

-- The number I_N of monic irreducible polynomials of degree N equals lyndon q N.
irreducible-count-Gauss : ∀ N → Irr (suc N) ≡ lyndon q (suc N)
irreducible-count-Gauss = irreducible-count q Irr D-gauss
