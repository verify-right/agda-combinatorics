{-# OPTIONS --safe --without-K #-}
-- Lyndon counts are positive, by Gauss's formula alone.
--
-- Let L d = lyndon k d (the number of Lyndon words of length d over k letters). Gauss's formula
-- (`lyndon-divisor-sum`) says k^N = Σ_{d ∣ N} d · L d. For k ≥ 2 and N ≥ 1 the proper divisors
-- contribute at most Σ_{d<N} k^d < k^N, so the term d = N, which is N · L N, is positive.
--
--   * `Σ-last`: a sum over Fin (suc n) is the sum over the first n terms plus the top term;
--   * `geom`: Σ_{d<n} k^d < k^n for k ≥ 2;
--   * `lyndon-positive`: 0 < lyndon k (suc N).
--
-- Reference: Stanley, Enumerative Combinatorics vol. 2, §7.24 (Lyndon words, necklaces); C. Moreau, Sur les
-- permutations circulaires distinctes (1872), as cited in Combinatorics.Necklace.
module Combinatorics.LyndonPositivity where

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _^_; _≤_; _<_; z≤n; s≤s)
import Data.Nat.Properties as ℕP
open import Data.Nat.Divisibility using (_∣?_; n∣n)
open import Data.Fin.Base using (Fin; toℕ; zero; suc; inject₁)
open import Relation.Nullary.Decidable using (does; dec-true)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; sym; trans)
open import Data.Empty using (⊥-elim)
open import Data.Bool.Base using (true; false)
open import Data.Fin.Properties using (toℕ-inject₁)
open import Function.Base using (_∘_)
open import Combinatorics.Quasimorphism using (bit)
open import Combinatorics.FinSum using (Σ; Σ-*; Σ-mono)
open import Combinatorics.Necklace using (lyndon; lyndon-divisor-sum)

------------------------------------------------------------------------
-- Sums over Fin (suc n) split off the top term.

-- The top element of Fin (suc n), with value n.
top : ∀ {n} → Fin (suc n)
top {zero}  = zero
top {suc n} = suc top

Σ-last : ∀ {n} (f : Fin (suc n) → ℕ) → Σ (suc n) f ≡ Σ n (f ∘ inject₁) + f top
Σ-last {zero} f = ℕP.+-identityʳ (f zero)
Σ-last {suc n} f = trans (cong (f zero +_) (Σ-last (f ∘ suc)))
                         (sym (ℕP.+-assoc (f zero) _ _))

------------------------------------------------------------------------
-- Geometric bound: Σ_{d<n} k^d < k^n for k ≥ 2.

geom-step : ∀ k S K → 2 ≤ k → suc S ≤ K → suc (suc (k * S)) ≤ k * K
geom-step k S K hk h =
  ℕP.≤-trans (ℕP.+-mono-≤ hk ℕP.≤-refl)
    (ℕP.≤-trans (ℕP.≤-reflexive (sym (ℕP.*-suc k S))) (ℕP.*-monoʳ-≤ k h))

geom : ∀ k → 2 ≤ k → ∀ n → suc (Σ n (λ d → k ^ toℕ d)) ≤ k ^ n
geom k hk zero = s≤s z≤n
geom k hk (suc m) = ℕP.≤-trans (ℕP.≤-reflexive e1) (geom-step k S (k ^ m) hk (geom k hk m))
  where
  S : ℕ
  S = Σ m (λ d → k ^ toℕ d)
  e1 : suc (Σ (suc m) (λ d → k ^ toℕ d)) ≡ suc (suc (k * S))
  e1 = cong suc (cong suc (Σ-* k (λ (d : Fin m) → k ^ toℕ d)))

------------------------------------------------------------------------
-- Lyndon counts. Write L e = lyndon k e; the Gauss term of d is bit(d ∣ N) · (d · L d).

module _ (k : ℕ) where

  L : ℕ → ℕ
  L = lyndon k

  -- The top element of Fin (suc n) has value n.
  toℕ-top′ : ∀ n → toℕ (top {n}) ≡ n
  toℕ-top′ zero    = refl
  toℕ-top′ (suc n) = cong suc (toℕ-top′ n)

  -- Gauss's formula at N = suc n, with the top term d = N split off.
  gauss-split : ∀ n → k ^ suc n ≡
                  Σ (suc n) (λ d → bit (does (toℕ (inject₁ d) ∣? suc n)) * (toℕ (inject₁ d) * L (toℕ (inject₁ d))))
                  + bit (does (toℕ (top {suc n}) ∣? suc n)) * (toℕ (top {suc n}) * L (toℕ (top {suc n})))
  gauss-split n = trans (lyndon-divisor-sum k (suc n))
                        (Σ-last {suc n} (λ d → bit (does (toℕ d ∣? suc n)) * (toℕ d * L (toℕ d))))

  -- The top term is (suc n) · L (suc n), since N ∣ N.
  top-term : ∀ n → bit (does (toℕ (top {suc n}) ∣? suc n)) * (toℕ (top {suc n}) * L (toℕ (top {suc n})))
                   ≡ suc n * L (suc n)
  top-term n = trans (cong (λ j → bit (does (j ∣? suc n)) * (j * L j)) (toℕ-top′ (suc n)))
                     (trans (cong (λ b → b * (suc n * L (suc n))) (cong bit (dec-true (suc n ∣? suc n) n∣n)))
                            (ℕP.*-identityˡ (suc n * L (suc n))))

  -- e · L e ≤ k^e for every e.
  bound-e : ∀ e → e * L e ≤ k ^ e
  bound-e zero    = z≤n
  bound-e (suc n) = ℕP.≤-trans (ℕP.≤-reflexive (sym (top-term n)))
                      (ℕP.≤-trans (ℕP.m≤n+m _ _) (ℕP.≤-reflexive (sym (gauss-split n))))

  -- A Gauss term bit(e ∣ N) · (e · L e) is at most k^e.
  term-bound : ∀ {N} (d : Fin (suc N)) →
               bit (does (toℕ d ∣? N)) * (toℕ d * L (toℕ d)) ≤ k ^ toℕ d
  term-bound {N} d = ℕP.≤-trans (bit-le (does (toℕ d ∣? N))) (bound-e (toℕ d))
    where
    bit-le : ∀ b → bit b * (toℕ d * L (toℕ d)) ≤ toℕ d * L (toℕ d)
    bit-le false = z≤n
    bit-le true  = ℕP.≤-reflexive (ℕP.*-identityˡ _)

  -- If suc A ≤ A + N · y then y > 0, because N · 0 = 0 would give suc A ≤ A.
  pos-from : ∀ A N y → suc A ≤ A + N * y → 0 < y
  pos-from A N zero h = ⊥-elim (ℕP.n≮n A (ℕP.≤-trans h (ℕP.≤-reflexive
                          (trans (cong (A +_) (ℕP.*-zeroʳ N)) (ℕP.+-identityʳ A)))))
  pos-from A N (suc y) h = s≤s z≤n

  -- Positivity of Lyndon counts, for k ≥ 2 and N = suc n.
  lyndon-positive : 2 ≤ k → ∀ n → 0 < L (suc n)
  lyndon-positive hk n = pos-from A (suc n) (L (suc n)) bound
    where
    N = suc n
    A : ℕ
    A = Σ N (λ d → bit (does (toℕ (inject₁ d) ∣? N)) * (toℕ (inject₁ d) * L (toℕ (inject₁ d))))
    A-le : A ≤ Σ N (λ d → k ^ toℕ d)
    A-le = Σ-mono (λ d → ℕP.≤-trans (term-bound {N} (inject₁ d))
                           (ℕP.≤-reflexive (cong (k ^_) (toℕ-inject₁ d))))
    bound : suc A ≤ A + N * L N
    bound = ℕP.≤-trans (s≤s A-le)
              (ℕP.≤-trans (geom k hk N) (ℕP.≤-reflexive (trans (gauss-split n) (cong (A +_) (top-term n)))))
