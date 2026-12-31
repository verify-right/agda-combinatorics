{-# OPTIONS --safe --without-K #-}
-- A function is determined by its divisor sums.
--
-- For F : ℕ → ℕ and N ≥ 1 let  D F N = Σ_{d ≤ N, d ∣ N} d · F d  (the sum in `lyndon-divisor-sum`).
-- If D F N = D G N for every N ≥ 1, then F n = G n for every n ≥ 1 (`uniqueness`).
-- Proof by induction on n: the top term d = N of D F N is N · F N, and the terms with d < N agree
-- by the induction hypothesis; cancelling N gives F N = G N.
--
-- With Gauss's identity Σ_{d∣N} d · I_d = q^N (the counting step, still open, see
-- ATG-BLOCKERS.md, "Irreducible monic polynomial in every degree") and `lyndon-divisor-sum`, this gives
-- I_N = lyndon q N.
--
-- Reference: Stanley, Enumerative Combinatorics vol. 1, §3.7 (Möbius inversion); this module proves only the
-- uniqueness half, so no Möbius function is needed.
module Combinatorics.DivisorSumInversion where

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _≤_; z≤n; s≤s; NonZero)
import Data.Nat.Properties as ℕP
open import Data.Nat.Divisibility using (_∣?_; n∣n)
open import Data.Fin.Base using (Fin; toℕ; inject₁)
open import Data.Fin.Properties using (toℕ-inject₁; toℕ<n)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Product.Base using (_,_)
open import Relation.Nullary.Decidable using (does; dec-true)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Function.Base using (_∘_)
open import Combinatorics.Quasimorphism using (bit)
open import Combinatorics.FinSum using (Σ; Σ-cong)
open import Combinatorics.LyndonPositivity using (Σ-last; top)

-- The divisor sum of F over the divisors of N (the sum in `lyndon-divisor-sum`).
D : (ℕ → ℕ) → ℕ → ℕ
D F N = Σ (suc N) (λ d → bit (does (toℕ d ∣? N)) * (toℕ d * F (toℕ d)))

-- The sum over the proper divisors d ≤ n of N = suc n.
T : (ℕ → ℕ) → ℕ → ℕ
T F n = Σ (suc n) (λ d → bit (does (toℕ d ∣? suc n)) * (toℕ d * F (toℕ d)))

------------------------------------------------------------------------
-- Splitting off the top term d = N.

toℕ-top : ∀ {n} → toℕ (top {n}) ≡ n
toℕ-top {zero} = refl
toℕ-top {suc n} = cong suc toℕ-top

-- D F (suc n) = T F n + (suc n) · F (suc n).
split : ∀ (F : ℕ → ℕ) (n : ℕ) → D F (suc n) ≡ T F n + suc n * F (suc n)
split F n = trans (Σ-last f) (cong₂ _+_ lower top-term)
  where
  f : Fin (suc (suc n)) → ℕ
  f d = bit (does (toℕ d ∣? suc n)) * (toℕ d * F (toℕ d))

  term : Fin (suc n) → ℕ
  term j = bit (does (toℕ j ∣? suc n)) * (toℕ j * F (toℕ j))

  lower : Σ (suc n) (f ∘ inject₁) ≡ T F n
  lower = Σ-cong {f = f ∘ inject₁} {g = term} (λ j → cong (λ x → bit (does (x ∣? suc n)) * (x * F x)) (toℕ-inject₁ j))

  top-term : f (top {suc n}) ≡ suc n * F (suc n)
  top-term = trans (cong (λ x → bit (does (x ∣? suc n)) * (x * F x)) (toℕ-top {suc n}))
    (trans (cong (λ b → bit b * (suc n * F (suc n))) (dec-true (suc n ∣? suc n) n∣n))
      (ℕP.*-identityˡ _))

------------------------------------------------------------------------
-- Uniqueness.

-- F and G agree on 1, …, n: for each d ≤ n, either d = 0 or F d = G d.
Agree : (ℕ → ℕ) → (ℕ → ℕ) → ℕ → Set
Agree F G n = ∀ d → d ≤ n → (d ≡ 0 ⊎ F d ≡ G d)

-- A term of a divisor sum with d = 0 is 0, so d = 0 needs no hypothesis.
mul-cong : ∀ (F G : ℕ → ℕ) (d : ℕ) → (d ≡ 0 ⊎ F d ≡ G d) → d * F d ≡ d * G d
mul-cong F G d (inj₁ d≡0) = trans (cong (λ x → x * F d) d≡0) (trans refl (cong (λ x → x * G d) (sym d≡0)))
mul-cong F G d (inj₂ e) = cong (d *_) e

T-cong : ∀ (F G : ℕ → ℕ) (n : ℕ) → Agree F G n → T F n ≡ T G n
T-cong F G n agr = Σ-cong {f = tF} {g = tG} (λ j → cong (bit (does (toℕ j ∣? suc n)) *_)
  (mul-cong F G (toℕ j) (agr (toℕ j) (ℕP.<⇒≤pred (toℕ<n j)))))
  where
  tF tG : Fin (suc n) → ℕ
  tF j = bit (does (toℕ j ∣? suc n)) * (toℕ j * F (toℕ j))
  tG j = bit (does (toℕ j ∣? suc n)) * (toℕ j * G (toℕ j))

-- Used for the step: every d ≤ suc n is ≤ n or equal to suc n.
le-split : ∀ {m n} → m ≤ suc n → (m ≤ n) ⊎ (m ≡ suc n)
le-split {zero} _ = inj₁ z≤n
le-split {suc m} {zero} (s≤s z≤n) = inj₂ refl
le-split {suc m} {suc n} (s≤s p) with le-split {m} {n} p
... | inj₁ q = inj₁ (s≤s q)
... | inj₂ q = inj₂ (cong suc q)

-- If the divisor sums agree at N = suc n and F, G agree below N, then F N = G N.
top-agree : ∀ (F G : ℕ → ℕ) (n : ℕ) → D F (suc n) ≡ D G (suc n) → Agree F G n → F (suc n) ≡ G (suc n)
top-agree F G n eq agr = ℕP.*-cancelˡ-≡ (F (suc n)) (G (suc n)) (suc n)
    (ℕP.+-cancelˡ-≡ (T F n) (suc n * F (suc n)) (suc n * G (suc n)) e3)
  where
  e3 : T F n + suc n * F (suc n) ≡ T F n + suc n * G (suc n)
  e3 = trans (sym (split F n)) (trans eq (trans (split G n) (cong (_+ suc n * G (suc n)) (sym (T-cong F G n agr)))))

-- F and G agree below every N, given that their divisor sums agree at every N ≥ 1.
agree : ∀ (F G : ℕ → ℕ) → (∀ N → D F (suc N) ≡ D G (suc N)) → ∀ (n : ℕ) → Agree F G n
agree F G h zero d d≤0 = inj₁ (ℕP.≤-antisym d≤0 z≤n)
agree F G h (suc n) d d≤sn with le-split d≤sn
... | inj₁ d≤n = agree F G h n d d≤n
... | inj₂ refl = inj₂ (top-agree F G n (h n) (agree F G h n))

-- Main statement: equal divisor sums at all N ≥ 1 force F = G on positive integers.
uniqueness : ∀ (F G : ℕ → ℕ) → (∀ N → D F (suc N) ≡ D G (suc N)) → ∀ (n : ℕ) → F (suc n) ≡ G (suc n)
uniqueness F G h n = top-agree F G n (h n) (agree F G h n)
