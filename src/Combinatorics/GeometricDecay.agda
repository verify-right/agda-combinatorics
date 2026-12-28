{-# OPTIONS --safe --without-K #-}
-- Linear recurrences with a contraction factor 95/96, in ℕ without subtraction.
--
-- If 96 c(i+1) ≤ 95 c(i) + D for all i, then 96ⁱ c(i) + 95ⁱ D ≤ 95ⁱ c(0) + 96ⁱ D.
-- Equivalently c(i) − D ≤ (95/96)ⁱ (c(0) − D). This is the iteration of the stage-merging step
-- in the planar separator bound (Czygrinow–Hańćkowiak–Wawrzyniak 2008; Chang 2023, Lemma 4.2).
module Combinatorics.GeometricDecay where

open import Data.Nat.Base
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Data.Nat.Properties as ℕP using (≤-trans; ≤-reflexive; +-mono-≤; *-monoʳ-≤; m≤m+n)
open import Data.Nat.Solver using (module +-*-Solver)
open +-*-Solver

-- The recurrence is assumed only below N, and the conclusion holds up to N.
geometric-decay-upto : (c : ℕ → ℕ) (D N : ℕ) → (∀ i → i < N → 96 * c (suc i) ≤ 95 * c i + D) →
                       ∀ i → i ≤ N → 96 ^ i * c i + 95 ^ i * D ≤ 95 ^ i * c 0 + 96 ^ i * D
geometric-decay-upto c D N h zero le = ℕP.≤-refl
geometric-decay-upto c D N h (suc i) le =
  ≤-trans (≤-reflexive e1)
  (≤-trans (+-mono-≤ s1 (≤-refl {95 * (b * D)}))
  (≤-trans (≤-reflexive e2)
  (≤-trans (+-mono-≤ (≤-refl {a * D}) s2)
  (≤-reflexive e3))))
  where
    a = 96 ^ i
    b = 95 ^ i
    ci = c i
    c1 = c (suc i)
    c0 = c 0
    ih = geometric-decay-upto c D N h i (ℕP.<⇒≤ le)
    ≤-refl = ℕP.≤-refl
    s1 : a * (96 * c1) ≤ a * (95 * ci + D)
    s1 = *-monoʳ-≤ a (h i le)
    s2 : 95 * (a * ci + b * D) ≤ 95 * (b * c0 + a * D)
    s2 = *-monoʳ-≤ 95 ih
    e1 : 96 ^ suc i * c1 + 95 ^ suc i * D ≡ a * (96 * c1) + 95 * (b * D)
    e1 = solve 4 (λ a b c1 d → (con 96 :* a) :* c1 :+ (con 95 :* b) :* d := a :* (con 96 :* c1) :+ con 95 :* (b :* d)) refl a b c1 D
    e2 : a * (95 * ci + D) + 95 * (b * D) ≡ a * D + 95 * (a * ci + b * D)
    e2 = solve 4 (λ a ci d b → a :* (con 95 :* ci :+ d) :+ con 95 :* (b :* d) := a :* d :+ con 95 :* (a :* ci :+ b :* d)) refl a ci D b
    e3 : a * D + 95 * (b * c0 + a * D) ≡ 95 ^ suc i * c0 + 96 ^ suc i * D
    e3 = solve 4 (λ a b c0 d → a :* d :+ con 95 :* (b :* c0 :+ a :* d) := (con 95 :* b) :* c0 :+ (con 96 :* a) :* d) refl a b c0 D

geometric-decay : (c : ℕ → ℕ) (D : ℕ) → (∀ i → 96 * c (suc i) ≤ 95 * c i + D) →
                  ∀ i → 96 ^ i * c i + 95 ^ i * D ≤ 95 ^ i * c 0 + 96 ^ i * D
geometric-decay c D h i = geometric-decay-upto c D i (λ j _ → h j) i ℕP.≤-refl

-- 2 · 95⁹⁶ ≤ 96⁹⁶, that is (96/95)⁹⁶ ≥ 2.
half-96 : 2 * 95 ^ 96 ≤ 96 ^ 96
half-96 = ℕP.≤ᵇ⇒≤ _ _ tt
  where open import Data.Unit.Base using (tt)

-- Generic: 2 a ≤ b implies 2ᵍ aᵍ ≤ bᵍ. Kept abstract so that no large numeral is normalised.
gain-gen : ∀ a b → 2 * a ≤ b → ∀ g → 2 ^ g * a ^ g ≤ b ^ g
gain-gen a b h zero = ℕP.≤-refl
gain-gen a b h (suc g) =
  ≤-trans (≤-reflexive (solve 3 (λ x y z → (con 2 :* x) :* (z :* y) := (con 2 :* z) :* (x :* y)) refl (2 ^ g) (a ^ g) a))
          (ℕP.*-mono-≤ h (gain-gen a b h g))

-- 2ᵍ · 95^(96 g) ≤ 96^(96 g).
gain : ∀ g → 2 ^ g * 95 ^ (96 * g) ≤ 96 ^ (96 * g)
gain g = subst₂ (λ x y → 2 ^ g * x ≤ y) (ℕP.^-*-assoc 95 96 g) (ℕP.^-*-assoc 96 96 g) (gain-gen (95 ^ 96) (96 ^ 96) half-96 g)
  where open import Relation.Binary.PropositionalEquality using (subst₂)

-- Final form: after 96 g steps the excess over D is at most V4, if the start is at most 2ᵍ V4.
-- The recurrence is needed only for i < 96 g.
decay-final-upto : (c : ℕ → ℕ) (D V4 g : ℕ) → (∀ i → i < 96 * g → 96 * c (suc i) ≤ 95 * c i + D) →
                   c 0 ≤ 2 ^ g * V4 → c (96 * g) ≤ V4 + D
decay-final-upto c D V4 g h start = ℕP.*-cancelˡ-≤ (2 ^ g) {{ℕP.m^n≢0 2 g}} (ℕP.*-cancelˡ-≤ (96 ^ N) {{ℕP.m^n≢0 96 N}} main)
  where
    N = 96 * g
    open import Relation.Binary.PropositionalEquality using (trans; sym; cong)
    gd : 96 ^ N * c N ≤ 95 ^ N * c 0 + 96 ^ N * D
    gd = ≤-trans (m≤m+n _ (95 ^ N * D)) (geometric-decay-upto c D N h N ℕP.≤-refl)
    main : 96 ^ N * (2 ^ g * c N) ≤ 96 ^ N * (2 ^ g * (V4 + D))
    main = ≤-trans (≤-reflexive (solve 3 (λ a b x → a :* (b :* x) := b :* (a :* x)) refl (96 ^ N) (2 ^ g) (c N)))
           (≤-trans (*-monoʳ-≤ (2 ^ g) gd)
           (≤-trans (≤-reflexive (solve 4 (λ b p x a → b :* (p :* x :+ a) := b :* p :* x :+ b :* a) refl (2 ^ g) (95 ^ N) (c 0) (96 ^ N * D)))
           (≤-trans (+-mono-≤ (*-monoˡ-≤ (c 0) (gain g)) ℕP.≤-refl)
           (≤-trans (+-mono-≤ (*-monoʳ-≤ (96 ^ N) start) ℕP.≤-refl)
           (≤-reflexive (solve 4 (λ a b v d → a :* (b :* v) :+ b :* (a :* d) := a :* (b :* (v :+ d))) refl (96 ^ N) (2 ^ g) V4 D)
              )))))
      where open import Data.Nat.Properties using (*-monoˡ-≤)

decay-final : (c : ℕ → ℕ) (D V4 g : ℕ) → (∀ i → 96 * c (suc i) ≤ 95 * c i + D) →
              c 0 ≤ 2 ^ g * V4 → c (96 * g) ≤ V4 + D
decay-final c D V4 g h = decay-final-upto c D V4 g (λ i _ → h i)
