{-# OPTIONS --safe --without-K #-}
-- Monic irreducible polynomials are counted by Lyndon words, given Gauss's identity as a hypothesis.
--
-- Let q ≥ 2 and let I : ℕ → ℕ count monic irreducible polynomials of each degree over F_q. Gauss's identity
--
--     Σ_{d ∣ N} d · I_d = q^N                                                    (Gauss)
--
-- is the hypothesis `gauss` of this module. The identity is proved for a field on Fin q in
-- `Combinatorics.IrreducibleCountGauss`, which applies this module with `gauss` discharged. Together with
-- `Combinatorics.Necklace.lyndon-divisor-sum`, which states the same identity for the Lyndon counts lyndon q,
-- uniqueness of divisor sums (`Combinatorics.DivisorSumInversion.uniqueness`) gives
--
--     I_N = lyndon q N       for every N ≥ 1.
--
-- Consequence: `Combinatorics.LyndonPositivity.lyndon-positive` gives I_N > 0 for q ≥ 2, so a monic
-- irreducible polynomial of every degree N ≥ 1 exists over F_q.
--
-- Reference: Gauss, Disquisitiones Arithmeticae (1801), §341 (the cyclotomic count); Lidl and Niederreiter,
-- Finite Fields, Encyclopedia of Mathematics 20, 2nd ed., Cambridge 1997, Theorem 3.25 (number of monic
-- irreducibles of degree n over F_q, with the Möbius form of Gauss's identity).
module Combinatorics.IrreducibleCount where

open import Data.Nat.Base using (ℕ; suc; _^_)
open import Relation.Binary.PropositionalEquality using (_≡_; trans)
open import Combinatorics.Necklace using (lyndon; lyndon-divisor-sum)
open import Combinatorics.DivisorSumInversion using (D; uniqueness)

module _ (q : ℕ) (I : ℕ → ℕ) (gauss : ∀ N → D I (suc N) ≡ q ^ suc N) where

  -- The monic irreducible count equals the Lyndon count, degree by degree.
  irreducible-count : ∀ N → I (suc N) ≡ lyndon q (suc N)
  irreducible-count = uniqueness I (lyndon q) (λ N → trans (gauss N) (lyndon-divisor-sum q (suc N)))
