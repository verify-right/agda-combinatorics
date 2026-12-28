{-# OPTIONS --safe --without-K #-}
-- Edge bound for a map given by a rotation system.
--
-- A map with n = 2E darts is a pair of permutations (σ, α) of Fin n, α an involution without fixed points.
-- V = cycles σ and F = cycles φ with φ = σ ∘ α. The map is *simple* when φ has no orbit of size 1 or 2
-- (every face has at least three darts). The genus γ is defined through the Euler relation V + F + 2γ = E + 2
-- (connected maps; Mohar–Thomassen, Graphs on Surfaces, §3.2).
--
-- Result (`edge-bound-map`): for a simple map, E + 6 ≤ 3(V + 2γ), hence 2E ≤ 12(V + γ) (`pair-bound-map`).
-- The face count 3F ≤ 2E is `Combinatorics.OrbitCount.Count.three-cycles≤`.
module Combinatorics.RotationMap where

open import Data.Nat.Base using (ℕ; _+_; _*_; _≤_)
open import Data.Fin.Base using (Fin)
open import Data.Fin.Permutation using (Permutation; _⟨$⟩ʳ_; _∘ₚ_)
open import Data.Empty using (⊥)
open import Relation.Binary.PropositionalEquality using (_≡_; subst; sym)
open import Combinatorics.OrbitCount using (module Count)
open Count using (cycles; three-cycles≤)
open import Combinatorics.RotationSystem using (module EdgeBound; module PairBound)

record SimpleMap (E : ℕ) : Set where
  field
    σ α        : Permutation (2 * E) (2 * E)
    α-involution : ∀ x → α ⟨$⟩ʳ (α ⟨$⟩ʳ x) ≡ x
    α-free       : ∀ x → α ⟨$⟩ʳ x ≡ x → ⊥

  φ : Permutation (2 * E) (2 * E)
  φ = α ∘ₚ σ        -- the face permutation, the composite of α and σ in one order; the other order is conjugate to it

  field
    face-1 : ∀ x → φ ⟨$⟩ʳ x ≡ x → ⊥
    face-2 : ∀ x → φ ⟨$⟩ʳ (φ ⟨$⟩ʳ x) ≡ x → ⊥

  V F : ℕ
  V = cycles (σ ⟨$⟩ʳ_)
  F = cycles (φ ⟨$⟩ʳ_)

  face-bound : 3 * F ≤ 2 * E
  face-bound = three-cycles≤ φ face-1 face-2

-- Euler relation as the definition of the genus γ.
edge-bound-map : ∀ {E} (M : SimpleMap E) γ → SimpleMap.V M + SimpleMap.F M + 2 * γ ≡ E + 2 →
                 E + 6 ≤ 3 * (SimpleMap.V M + 2 * γ)
edge-bound-map {E} M γ eul = EdgeBound.edge-bound (SimpleMap.V M) E (SimpleMap.F M) γ eul (SimpleMap.face-bound M)

pair-bound-map : ∀ {E} (M : SimpleMap E) γ → SimpleMap.V M + SimpleMap.F M + 2 * γ ≡ E + 2 →
                 2 * E ≤ 12 * (SimpleMap.V M + γ)
pair-bound-map {E} M γ eul = PairBound.pair-bound (SimpleMap.V M) E γ (edge-bound-map M γ eul)
