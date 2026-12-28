{-# OPTIONS --safe --without-K #-}
-- Cycle counts when the two darts d and e = α d of an edge are deleted from a rotation system.
--
-- Deletion is done in a padded model: the darts stay in `Fin n` and the deleted ones become fixed points.
-- The vertex permutation σ becomes `sc (sc σ d) e` (each dart is cut out of its σ-cycle, `Combinatorics.Shortcut`).
-- The face permutation φ = α ∘ σ becomes `sc (sc (φ ∘ tr d e) e) d`: the transposition exchanges the two face
-- corners at the edge, and cutting out d and e then leaves the faces of the map without the edge.
--
-- Results, for injective σ, φ and d ≠ e, when no deleted dart is alone in its cycle at the moment it is cut:
--   * `vertices-delete`: the padded vertex count grows by 2 (the two deleted darts); the real count is unchanged.
--   * `faces-delete-split`: if d and e lie on one face, the padded face count is F + 3, so the real count is F + 1.
--   * `faces-delete-merge`: otherwise the padded face count is F + 1, so the real count is F − 1.
-- Together with V + F + 2γ ≥ E + 2 this shows that deleting an edge does not increase the genus bound.
--
-- Reference: Mohar, Thomassen, Graphs on Surfaces, §3.2 (deleting an edge changes the number of faces by ±1).
module Combinatorics.DartDeletion where

open import Data.Nat.Base using (ℕ; _+_)
open import Data.Empty using (⊥)
import Data.Nat.Properties as ℕP
open import Data.Fin.Base using (Fin)
open import Function.Definitions using (Injective)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; cong; sym)
open import Combinatorics.Orbit
open import Combinatorics.OrbitCount using (module Count)
open Count using (cycles)
open import Combinatorics.Shortcut
open import Combinatorics.ShortcutCycles
open import Combinatorics.TranspositionCycles

private variable n : ℕ

-- Cutting two points out of one permutation.
cycles-cut2 : (π : Fin n → Fin n) → Injective _≡_ _≡_ π → (x y : Fin n) →
              (π x ≡ x → ⊥) → (sc π x y ≡ y → ⊥) → cycles (sc (sc π x) y) ≡ cycles π + 2
cycles-cut2 π inj x y nx ny =
  trans (cycles-shortcut (sc π x) (shortcut-inj π inj x) y ny)
        (trans (cong (_+ 1) (cycles-shortcut π inj x nx)) (ℕP.+-assoc (cycles π) 1 1))

vertices-delete : (σ : Fin n → Fin n) → Injective _≡_ _≡_ σ → (d e : Fin n) →
                  (σ d ≡ d → ⊥) → (sc σ d e ≡ e → ⊥) → cycles (sc (sc σ d) e) ≡ cycles σ + 2
vertices-delete σ inj d e = cycles-cut2 σ inj d e

-- The face permutation after deletion.
face-delete : (Fin n → Fin n) → Fin n → Fin n → Fin n → Fin n
face-delete φ d e = sc (sc (λ y → φ (tr d e y)) e) d

faces-delete-split : (φ : Fin n → Fin n) → Injective _≡_ _≡_ φ → (d e : Fin n) → (d ≡ e → ⊥) → Reach φ d e →
                     (φ d ≡ e → ⊥) → (sc (λ y → φ (tr d e y)) e d ≡ d → ⊥) →
                     cycles (face-delete φ d e) ≡ cycles φ + 3
faces-delete-split φ inj d e de r nfe nd =
  trans (cycles-cut2 ψ ψinj e d nfe' nd)
        (trans (cong (_+ 2) (cycles-tr-split-right φ inj d e de r)) (ℕP.+-assoc (cycles φ) 1 2))
  where
    ψ : _ → _
    ψ y = φ (tr d e y)
    ψinj : Injective _≡_ _≡_ ψ
    ψinj p = tr-inj d e de (inj p)
    nfe' : ψ e ≡ e → ⊥
    nfe' p = nfe (trans (sym (cong φ (tr-j d e e (λ q → de (sym q)) refl))) p)

faces-delete-merge : (φ : Fin n → Fin n) → Injective _≡_ _≡_ φ → (d e : Fin n) → (d ≡ e → ⊥) → (Reach φ d e → ⊥) →
                     (φ d ≡ e → ⊥) → (sc (λ y → φ (tr d e y)) e d ≡ d → ⊥) →
                     cycles (face-delete φ d e) + 1 ≡ cycles φ + 2
faces-delete-merge φ inj d e de nr nfe nd =
  trans (cong (_+ 1) (cycles-cut2 ψ ψinj e d nfe' nd))
        (trans (ℕP.+-assoc (cycles ψ) 2 1)
          (trans (sym (ℕP.+-assoc (cycles ψ) 1 2)) (cong (_+ 2) m)))
  where
    ψ : _ → _
    ψ y = φ (tr d e y)
    ψinj : Injective _≡_ _≡_ ψ
    ψinj p = tr-inj d e de (inj p)
    nfe' : ψ e ≡ e → ⊥
    nfe' p = nfe (trans (sym (cong φ (tr-j d e e (λ q → de (sym q)) refl))) p)
    m : cycles ψ + 1 ≡ cycles φ
    m = cycles-tr-merge-right φ inj d e de nr
