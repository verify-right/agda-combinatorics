{-# OPTIONS --safe --without-K #-}
-- Cutting four points out of one permutation.
--
-- For injective π : Fin n → Fin n and points x₁ … x₄, short-cut them one after the other
-- (`Combinatorics.Shortcut.sc`). If no point is alone in its cycle when it is cut, the cycle count grows by 4
-- (`cycles-cut4`). This is the vertex-free half of the face contraction used for crossing pairs: the four
-- darts of x A y B x⁻¹ C y⁻¹ D are cut out of the face permutation.
module Combinatorics.CutFour where

open import Data.Nat.Base using (ℕ; _+_)
import Data.Nat.Properties as ℕP
open import Data.Empty using (⊥)
open import Data.Fin.Base using (Fin)
open import Function.Definitions using (Injective)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; cong)
open import Combinatorics.OrbitCount using (module Count)
open Count using (cycles)
open import Combinatorics.Shortcut
open import Combinatorics.ShortcutCycles
open import Combinatorics.DartDeletion using (cycles-cut2)

private variable n : ℕ

cut4 : (Fin n → Fin n) → Fin n → Fin n → Fin n → Fin n → Fin n → Fin n
cut4 π x₁ x₂ x₃ x₄ = sc (sc (sc (sc π x₁) x₂) x₃) x₄

cycles-cut4 : (π : Fin n → Fin n) → Injective _≡_ _≡_ π → (x₁ x₂ x₃ x₄ : Fin n) →
  (π x₁ ≡ x₁ → ⊥) → (sc π x₁ x₂ ≡ x₂ → ⊥) →
  (sc (sc π x₁) x₂ x₃ ≡ x₃ → ⊥) → (sc (sc (sc π x₁) x₂) x₃ x₄ ≡ x₄ → ⊥) →
  cycles (cut4 π x₁ x₂ x₃ x₄) ≡ cycles π + 4
cycles-cut4 π inj x₁ x₂ x₃ x₄ n₁ n₂ n₃ n₄ =
  trans (cycles-shortcut _ inj₃ x₄ n₄)
    (trans (cong (_+ 1) (cycles-shortcut _ inj₂ x₃ n₃))
      (trans (cong (λ k → k + 1 + 1) (cycles-cut2 π inj x₁ x₂ n₁ n₂))
        (trans (cong (_+ 1) (ℕP.+-assoc (cycles π) 2 1)) (ℕP.+-assoc (cycles π) 3 1))))
  where
    inj₁ = shortcut-inj π inj x₁
    inj₂ = shortcut-inj _ inj₁ x₂
    inj₃ = shortcut-inj _ inj₂ x₃
