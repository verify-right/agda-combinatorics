{-# OPTIONS --safe --without-K #-}

-- Words with paired letters: planar chords cost nothing, a crossing pair costs one commutator.
--
-- A word over darts (letters with a partner `fl d`) is evaluated in a group by a map `f` with
-- f (fl d) ≈ (f d)⁻¹.  `Reduces n w` says that w is reduced to the empty word by deleting adjacent
-- pairs d (fl d) (a planar chord) and by n applications of the crossing step
--   x A y B x⁻¹ C y⁻¹ D  ↦  C B A D   (`Combinatorics.CrossingReduction`).
-- Then the value of w is a product of n commutators (`Quasimorphism.Handles`), in every group.
-- This is the algebraic half of the classification of one-face surfaces (Massey, Algebraic Topology:
-- An Introduction, Ch. 1; Stillwell, Classical Topology and Combinatorial Group Theory, §1.3).
-- The identification of n with the Euler genus of the rotation system is not proved here.

module Combinatorics.ChordReduction {D : Set} (fl : D → D) where

open import Algebra using (Group)
open import Data.List using (List; []; _∷_; _++_)
open import Data.Nat.Base using (ℕ; suc)
open import Data.Product.Base using (Σ; _×_; _,_; ∃₂)
open import Combinatorics.Quasimorphism using (comm; Handles; module Handles)
open import Combinatorics.CrossingReduction using (crossing-reduction)

data Reduces : ℕ → List D → Set where
  nil   : Reduces 0 []
  adj   : ∀ {n A C} d → Reduces n (A ++ C) → Reduces n (A ++ d ∷ fl d ∷ C)
  cross : ∀ {n} x y A B C E → Reduces n (C ++ B ++ A ++ E) →
          Reduces (suc n) (x ∷ A ++ y ∷ B ++ fl x ∷ C ++ fl y ∷ E)

module _ {c ℓ} (G : Group c ℓ) (f : D → Group.Carrier G)
         (hf : ∀ d → Group._≈_ G (f (fl d)) (Group._⁻¹ G (f d))) where
  open Group G renaming (Carrier to G₀; _∙_ to _*_; _⁻¹ to inv)
  open import Relation.Binary.Reasoning.Setoid setoid
  open import Algebra.Properties.Group G using (⁻¹-involutive)

  ev : List D → G₀
  ev [] = ε
  ev (d ∷ l) = f d * ev l

  ev-++ : ∀ a b → ev (a ++ b) ≈ ev a * ev b
  ev-++ [] b = sym (identityˡ _)
  ev-++ (d ∷ a) b = trans (∙-congˡ (ev-++ a b)) (sym (assoc _ _ _))

  reduces-handles : ∀ {n w} → Reduces n w → Σ G₀ λ g → Handles G n g × ev w ≈ g
  reduces-handles nil = ε , Handles.nil , refl
  reduces-handles (adj {n} {A} {C} d r) with reduces-handles r
  ... | g , h , p = g , h , (begin
      ev (A ++ d ∷ fl d ∷ C)
        ≈⟨ ev-++ A _ ⟩
      ev A * (f d * (f (fl d) * ev C))
        ≈⟨ ∙-congˡ (∙-congˡ (∙-congʳ (hf d))) ⟩
      ev A * (f d * (inv (f d) * ev C))
        ≈⟨ ∙-congˡ (trans (sym (assoc _ _ _)) (trans (∙-congʳ (inverseʳ _)) (identityˡ _))) ⟩
      ev A * ev C
        ≈⟨ sym (ev-++ A C) ⟩
      ev (A ++ C) ≈⟨ p ⟩ g ∎)
  reduces-handles (cross x y A B C E r) with reduces-handles r
  ... | g , h , p with crossing-reduction G (f x) (f y) (ev A) (ev B) (ev C) (ev E)
  ... | a , b , cr = g * comm G a b , Handles.snoc a b h , (begin
      ev (x ∷ A ++ y ∷ B ++ fl x ∷ C ++ fl y ∷ E)
        ≈⟨ ∙-congˡ (trans (ev-++ A _) (∙-congˡ (∙-congˡ (trans (ev-++ B _) (∙-congˡ (∙-congˡ (ev-++ C _))))))) ⟩
      f x * (ev A * (f y * (ev B * (f (fl x) * (ev C * (f (fl y) * ev E))))))
        ≈⟨ ∙-congˡ (∙-congˡ (∙-congˡ (∙-congˡ (∙-congʳ (hf x))))) ⟩
      f x * (ev A * (f y * (ev B * (inv (f x) * (ev C * (f (fl y) * ev E))))))
        ≈⟨ ∙-congˡ (∙-congˡ (∙-congˡ (∙-congˡ (∙-congˡ (∙-congˡ (∙-congʳ (hf y))))))) ⟩
      f x * (ev A * (f y * (ev B * (inv (f x) * (ev C * (inv (f y) * ev E))))))
        ≈⟨ ∙-congˡ (∙-congˡ (∙-congˡ (∙-congˡ (∙-congˡ (∙-congˡ (∙-congˡ (sym (identityʳ _)))))))) ⟩
      f x * (ev A * (f y * (ev B * (inv (f x) * (ev C * (inv (f y) * (ev E * ε)))))))
        ≈⟨ cr ⟩
      (ev C * (ev B * (ev A * (ev E * ε)))) * comm G a b
        ≈⟨ ∙-congʳ (trans (∙-congˡ (∙-congˡ (∙-congˡ (identityʳ _)))) (sym (trans (ev-++ C _) (∙-congˡ (trans (ev-++ B _) (∙-congˡ (ev-++ A _))))))) ⟩
      ev (C ++ B ++ A ++ E) * comm G a b
        ≈⟨ ∙-congʳ p ⟩
      g * comm G a b ∎)
