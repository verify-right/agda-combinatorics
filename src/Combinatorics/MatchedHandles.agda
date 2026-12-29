{-# OPTIONS --safe --without-K #-}

-- A matched word of n crossing steps evaluates to a product of n commutators, in every group.
-- `Combinatorics.MatchedReduction.Reduces` has a prefix in the crossing step; the value of the
-- prefix factors out on the left, since x A y B x⁻¹ C y⁻¹ E = C B A E · [a, b]
-- (`Combinatorics.CrossingReduction`).

open import Data.List.Base using (List)
open import Relation.Binary.Definitions using (DecidableEquality)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)

module Combinatorics.MatchedHandles {D : Set} (_≟_ : DecidableEquality D) (fl : D → D)
  (fl-inv : ∀ d → fl (fl d) ≡ d) (fl-free : ∀ d → fl d ≢ d) where

open import Algebra using (Group)
open import Data.List using (List; []; _∷_; _++_)
open import Data.Nat.Base using (suc)
open import Data.Product.Base using (Σ; _×_; _,_)
open import Combinatorics.Quasimorphism using (comm; Handles; module Handles)
open import Combinatorics.CrossingReduction using (crossing-reduction)
open import Combinatorics.MatchedReduction _≟_ fl fl-inv fl-free

module _ {c ℓ} (G : Group c ℓ) (f : D → Group.Carrier G)
         (hf : ∀ d → Group._≈_ G (f (fl d)) (Group._⁻¹ G (f d))) where
  open Group G renaming (Carrier to G₀; _∙_ to _*_; _⁻¹ to inv)
  open import Relation.Binary.Reasoning.Setoid setoid

  ev : List D → G₀
  ev [] = ε
  ev (d ∷ l) = f d * ev l

  ev-++ : ∀ a b → ev (a ++ b) ≈ ev a * ev b
  ev-++ [] b = sym (identityˡ _)
  ev-++ (d ∷ a) b = trans (∙-congˡ (ev-++ a b)) (sym (assoc _ _ _))

  matched-handles : ∀ {n w} → Reduces n w → Σ G₀ λ g → Handles G n g × ev w ≈ g
  matched-handles nil = ε , Handles.nil , refl
  matched-handles (adj {n} {A} {C} d r) with matched-handles r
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
  matched-handles (cross P x y A B C E r) with matched-handles r
  ... | g , h , p with crossing-reduction G (f x) (f y) (ev A) (ev B) (ev C) (ev E)
  ... | a , b , cr = g * comm G a b , Handles.snoc a b h , (begin
      ev (P ++ x ∷ A ++ y ∷ B ++ fl x ∷ C ++ fl y ∷ E)
        ≈⟨ ev-++ P _ ⟩
      ev P * ev (x ∷ A ++ y ∷ B ++ fl x ∷ C ++ fl y ∷ E)
        ≈⟨ ∙-congˡ inner ⟩
      ev P * (ev (C ++ B ++ A ++ E) * comm G a b)
        ≈⟨ sym (assoc _ _ _) ⟩
      (ev P * ev (C ++ B ++ A ++ E)) * comm G a b
        ≈⟨ ∙-congʳ (sym (ev-++ P _)) ⟩
      ev (P ++ C ++ B ++ A ++ E) * comm G a b
        ≈⟨ ∙-congʳ p ⟩
      g * comm G a b ∎)
    where
    inner : ev (x ∷ A ++ y ∷ B ++ fl x ∷ C ++ fl y ∷ E) ≈ ev (C ++ B ++ A ++ E) * comm G a b
    inner = begin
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
      ev (C ++ B ++ A ++ E) * comm G a b ∎

  -- Every matched word is a product of commutators.
  matched-product : ∀ {w} → Closed w → Σ _ λ n → Σ G₀ λ g → Handles G n g × ev w ≈ g
  matched-product cw with matched-reduces _ cw
  ... | n , r with matched-handles r
  ... | g , h , p = n , g , h , p
