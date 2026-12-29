{-# OPTIONS --safe --without-K #-}

-- Origin labels of a vertex word, transported along one rotation and one merge.
--
-- Fix a group and a labelling `f` of darts with `f (fl d) ≈ (f d)⁻¹`.  A word evaluates
-- by the fold `ev`.  `CappedAssembly.Prod r s z` says that `z` is a product of conjugates
-- of the vertex values `r i`, one factor for each label in `s`.
--
-- Rotation.  The cyclic shift `P ++ Z ↦ Z ++ P` conjugates the value by `(ev P)⁻¹`
-- (`ev-rot`).  `Prod-conj` therefore keeps the origin list (`prod-rot`).
--
-- Merge.  After the two words have been rotated to `x ∷ A` and `fl x ∷ B`,
--     ev A · ev B ≈ (x⁻¹ · (x · ev A) · x) · ev (fl x ∷ B)          (`ev-handoff`).
-- Conjugation distributes over a labelled product, so the origin lists concatenate
-- (`Prod-++`, `prod-handoff`).  One further rotation sends the value to the contracted
-- word `B ++ A` of `CappedSteps.merge` (`prod-merge`).  This is the bookkeeping of one
-- forest step, not the free-group crossing identity.

module Combinatorics.CappedOrigin where

open import Algebra using (Group)
open import Data.List.Base using (List; []; _∷_; _++_)
open import Combinatorics.CappedAssembly using (Prod; nilP; consP; Prod-cong; Prod-conj)
open import Combinatorics.Quasimorphism using (conj)

module _ {c ℓ} (G : Group c ℓ) where
  open Group G renaming (Carrier to G₀; _∙_ to _*_; _⁻¹ to inv)
  open import Algebra.Properties.Group G using (⁻¹-involutive)

  -- a product of two labelled products, labels in order
  Prod-++ : ∀ {ι : Set} {r : ι → G₀} {s t : List ι} {z w : G₀} →
            Prod G r s z → Prod G r t w → Prod G r (s ++ t) (z * w)
  Prod-++ (nilP p) Q = Prod-cong G (trans (sym (identityˡ _)) (∙-congʳ (sym p))) Q
  Prod-++ (consP {w = w₀} a yr P p) Q =
    consP a yr (Prod-++ P Q) (trans (∙-congʳ p) (assoc _ _ _))

module _ {c ℓ} (G : Group c ℓ) {D : Set} (fl : D → D) (f : D → Group.Carrier G)
         (hf : ∀ d → Group._≈_ G (f (fl d)) (Group._⁻¹ G (f d))) where
  open Group G renaming (Carrier to G₀; _∙_ to _*_; _⁻¹ to inv)
  open import Algebra.Properties.Group G using (⁻¹-involutive)
  open import Relation.Binary.Reasoning.Setoid setoid

  ev : List D → G₀
  ev [] = ε
  ev (d ∷ l) = f d * ev l

  ev-++ : ∀ l m → ev (l ++ m) ≈ ev l * ev m
  ev-++ [] m = sym (identityˡ _)
  ev-++ (d ∷ l) m = trans (∙-congˡ (ev-++ l m)) (sym (assoc (f d) _ _))

  -- z · p ≈ p⁻¹ · (p · z) · p
  private
    rot-step : ∀ p z → z * p ≈ conj G (inv p) (p * z)
    rot-step p z = sym (begin
      conj G (inv p) (p * z)  ≈⟨ ∙-congˡ (⁻¹-involutive p) ⟩
      (inv p * (p * z)) * p   ≈⟨ ∙-congʳ (sym (assoc (inv p) p z)) ⟩
      ((inv p * p) * z) * p   ≈⟨ ∙-congʳ (∙-congʳ (inverseˡ p)) ⟩
      (ε * z) * p             ≈⟨ ∙-congʳ (identityˡ z) ⟩
      z * p                   ∎)

  -- rotating a word conjugates its value by the inverse of the moved prefix
  ev-rot : ∀ P Z → ev (Z ++ P) ≈ conj G (inv (ev P)) (ev (P ++ Z))
  ev-rot P Z = begin
    ev (Z ++ P)                       ≈⟨ ev-++ Z P ⟩
    ev Z * ev P                       ≈⟨ rot-step (ev P) (ev Z) ⟩
    conj G (inv (ev P)) (ev P * ev Z) ≈⟨ ∙-congʳ (∙-congˡ (sym (ev-++ P Z))) ⟩
    conj G (inv (ev P)) (ev (P ++ Z)) ∎

  prod-rot : ∀ {ι : Set} {r : ι → G₀} {s : List ι} P Z →
             Prod G r s (ev (P ++ Z)) → Prod G r s (ev (Z ++ P))
  prod-rot P Z h = Prod-cong G (sym (ev-rot P Z)) (Prod-conj G (inv (ev P)) h)

  -- AB = (x⁻¹ (x A) x) (y B), with y = fl x
  ev-handoff : ∀ x A B →
               ev A * ev B ≈ conj G (inv (f x)) (ev (x ∷ A)) * ev (fl x ∷ B)
  ev-handoff x A B = sym (begin
    conj G (inv (f x)) (ev (x ∷ A)) * ev (fl x ∷ B)
      ≈⟨ ∙-congʳ (sym (rot-step (f x) (ev A))) ⟩
    (ev A * f x) * ev (fl x ∷ B)
      ≈⟨ ∙-congˡ (∙-congʳ (hf x)) ⟩
    (ev A * f x) * (inv (f x) * ev B)
      ≈⟨ assoc _ _ _ ⟩
    ev A * (f x * (inv (f x) * ev B))
      ≈⟨ ∙-congˡ (sym (assoc _ _ _)) ⟩
    ev A * ((f x * inv (f x)) * ev B)
      ≈⟨ ∙-congˡ (∙-congʳ (inverseʳ (f x))) ⟩
    ev A * (ε * ev B)
      ≈⟨ ∙-congˡ (identityˡ _) ⟩
    ev A * ev B ∎)

  -- the two origin lists, concatenated; the value is the product of the tails
  prod-handoff : ∀ {ι : Set} {r : ι → G₀} {s t : List ι} x A B →
                 Prod G r s (ev (x ∷ A)) → Prod G r t (ev (fl x ∷ B)) →
                 Prod G r (s ++ t) (ev A * ev B)
  prod-handoff x A B Ps Pt =
    Prod-cong G (sym (ev-handoff x A B)) (Prod-++ G (Prod-conj G (inv (f x)) Ps) Pt)

  -- the contracted word B ++ A carries the concatenated origins
  prod-merge : ∀ {ι : Set} {r : ι → G₀} {s t : List ι} x A B →
               Prod G r s (ev (x ∷ A)) → Prod G r t (ev (fl x ∷ B)) →
               Prod G r (s ++ t) (ev (B ++ A))
  prod-merge x A B Ps Pt =
    prod-rot A B (Prod-cong G (sym (ev-++ A B)) (prod-handoff x A B Ps Pt))
