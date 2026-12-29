{-# OPTIONS --safe --without-K #-}

-- Three right folds of one partner-compatible labelling.
--
-- `f d = F (toDart d)` sends a `CardLe` labelling of image darts to the
-- capped darts.  `CappedLeg.toDart-partner` and the inverse law give
-- `f (fl d) ≈ (f d)⁻¹`.  `CappedOrigin.ev`, the image fold, and
-- `HandleTrace.ev` are the same recursion, so they agree on every word.
-- No function extensionality and no transport between dart types.

open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)

module Combinatorics.OriginEval {N : ℕ} (fl : Fin N → Fin N)
  (fl-inv : ∀ d → fl (fl d) ≡ d) (fl-free : ∀ d → fl d ≢ d) where

open import Algebra using (Group)
open import Data.Bool.Base using (Bool)
open import Data.Fin.Properties using (_≟_)
open import Data.List.Base using (List; []; _∷_)
open import Data.Product.Base using (_×_)
open import Level using (0ℓ)
open import Relation.Binary.PropositionalEquality using (cong)
open import Combinatorics.CappedDart fl fl-inv fl-free using (E; toDart; toOut)
open import Combinatorics.CappedLeg fl fl-inv fl-free using (partner; toDart-partner)
open import Combinatorics.CappedOrigin using (ev)
import Combinatorics.HandleTrace {Fin N} _≟_ fl fl-inv fl-free as HT

module _ {c ℓ} (G : Group c ℓ) (F : E × Bool → Group.Carrier G)
         (law : ∀ d → Group._≈_ G (F (partner d)) (Group._⁻¹ G (F d))) where
  open Group G renaming (Carrier to G₀; _∙_ to _*_; _⁻¹ to inv)

  -- the labelling pulled back along `toDart`
  f : Fin N → G₀
  f d = F (toDart d)

  -- partner values are inverses
  hf : ∀ d → f (fl d) ≈ inv (f d)
  hf d = trans (reflexive (cong F (toDart-partner d))) (law (toDart d))

  -- `CappedOrigin.ev` at this labelling
  e : List (Fin N) → G₀
  e = ev G fl f hf

  -- the same fold on the image word
  wordF : List (E × Bool) → G₀
  wordF [] = ε
  wordF (d ∷ l) = F d * wordF l

  e-wordF : ∀ w → e w ≈ wordF (toOut w)
  e-wordF [] = refl
  e-wordF (d ∷ w) = ∙-cong refl (e-wordF w)

  -- `HandleTrace.ev` is the same recursion
  e-trace : ∀ w → e w ≈ HT.ev G f hf w
  e-trace [] = refl
  e-trace (d ∷ w) = ∙-cong refl (e-trace w)

-- `CardLe.wordG` is `wordF` at universe 0.  The two copies agree by the same induction.
module _ (G : Group 0ℓ 0ℓ) (F : E × Bool → Group.Carrier G)
         (law : ∀ d → Group._≈_ G (F (partner d)) (Group._⁻¹ G (F d)))
         (wordG : List (E × Bool) → Group.Carrier G)
         (wordG-[] : wordG [] ≡ Group.ε G)
         (wordG-∷ : ∀ d l → wordG (d ∷ l) ≡ Group._∙_ G (F d) (wordG l)) where
  open Group G renaming (Carrier to G₀; _∙_ to _*_)

  private
    wF : List (E × Bool) → G₀
    wF = wordF G F law

    wordG≈ : ∀ xs → wF xs ≈ wordG xs
    wordG≈ [] = sym (reflexive wordG-[])
    wordG≈ (d ∷ l) = trans (∙-cong refl (wordG≈ l)) (sym (reflexive (wordG-∷ d l)))

  e-wordG : ∀ w → e G F law w ≈ wordG (toOut w)
  e-wordG w = trans (e-wordF G F law w) (wordG≈ (toOut w))
