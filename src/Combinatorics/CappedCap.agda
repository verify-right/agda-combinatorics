{-# OPTIONS --safe --without-K #-}

-- The reversed partner word evaluates to the inverse.
--
-- Fix a group and a labelling `f` with `f (fl d) ≈ (f d)⁻¹`.  `CappedOrigin.ev`
-- folds a word.  The reversed partner word `reverse (map fl out)` evaluates to
-- the inverse of `ev out` (`ev-reverse`).  The law `fl (fl d) ≡ d` is not used.
--
-- `CappedSystem.cap out` is that list, so `ev (cap out) ≈ (ev out)⁻¹` (`ev-cap`).
-- `fl-inv` and `fl-free` are only the parameters of `CappedSystem`.  No handle
-- product is built.

module Combinatorics.CappedCap where

open import Algebra using (Group)
open import Data.Fin.Base using (Fin)
open import Data.List.Base using (List; []; _∷_; _++_; map; reverse)
open import Data.List.Properties using (reverse-++)
open import Data.Nat.Base using (ℕ)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
import Relation.Binary.PropositionalEquality as ≡

module _ {c ℓ} (G : Group c ℓ) {D : Set} (fl : D → D) (f : D → Group.Carrier G)
         (hf : ∀ d → Group._≈_ G (f (fl d)) (Group._⁻¹ G (f d))) where
  open Group G renaming (Carrier to G₀; _∙_ to _*_; _⁻¹ to inv)
  open import Algebra.Properties.Group G using (⁻¹-anti-homo-∙; ε⁻¹≈ε)
  open import Combinatorics.CappedOrigin using (ev; ev-++)
  open import Relation.Binary.Reasoning.Setoid setoid

  evL : List D → G₀
  evL = ev G fl f hf

  private
    ev-cong : ∀ {l m} → l ≡ m → evL l ≈ evL m
    ev-cong p = reflexive (≡.cong evL p)

  -- ev (reverse (map fl out)) ≈ (ev out)⁻¹
  ev-reverse : ∀ out → evL (reverse (map fl out)) ≈ inv (evL out)
  ev-reverse [] = sym ε⁻¹≈ε
  ev-reverse (d ∷ out) = begin
    evL (reverse (map fl (d ∷ out)))
      ≈⟨ ev-cong (reverse-++ (fl d ∷ []) (map fl out)) ⟩
    evL (reverse (map fl out) ++ reverse (fl d ∷ []))
      ≈⟨ ev-++ G fl f hf (reverse (map fl out)) (reverse (fl d ∷ [])) ⟩
    evL (reverse (map fl out)) * evL (reverse (fl d ∷ []))
      ≈⟨ ∙-cong (ev-reverse out) (trans (identityʳ _) (hf d)) ⟩
    inv (evL out) * inv (f d)
      ≈⟨ sym (⁻¹-anti-homo-∙ (f d) (evL out)) ⟩
    inv (evL (d ∷ out)) ∎

module _ {N : ℕ} (fl : Fin N → Fin N) (fl-inv : ∀ d → fl (fl d) ≡ d)
         (fl-free : ∀ d → fl d ≢ d)
         {c ℓ} (G : Group c ℓ) (f : Fin N → Group.Carrier G)
         (hf : ∀ d → Group._≈_ G (f (fl d)) (Group._⁻¹ G (f d))) where
  open Group G renaming (_⁻¹ to inv)
  open import Combinatorics.CappedOrigin using (ev)
  open import Combinatorics.CappedSystem fl fl-inv fl-free using (cap)

  -- `cap out` is `reverse (map fl out)`
  ev-cap : ∀ out → ev G fl f hf (cap out) ≈ inv (ev G fl f hf out)
  ev-cap out = ev-reverse G fl f hf out
