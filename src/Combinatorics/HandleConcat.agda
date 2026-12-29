{-# OPTIONS --safe --without-K #-}

-- A finite list of handle words multiplies to one handle word.
-- `foldr _*_ ε` puts the first word on the left, the product returned
-- by `handles-++`. `Handles.nil` carries the group identity ε, and both
-- folds of [] are that identity, so the empty list needs no group law.

module Combinatorics.HandleConcat where

open import Algebra using (Group)
open import Data.List.Base using (List; []; _∷_; foldr; map)
open import Data.Nat.Base using (ℕ; _+_)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Level using (_⊔_)
open import Combinatorics.Quasimorphism using (Handles; module Handles)
open import Combinatorics.HandleAppend using (handles-++)

module _ {c ℓ} (G : Group c ℓ) where
  open Group G renaming (_∙_ to _*_)

  -- A handle word of some length: the length, the carrier and the word.
  Entry : Set (c ⊔ ℓ)
  Entry = Σ ℕ (λ n → Σ Carrier (λ g → Handles G n g))

  handles-concat :
    (xs : List Entry) →
    Σ Carrier (λ p →
      p ≈ foldr _*_ ε (map (λ e → proj₁ (proj₂ e)) xs)
      × Handles G (foldr _+_ 0 (map (λ e → proj₁ e) xs)) p)
  handles-concat [] = ε , refl , Handles.nil
  handles-concat ((n , g , h) ∷ xs) with handles-concat xs
  ... | k , k≈ , hk with handles-++ G {n = n} {g = g} h hk
  ... | p , p≈ , hp =
    p , trans p≈ (∙-cong {x = g} {y = g} {u = k} (refl {x = g}) k≈) , hp
