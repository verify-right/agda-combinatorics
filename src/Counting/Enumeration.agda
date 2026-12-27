{-# OPTIONS --safe --without-K #-}
-- A list that contains every element with property P exactly once numbers these elements.
--
-- `enumerated`: if xs has no duplicates and x ∈ xs holds exactly when P x holds, then Σ A P ↔ Fin (length xs).
-- An element goes to its position in xs, and a position to the element found there.
-- P must be proof-irrelevant; otherwise Σ A P could have more elements than xs.
module Counting.Enumeration where

open import Data.Empty using (⊥-elim)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.List.Base using (List; _∷_; length; lookup)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-lookup)
open import Data.List.Relation.Unary.All using (All)
import Data.List.Relation.Unary.All as All
open import Data.List.Relation.Unary.Any using (here; there; index)
open import Data.List.Relation.Unary.Any.Properties using (lookup-index)
open import Data.List.Relation.Unary.AllPairs using (_∷_)
open import Data.List.Relation.Unary.Unique.Propositional using (Unique)
open import Data.Product.Base using (Σ; _,_; proj₁)
open import Function.Bundles using (_↔_; mk↔ₛ′)
open import Level using (Level)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong)
open import Relation.Unary using (Pred; Irrelevant)

private variable
  a p : Level
  A : Set a

-- In a list without duplicates, equal elements have equal positions.
lookup-injective : {xs : List A} → Unique xs → ∀ i j → lookup xs i ≡ lookup xs j → i ≡ j
lookup-injective (_ ∷ _) zero zero _ = refl
lookup-injective (x∉ ∷ _) zero (suc j) e = ⊥-elim (All.lookup x∉ (∈-lookup j) e)
lookup-injective (x∉ ∷ _) (suc i) zero e = ⊥-elim (All.lookup x∉ (∈-lookup i) (sym e))
lookup-injective (_ ∷ u) (suc i) (suc j) e = cong suc (lookup-injective u i j e)

enumerated : {P : Pred A p} (xs : List A) → Irrelevant P → Unique xs → All P xs → (∀ {x} → P x → x ∈ xs) →
             Σ A P ↔ Fin (length xs)
enumerated {A = A} {P = P} xs irr unique sound complete = mk↔ₛ′ to from to∘from from∘to
  where
  to : Σ A P → Fin (length xs)
  to (_ , px) = index (complete px)

  from : Fin (length xs) → Σ A P
  from i = lookup xs i , All.lookup sound (∈-lookup i)

  to∘from : ∀ i → to (from i) ≡ i
  to∘from i = lookup-injective unique _ i (sym (lookup-index (complete (All.lookup sound (∈-lookup i)))))

  same : ∀ {x y} (px : P x) (py : P y) → x ≡ y → (x , px) ≡ (y , py)
  same px py refl = cong (_ ,_) (irr px py)

  from∘to : ∀ x → from (to x) ≡ x
  from∘to (_ , px) = same _ px (sym (lookup-index (complete px)))
