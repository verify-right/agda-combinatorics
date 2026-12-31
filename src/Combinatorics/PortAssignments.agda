{-# OPTIONS --safe --without-K #-}

-- Ordered ports are independent label slots. Projecting an edge
-- assignment to the slots is surjective, with an explicit section
-- that keeps a supplied default assignment outside the port list.
-- A list containing both orientations of one edge would not have
-- this property for a label type with two distinct elements.

open import Relation.Binary using (DecidableEquality)
module Combinatorics.PortAssignments {E : Set} (_≟E_ : DecidableEquality E) (D : Set) where

open import Data.Bool.Base using (Bool; true; false; not)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List.Base using (List; []; _∷_; length)
open import Data.List.Membership.Propositional using (_∈_; _∉_)
open import Data.List.Relation.Unary.All using (lookup)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.List.Relation.Unary.Unique.Propositional using (Unique; []; _∷_)
open import Data.Product.Base using (_×_; _,_; proj₁)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Vec.Base as V using (Vec)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; subst)
open import Relation.Nullary using (yes; no)

Slot = E × Bool
Assignment = E → D

Labels : List Slot → Set
Labels l = Vec D (length l)

project : ∀ l → Assignment → Labels l
project [] a = V.[]
project (d ∷ l) a = a (proj₁ d) V.∷ project l a

extend : ∀ l → Labels l → Assignment → Assignment
extend [] V.[] a = a
extend ((e , _) ∷ l) (d V.∷ ds) a x with x ≟E e
... | yes _ = d
... | no _ = extend l ds a x

reads : ∀ l a b {d} → d ∈ l → extend l (project l a) b (proj₁ d) ≡ a (proj₁ d)
reads ((e , t) ∷ l) a b {x , u} m with x ≟E e
... | yes refl = refl
... | no ne with m
...   | here refl = ⊥-elim (ne refl)
...   | there h = reads l a b h

agree : ∀ l a b → (∀ d → d ∈ l → a (proj₁ d) ≡ b (proj₁ d)) → project l a ≡ project l b
agree [] a b eq = refl
agree (d ∷ l) a b eq rewrite eq d (here refl) = cong (b (proj₁ d) V.∷_) (agree l a b (λ x m → eq x (there m)))

Separated : List Slot → Set
Separated l = ∀ {x b} → (x , b) ∈ l → (x , not b) ∉ l

private
  cases : ∀ {b d : Bool} → d ≡ b ⊎ d ≡ not b
  cases {true} {true} = inj₁ refl
  cases {false} {false} = inj₁ refl
  cases {false} {true} = inj₂ refl
  cases {true} {false} = inj₂ refl

section : ∀ l → Unique l → Separated l → ∀ v b → project l (extend l v b) ≡ v
section [] [] sep V.[] b = refl
section ((e , t) ∷ l) (h ∷ u) sep (d V.∷ ds) b =
  trans (cong (V._∷ project l full) head)
    (cong (d V.∷_) (trans (agree l full rest same) (section l u tail ds b)))
  where
  full = extend ((e , t) ∷ l) (d V.∷ ds) b
  rest = extend l ds b
  head : full e ≡ d
  head with e ≟E e
  ... | yes _ = refl
  ... | no ne = ⊥-elim (ne refl)
  tail : Separated l
  tail a c = sep (there a) (there c)
  same : ∀ x → x ∈ l → full (proj₁ x) ≡ rest (proj₁ x)
  same (x , s) m with x ≟E e
  ... | no _ = refl
  ... | yes refl with cases {t} {s}
  ...   | inj₁ refl = ⊥-elim (lookup h m refl)
  ...   | inj₂ refl = ⊥-elim (sep (here refl) (there m))
