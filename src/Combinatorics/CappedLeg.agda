{-# OPTIONS --safe --without-K #-}

-- The boundary leg, transported along `toDart`.
--
-- `Ordinary.leg-out` says the partner of a leg lies in no ordinary word.
-- `toDart (fl d)` is `(rep d , not (side d))` (`toDart-fl`).  On an image
-- dart `(e , b)` that pair is `(e , not b)`, the clause of `CardLe.fl`.
-- `CardLe` is not opened: applying it at this `E` copies the genus
-- development, and the clause is already the definition of `partner`.
-- The same image is the same dart (`toDart-inj`).  A dart of one word
-- is a dart of `darts` (`∈-lookup`, `∈-concat⁺′`).  Not `CardLe.Genus`.

open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)

module Combinatorics.CappedLeg {N : ℕ} (fl : Fin N → Fin N) (fl-inv : ∀ d → fl (fl d) ≡ d)
  (fl-free : ∀ d → fl d ≢ d) where

open import Data.Bool.Base using (Bool; not)
open import Data.Empty using (⊥)
open import Data.List.Base using (lookup)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-map⁻; ∈-concat⁺′; ∈-lookup)
open import Data.Product.Base using (_×_; _,_)
open import Relation.Binary.PropositionalEquality using (sym; trans; subst)
open import Combinatorics.CappedDart fl fl-inv fl-free using (E; toDart; toDart-fl; toOut; toM)
open import Combinatorics.CappedImage fl fl-inv fl-free using (toDart-inj)
open import Combinatorics.CappedSystem fl fl-inv fl-free using (darts; Ordinary; module Ordinary)

-- same edge, boolean flipped: `(e , b) ↦ (e , not b)`
partner : E × Bool → E × Bool
partner (e , b) = e , not b

-- `toDart-fl` is that clause on the image
toDart-partner : ∀ d → toDart (fl d) ≡ partner (toDart d)
toDart-partner d = toDart-fl d

-- image of `Ordinary.leg-out`: a leg's image partner lies on no ordinary word
leg : ∀ {Ls out d v} → Ordinary Ls out →
      toDart d ∈ toOut out → partner (toDart d) ∈ toM Ls v → ⊥
leg {Ls} {out} {d} {v} o im bd = leg-out (in-out im) (in-darts bd)
  where
  open Ordinary o

  in-out : toDart d ∈ toOut out → d ∈ out
  in-out h =
    let e , eo , eq = ∈-map⁻ toDart h
    in subst (_∈ out) (sym (toDart-inj eq)) eo

  in-darts : partner (toDart d) ∈ toM Ls v → fl d ∈ darts Ls
  in-darts h =
    let x , xv , eq = ∈-map⁻ toDart h
    in ∈-concat⁺′
         (subst (_∈ lookup Ls v) (sym (toDart-inj (trans (toDart-partner d) eq))) xv)
         (∈-lookup {xs = Ls} v)
