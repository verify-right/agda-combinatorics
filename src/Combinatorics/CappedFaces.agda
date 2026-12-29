{-# OPTIONS --safe --without-K #-}
-- Contracting a non-loop edge between two words keeps the number of faces.
--
-- Let X = x ∷ A and Y = fl x ∷ B be two words of a valid system X ∷ Y ∷ Rest.  The contracted system is
-- (B ++ A) ∷ Rest.  Its face permutation is the face permutation φ of the original system with x and fl x cut out,
--     φS ((B ++ A) ∷ Rest) = sc (sc φ x) (fl x)                                  (`φ-contract`),
-- by `Combinatorics.DartContraction.FaceContract.main` for the vertex permutation `Combinatorics.CappedContract.σ-merge`
-- and `Combinatorics.WordFaces.alp-del` for the partner map.  Each cut adds a cycle unless the dart is fixed.  The only
-- fixed case is A = B = [], the isolated edge: then φ swaps x and fl x, the first cut adds a cycle, the second
-- changes nothing, and the new word B ++ A is empty and carries one face.  In both cases
--     cycles φ' + empties' = cycles φ + empties + 2,       i.e. V, E decrease by one and F is unchanged.
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)

module Combinatorics.CappedFaces {N : ℕ} (fl : Fin N → Fin N) (fl-inv : ∀ d → fl (fl d) ≡ d)
  (fl-free : ∀ d → fl d ≢ d) where

open import Data.Nat.Base using (suc; _+_)
open import Data.Fin.Properties using (_≟_)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List.Base using (List; []; _∷_; _++_; concat)
open import Data.List.Membership.Propositional using (_∈_; _∉_)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ˡ; ∈-++⁺ʳ)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.List.Relation.Unary.Unique.Propositional using (Unique)
open import Data.Product.Base using (_×_; _,_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.List.Properties using (++-identityʳ)
open import Data.List.Relation.Binary.Permutation.Propositional using (_↭_)
open import Function.Definitions using (Injective)
open import Relation.Binary.PropositionalEquality using (refl; sym; cong; subst) renaming (trans to ≡-trans)
open import Combinatorics.OrbitCount using (module Count)
open Count using (cycles)
open import Combinatorics.Shortcut using (sc; sc-hit; sc-miss; shortcut-inj)
open import Combinatorics.ShortcutCycles using (cycles-cong; cycles-shortcut; cycles-shortcut-fixed)
open import Combinatorics.TranspositionCycles using (tr)
open import Combinatorics.DartDeletion using (cycles-cut2)
open import Combinatorics.DartContraction using (module FaceContract)
open import Combinatorics.WordRotation {Fin N} _≟_ using (nxt; nxt-miss; nxt-split; nxt-∈′; hd; uniq-∉suf)
open import Combinatorics.WordKit {N} using (uniq-↭)
open import Combinatorics.MatchedReduction {Fin N} _≟_ fl fl-inv fl-free using (Closed; module Closed)
open import Combinatorics.WordFaces fl fl-inv fl-free using (alp; alp-in; alp-inv; alp-del; fl-inj)
open import Combinatorics.CappedPerm {N}
open import Combinatorics.CappedContract {N}
open import Combinatorics.CappedSystem fl fl-inv fl-free using (φS; emp)

hd-cases : ∀ (a : Fin N) L → (L ≡ [] × hd a L ≡ a) ⊎ hd a L ∈ L
hd-cases a [] = inj₁ (refl , refl)
hd-cases a (b ∷ L) = inj₂ (here refl)

module Contract {x : Fin N} {A B : List (Fin N)} {Rest : Sys}
  (cl : ∀ {d} → d ∈ (x ∷ A) ++ fl x ∷ B ++ concat Rest → fl d ∈ (x ∷ A) ++ fl x ∷ B ++ concat Rest)
  (u : Unique ((x ∷ A) ++ fl x ∷ B ++ concat Rest)) where

  y : Fin N
  y = fl x

  S : Split x y A B Rest
  S = split x y A B Rest u

  open Merge S
  open Split S

  w w₁ : List (Fin N)
  w = (x ∷ A) ++ y ∷ B ++ concat Rest
  w₁ = (B ++ A) ++ concat Rest

  cw : Closed w
  cw = record { uniq = u ; clos = cl }

  α σ φ : Fin N → Fin N
  α = alp w
  σ = σS (X ∷ Y ∷ Rest)
  φ z = α (σ z)

  αinj : Injective _≡_ _≡_ α
  αinj {a} {b} e = ≡-trans (sym (alp-inv cw a)) (≡-trans (cong α e) (alp-inv cw b))

  σinj : Injective _≡_ _≡_ σ
  σinj = σS-inj (X ∷ Y ∷ Rest) u

  φinj : Injective _≡_ _≡_ φ
  φinj e = σinj (αinj e)

  αx : α x ≡ y
  αx = alp-in (here refl)

  p-front : w ↭ x ∷ fl x ∷ w₁
  p-front = perm-front x A y B (concat Rest)

  uF : Unique (x ∷ fl x ∷ w₁)
  uF = uniq-↭ p-front u

  φ-contract : ∀ z → φS ((B ++ A) ∷ Rest) z ≡ sc (sc φ x) y z
  φ-contract z =
    ≡-trans (cong (alp w₁) (sym (σ-merge z)))
      (≡-trans (sym (alp-del w w₁ x p-front uF (sc (sc (λ v → σ (tr x y v)) x) y z)))
        (FaceContract.main σ α σinj (alp-inv cw) x y x≢y αx z))
