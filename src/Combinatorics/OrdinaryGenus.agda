{-# OPTIONS --safe --without-K #-}
-- From the ordinary dart words and the cyclic boundary order compute
-- a genus, an Euler certificate, and the weighted pair inequality.
-- The contraction and all loop traces are generated internally.
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin; zero; suc)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; _≢_)

module Combinatorics.OrdinaryGenus {N : ℕ} (fl : Fin N → Fin N)
  (inv : ∀ i → fl (fl i) ≡ i) (free : ∀ i → fl i ≢ i) where

open import Data.List.Base using (List; []; _∷_; _++_; concat; length; lookup)
open import Data.List.Relation.Unary.Unique.Propositional using (Unique; []; _∷_)
open import Data.List.Relation.Unary.Unique.Propositional.Properties using (map⁺)
open import Data.List.Relation.Unary.All.Properties using (++⁻ˡ)
open import Combinatorics.CappedSystem fl inv free using (Ordinary; capped; valid-capped; Euler)
open import Combinatorics.CappedDart fl inv free using (toM; toOut; E; ≟E)
open import Combinatorics.CappedImage fl inv free using (toDart-inj)
open import Combinatorics.CappedGenus fl inv free using (euler-loops)
open import Combinatorics.ContractGen fl inv free using (Generated; generated)
open import Combinatorics.GenusAssemble fl inv free using (assemble)
import Combinatorics.CardLe as Card
import Combinatorics.CardLeSym as Sym
import Combinatorics.ClusterDecay as Decay

private
  left : ∀ {A : Set} (xs ys : List A) → Unique (xs ++ ys) → Unique xs
  left [] ys u = []
  left (x ∷ xs) ys (h ∷ u) = ++⁻ˡ xs h ∷ left xs ys u

  right : ∀ {A : Set} (xs ys : List A) → Unique (xs ++ ys) → Unique ys
  right [] ys u = u
  right (_ ∷ xs) ys (_ ∷ u) = right xs ys u

  block : ∀ {A : Set} (ls : List (List A)) → Unique (concat ls) →
          ∀ i → Unique (lookup ls i)
  block (xs ∷ ls) u zero = left xs (concat ls) u
  block (xs ∷ ls) u (suc i) = block ls (right xs (concat ls) u) i

module Compute {Ls out} (o : Ordinary Ls out) where
  private
    valid = valid-capped o
    open Generated (generated valid)
    module C = Card (length Ls) {E} ≟E

  genus components : ℕ
  genus = n
  components = length Ms

  euler : Euler (capped Ls out) genus components
  euler = euler-loops steps valid traced

  decomposition : C.Genus (toM Ls) (toOut out) genus
  decomposition = assemble o steps traced euler

  distinct : ∀ i → Unique (toM Ls i)
  distinct i = map⁺ toDart-inj (block Ls (Ordinary.uniq o) i)

  admissible : Decay.Adm (length Ls) genus (C.ecount (toM Ls))
  admissible = Sym.adm-of-genus (length Ls) ≟E distinct decomposition
