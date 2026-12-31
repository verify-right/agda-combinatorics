{-# OPTIONS --safe --without-K #-}

-- From ordinary dart words and a degree bound, compute both the Euler
-- genus and a partition with bounded size, cut and exposed port count.
-- No list of mergers or genus witnesses for intermediate stages is input.

open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; _≢_)
module Combinatorics.OrdinarySeparator {N : ℕ} (fl : Fin N → Fin N)
  (inv : ∀ i → fl (fl i) ≡ i) (free : ∀ i → fl i ≢ i) where

open import Data.List.Base using (length; lookup)
open import Data.List.Properties using (length-map)
open import Data.Nat.Base using (_+_; _*_; _^_; _≤_)
open import Data.Nat.Properties using (≤-trans; ≤-reflexive)
open import Relation.Binary.PropositionalEquality using (subst; sym)
open import Combinatorics.FinSum using (Σ)
open import Combinatorics.CappedSystem fl inv free using (Ordinary)
open import Combinatorics.CappedDart fl inv free using (toDart; toM; ≟E)
open import Combinatorics.OrdinaryGenus fl inv free using (module Compute)
open import Combinatorics.OrdinaryLegs fl inv free using (module Boundary)
import Combinatorics.GenusSeparator

module Divide {Ls out} (o : Ordinary Ls out) (deg : ∀ i → length (lookup Ls i) ≤ 4) (G : ℕ) where
  open Compute o public using (genus; components; euler)
  private
    module S = Combinatorics.GenusSeparator (length Ls) ≟E
    module D = S.Divide (Compute.distinct o) (Compute.decomposition o) G

    degree : ∀ i → length (toM Ls i) ≤ 4
    degree i = ≤-trans (≤-reflexive (length-map toDart (lookup Ls i))) (deg i)

    module B = D.Small degree

  open D public using (r; name; cutS; massS; ports; stage; stages-adm; card-cut-add-two; cut-count;
    splice; module Patches; path; through; Cover; Pass; Closed; sound; complete; patch-fibre)
  open B public using (clusterMass-le; size-le; ordered-le; card-cut-le)

  ports-le : ∀ g → G ≡ 2 ^ g → G * ports (name (192 * g)) ≤
    8 * length Ls + G * length out + genus * (4 * (G + 1) * 49 ^ (192 * g))
  ports-le g eq = subst (λ l → G * ports (name (192 * g)) ≤
    8 * length Ls + G * l + genus * (4 * (G + 1) * 49 ^ (192 * g)))
    (Boundary.legs-count o (Compute.decomposition o)) (B.ports-le g eq)

  ordered-total-le : ∀ g → G ≡ 2 ^ g →
    G * Σ (length Ls) (λ k → length (Patches.ordered (192 * g) k)) ≤
    8 * length Ls + G * length out + genus * (4 * (G + 1) * 49 ^ (192 * g))
  ordered-total-le g eq = subst (λ p → G * p ≤
    8 * length Ls + G * length out + genus * (4 * (G + 1) * 49 ^ (192 * g)))
    (sym (Patches.total (192 * g))) (ports-le g eq)
