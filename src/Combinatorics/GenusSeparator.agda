{-# OPTIONS --safe --without-K #-}

-- A computed division of a degree-at-most-four dart map. Cluster sizes
-- refer to the original vertices. Ports count unpaired darts and both
-- orientations of every crossing edge.
-- Constructive counterparts of PlaneNet.card_cut_add_two_le,
-- PlaneNet.clusterMass_le and PlaneNet.card_cut_le.
-- https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ForMathlib/Combinatorics/SurfaceMap/Division.lean

open import Data.Nat.Base using (ℕ)
open import Relation.Binary using (DecidableEquality)
module Combinatorics.GenusSeparator (nN : ℕ) {E : Set} (_≟E_ : DecidableEquality E) where

open import Data.Nat.Base using (_+_; _*_; _^_; _≤_; suc)
open import Data.Nat.Properties using (*-comm; *-identityʳ; *-distribˡ-+; +-comm; +-assoc;
  *-monoʳ-≤; +-mono-≤; ≤-refl; ≤-trans; ≤-reflexive; m≤m+n)
open import Data.List.Base using (List; length)
open import Data.List.Relation.Unary.Unique.Propositional using (Unique)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; sym; trans; subst)
open import Combinatorics.ClusterMerge using (module Stage)
open Stage nN using (N; out; cut; pushV; ΣN)
open import Combinatorics.ClusterRun nN using (run; run-rule)
open import Combinatorics.ClusterDecay nN using (Run; module Stages)
open import Combinatorics.ClusterPartition nN using (module Fibres)
open import Combinatorics.ClusterPairs nN using (Σ-const)
open import Combinatorics.FinSum using (Σ-mono)
open import Combinatorics.CardLe nN _≟E_ using (Dart; Genus; ecount)
open import Combinatorics.CardLeSym nN _≟E_ using (ecount-sym)
open import Combinatorics.GenusStage nN _≟E_ using (realise; module Realises; module Iterate)
open import Combinatorics.PortContraction nN _≟E_ using (module Contract)
open import Combinatorics.ClusterPortCount nN _≟E_ using (module Words)
open import Combinatorics.ClusterHistory nN using (module Verify)
open import Combinatorics.ClusterPaths nN using (module Connected)
open import Combinatorics.DartCounts nN _≟E_ using (module Count)

private
  rearrange : ∀ G → 4 + G * 4 ≡ 4 * (G + 1)
  rearrange G = trans (+-comm 4 (G * 4)) (trans (cong (_+ 4) (*-comm G 4))
    (sym (*-distribˡ-+ 4 G 1)))

  port-bound : ∀ G p l c a b → p ≡ l + c → G * c ≤ a + b → G * p ≤ a + G * l + b
  port-bound G p l c a b eq h = ≤-trans (≤-reflexive
    (trans (cong (G *_) eq) (*-distribˡ-+ G l c)))
    (≤-trans (+-mono-≤ ≤-refl h) (≤-reflexive
      (trans (sym (+-assoc (G * l) a b)) (cong (_+ b) (+-comm (G * l) a)))))

module Divide {M : N → List Dart} {boundary γ}
  (u : ∀ n → Unique (M n)) (gen : Genus M boundary γ) (G : ℕ) where

  r : Run
  r = run G (λ _ → 1) (ecount M)

  open Fibres r public using (name; darts; vertices; cut-count)
  open Count gen public using (legs; ports; unpaired; exposed)

  private
    rule = run-rule G (λ _ → 1) (ecount M)
    module I = Iterate r G rule (realise M u gen (λ _ _ → refl))
    module S = Stages r G γ rule (ecount-sym u) I.stages-adm

    vertex-total : Run.V r ≡ nN
    vertex-total = trans (Σ-const nN 1) (*-identityʳ nN)

    module V = Verify r G rule (ecount-sym u)
    module C = Connected r G rule (ecount-sym u)

  open V public using (Cover; Pass; Closed; sound; complete; patch-fibre)
  open C public using (path; through)
  open I public using (stage; stages-adm; splice)
  open S public using (cutS; massS)

  module Patches (s : ℕ) where
    private
      open Realises (stage s) using (unique; genus)
      module P = Contract (splice s) unique genus
      module W = Words (splice s) unique gen genus
    open P public using (ordered; distinct; contracted; module Lift)

    total : ΣN (λ k → length (ordered k)) ≡ ports (name s)
    total = W.total

    lengths : (∀ i → length (M i) ≤ 4) → ∀ k →
      length (ordered k) ≤ 4 * pushV (name s) (λ _ → 1) k
    lengths = W.local-le 4

  card-cut-add-two : ∀ s B → (∀ n → massS s n ≤ B) → (∀ n → massS (suc s) n ≤ B) →
    96 * (G * cutS (suc (suc s))) ≤ 95 * (G * cutS s) + (4 * nN + γ * B)
  card-cut-add-two s B h k = subst
    (λ v → 96 * (G * cutS (suc (suc s))) ≤ 95 * (G * cutS s) + (4 * v + γ * B))
    vertex-total (S.card-cut-add-two s B h k)

  module Small (deg : ∀ n → length (M n) ≤ 4) where
    private
      degree : ∀ n → out (ecount M) n ≤ 4
      degree n = ≤-trans (Count.out-le gen n) (deg n)

      start : ∀ n → massS 0 n ≤ 4 * (G + 1)
      start n = ≤-trans (+-mono-≤ ≤-refl (*-monoʳ-≤ G (degree n))) (≤-reflexive (rearrange G))

      cut0 : cutS 0 ≤ 4 * Run.V r
      cut0 = ≤-trans (Σ-mono degree) (≤-reflexive
        (trans (Σ-const nN 4) (trans (*-comm nN 4) (cong (4 *_) (sym vertex-total)))))

    clusterMass-le : ∀ s n → massS s n ≤ 4 * (G + 1) * 49 ^ s
    clusterMass-le = S.clusterMass-le start

    size-le : ∀ s n → 4 * pushV (name s) (λ _ → 1) n ≤ 4 * (G + 1) * 49 ^ s
    size-le s n = subst (λ v → 4 * v ≤ 4 * (G + 1) * 49 ^ s) (vertices s n)
      (≤-trans (m≤m+n _ (G * out (Run.e r s) n)) (clusterMass-le s n))

    ordered-le : ∀ s k → length (Patches.ordered s k) ≤ 4 * (G + 1) * 49 ^ s
    ordered-le s k = ≤-trans (Patches.lengths s deg k) (size-le s k)

    card-cut-le : ∀ g → G ≡ 2 ^ g →
      G * cutS (192 * g) ≤ 8 * nN + γ * (4 * (G + 1) * 49 ^ (192 * g))
    card-cut-le g eq = subst (λ v → G * cutS (192 * g) ≤ 8 * v + γ * (4 * (G + 1) * 49 ^ (192 * g)))
      vertex-total (S.card-cut-le start cut0 g eq)

    ports-le : ∀ g → G ≡ 2 ^ g →
      G * ports (name (192 * g)) ≤ 8 * nN + G * legs + γ * (4 * (G + 1) * 49 ^ (192 * g))
    ports-le g eq = port-bound G _ legs (cutS (192 * g)) (8 * nN) (γ * (4 * (G + 1) * 49 ^ (192 * g)))
      (trans (Count.ports-count gen (name (192 * g))) (cong (legs +_) (sym (cut-count (192 * g)))))
      (card-cut-le g eq)
