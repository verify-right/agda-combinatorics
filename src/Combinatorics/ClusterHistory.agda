{-# OPTIONS --safe --without-K #-}

-- Soundness and completeness of local cluster histories. At each
-- stage the covering sets can overlap. They need only be closed on
-- internal neighbours and pass the next-name test within that stage.
-- Constructive version of PlaneNet.eq_clusterLabel and
-- PlaneNet.obeysClusterRules_clusterLabel, with original vertices
-- identified by their initial names and neighbour labels read on edges.
-- https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ForMathlib/Combinatorics/SurfaceMap/Division.lean

open import Data.Nat.Base using (ℕ)
module Combinatorics.ClusterHistory (nN : ℕ) where

open import Data.Nat.Base using (zero; suc; _<_; _≤_; _≤′_; ≤′-refl; ≤′-step)
open import Data.Nat.Properties using (≤-pred; ≤-refl; ≤⇒≤′; <-≤-trans; <⇒≤)
open import Data.Bool.Base using (Bool; true)
open import Data.Product.Base using (_×_; _,_; ∃-syntax)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; sym; trans; subst)
open import Combinatorics.ClusterMerge using (module Stage)
open Stage nN using (N; Rule; Prec; eqb; eqb-true; eqb-≡; eqb-refl)
open import Combinatorics.ClusterDecay nN using (Run)
open import Combinatorics.ClusterNext nN using (module Order)
open import Combinatorics.ClusterPartition nN using (module Fibres)
open import Combinatorics.ClusterPaths nN using (module Connected)
open import Combinatorics.ClusterLocal nN using (module Local; module Choice; module Compare)

module Verify (r : Run) (G : ℕ)
  (rule : ∀ s → Rule G (Run.vc r s) (Run.e r s) s (Run.nxt r s))
  (esym : ∀ i j → Run.e0 r i j ≡ Run.e0 r j i) where

  open Run r
  open Fibres r using (name)
  open Connected r G rule esym using (through)

  Mask = N → Bool
  Labels = ℕ → N → N

  Closed : Mask → (N → N) → Set
  Closed S a = ∀ i j → 0 < e0 i j → a i ≡ a j → S i ≡ true → S j ≡ true

  Pass : Mask → Labels → ℕ → N → Set
  Pass S lab s v = Choice.Last s (lab s v)
    (Local.candidate G vc0 e0 S (lab s) (lab (suc s)) (lab s v)) (lab (suc s) v)

  Cover : Labels → ℕ → Set
  Cover lab s = ∀ v → ∃[ S ] (S v ≡ true) × Closed S (lab s) × Pass S lab s v

  -- A closed set containing a vertex contains its entire current
  -- fibre as soon as the current labels have been verified.
  whole : ∀ s a S → (∀ i → a i ≡ name s i) → Closed S a →
          ∀ v → S v ≡ true → ∀ i → a i ≡ a v → S i ≡ true
  whole s a S labels cl v hv i eq = through s (λ j → S j ≡ true)
    (λ j k pos same → cl j k pos (trans (labels j) (trans same (sym (labels k)))))
    v i (trans (sym (labels v)) (trans (sym eq) (labels i))) hv

  module Step (lab : Labels) (s : ℕ) (labels : ∀ i → lab s i ≡ name s i)
    (cover : Cover lab s) where
    open Order s using (rank; rank-lt; rank-prec)
    private
      a = lab s
      b = lab (suc s)

      checked : ∀ v S → S v ≡ true → Closed S a → Pass S lab s v →
        (∀ y → Prec s (a v) y → ∀ j → a j ≡ y → b j ≡ nxt s y) →
        b v ≡ nxt s (a v)
      checked v S hv cl pass later = unique
        (transfer (λ y p → forward y (later y p)) (λ y p → backward y (later y p)) pass)
        (canonical (rule s))
        where
        open Choice s (a v)
        open Compare r G s S a b labels (a v) (whole s a S labels cl v hv)

      verify : ∀ k v → rank (a v) < k → b v ≡ nxt s (a v)
      verify (suc k) v lt with cover v
      ... | S , hv , cl , ok = checked v S hv cl ok later
        where
        later : ∀ y → Prec s (a v) y → ∀ j → a j ≡ y → b j ≡ nxt s y
        later y prec j refl = verify k j (<-≤-trans (rank-prec prec) (≤-pred lt))

    next : ∀ v → lab (suc s) v ≡ name (suc s) v
    next v = trans (verify nN v (rank-lt (a v))) (cong (nxt s) (labels v))

  sound : ∀ lab k → (∀ i → lab 0 i ≡ i) → (∀ s → s < k → Cover lab s) →
          ∀ s → s ≤ k → ∀ i → lab s i ≡ name s i
  sound lab k first cover zero _ = first
  sound lab k first cover (suc s) h = Step.next lab s
    (sound lab k first cover s (<⇒≤ h)) (cover s h)

  private
    persists : ∀ {s k i j} → s ≤′ k → name s i ≡ name s j → name k i ≡ name k j
    persists ≤′-refl eq = eq
    persists (≤′-step {m} h) eq = cong (nxt m) (persists h eq)

  fibre : ℕ → N → Mask
  fibre k v i = eqb (name k i) (name k v)

  closed-fibre : ∀ k v s → s ≤ k → Closed (fibre k v) (name s)
  closed-fibre k v s le i j _ same h = eqb-≡
    (trans (sym (persists {i = i} {j = j} (≤⇒≤′ le) same)) (eqb-true h))

  pass-fibre : ∀ k v s → s < k → ∀ i → fibre k v i ≡ true → Pass (fibre k v) name s i
  pass-fibre k v s lt i hi =
    transfer (λ y _ → backward y (λ j eq → cong (nxt s) eq))
      (λ y _ → forward y (λ j eq → cong (nxt s) eq)) (canonical (rule s))
    where
    S = fibre k v
    open Choice s (name s i)
    open Compare r G s S (name s) (name (suc s)) (λ _ → refl) (name s i)
      (whole s (name s) S (λ _ → refl) (closed-fibre k v s (<⇒≤ lt)) i hi)

  complete : ∀ k s → s < k → Cover name s
  complete k s lt v = fibre k v , eqb-refl (name k v) , closed-fibre k v s (<⇒≤ lt) ,
                       pass-fibre k v s lt v (eqb-refl (name k v))

  -- A nonempty closed set of one final name must be the entire fibre.
  -- This also rules out duplicate patch choices for a fixed vertex.
  patch-fibre : ∀ lab k → (∀ i → lab 0 i ≡ i) → (∀ s → s < k → Cover lab s) →
    ∀ S v → S v ≡ true → Closed S (lab k) → (∀ i → S i ≡ true → lab k i ≡ lab k v) →
    ∀ i → (S i ≡ true → fibre k v i ≡ true) × (fibre k v i ≡ true → S i ≡ true)
  patch-fibre lab k first cover S v hv cl last i = forward , backward
    where
    final = sound lab k first cover k ≤-refl
    forward : S i ≡ true → fibre k v i ≡ true
    forward h = eqb-≡ (trans (sym (final i)) (trans (last i h) (final v)))
    backward : fibre k v i ≡ true → S i ≡ true
    backward h = whole k (lab k) S final cl v hv i
      (trans (final i) (trans (eqb-true h) (sym (final v))))
