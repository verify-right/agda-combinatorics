{-# OPTIONS --safe --without-K #-}

-- Each row of the staged count matrix refers to an actual fibre of
-- the cumulative name map. No choice of representatives is required.
open import Data.Nat.Base using (ℕ)
module Combinatorics.ClusterPartition (nN : ℕ) where

open import Data.Nat.Base using (zero; suc; _*_)
open import Data.Nat.Properties using (*-assoc; *-comm)
open import Function.Base using (id; _∘_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; sym; trans)
open import Combinatorics.ClusterMerge using (module Stage)
open Stage nN
open import Combinatorics.ClusterPush nN
open import Combinatorics.ClusterDecay nN using (Run)
open import Combinatorics.FinSum using (Σ-cong; Σ-δ; Σ-fiber; δ)

pushV-comp : ∀ f g v n → pushV f (pushV g v) n ≡ pushV (f ∘ g) v n
pushV-comp f g v n = trans (Σ-cong λ m → trans
  (sym (Σ-*ᴺ (δ (f m) n) (λ i → δ (g i) m * v i)))
  (Σ-cong λ i → swap (δ (f m) n) (δ (g i) m) (v i)))
  (Σ-fiber g (λ m i → δ (f m) n * v i))
  where
  swap : ∀ a b c → a * (b * c) ≡ b * (a * c)
  swap a b c = trans (sym (*-assoc a b c)) (trans (cong (_* c) (*-comm a b)) (*-assoc b a c))

module Fibres (r : Run) where
  open Run r

  name : ℕ → N → N
  name zero = id
  name (suc s) = nxt s ∘ name s

  vertices : ∀ s n → vc s n ≡ pushV (name s) vc0 n
  vertices zero n = sym (Σ-δ vc0 n)
  vertices (suc s) n = trans (Σ-cong λ i → cong (δ (nxt s i) n *_) (vertices s i))
    (pushV-comp (nxt s) (name s) vc0 n)

  darts : ∀ s m n → e s m n ≡ push (name s) e0 m n
  darts zero m n = sym (push-id e0 m n)
  darts (suc s) m n = trans
    (push-cong {f = nxt s} {g = nxt s} (λ _ → refl) (darts s) m n)
    (push-comp (nxt s) (name s) e0 m n)

  cut-count : ∀ s → cut (e s) ≡ cnt e0 (λ i j → neb (name s i) (name s j))
  cut-count s = trans (Σ-cong λ i → Σ-cong λ j → cong (b2n (neb i j) *_) (darts s i j))
    (push-cnt (name s) e0 neb)
