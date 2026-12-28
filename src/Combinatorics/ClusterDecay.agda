{-# OPTIONS --safe --without-K #-}
-- Two merging stages shrink the cut: 96·G·cut(s+2) ≤ 95·G·cut(s) + 4V + γB.
--
-- Source: Czygrinow–Hańćkowiak–Wawrzyniak, Fast distributed approximations in planar graphs (2008), as told in
-- Chang, Efficient distributed decomposition and routing algorithms in minor-free networks (2023), Lemma 4.2;
-- the Lean counterparts are `PlaneNet.card_cut_add_two_le`, `clusterMass_le`, `card_cut_le`
-- (abc-lean, SurfaceMap/Division.lean).
--
-- The geometry enters through one interface, `Adm`: the weighted pair bound `mul_dartCount_le`. A run is a
-- sequence of stages on an initial cluster matrix, each stage obeying the joining rule of `ClusterMerge`.
open import Data.Nat.Base using (ℕ)

module Combinatorics.ClusterDecay (nN : ℕ) where

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _≤_; _<_; z≤n; s≤s)
open import Data.Nat.Properties as ℕP using (*-monoʳ-≤; *-monoˡ-≤; +-mono-≤; ≤-refl; ≤-trans; m≤m+n; m≤n+m)
open import Data.Nat.Solver using (module +-*-Solver)
open import Data.Bool.Base using (Bool; true; false; _∧_; _∨_; not)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; cong₂; sym; trans; subst)
open import Combinatorics.FinSum
open import Combinatorics.ClusterMerge using (module Stage)
open Stage nN
open +-*-Solver
open ℕP.≤-Reasoning

-- The weighted pair bound for a cluster matrix of genus at most γ: if r times the number of edges between two
-- different clusters with the property P is at most the weight of the first, then r times the number of darts
-- between such clusters is at most 12 (Σ w + γ B). (Lean `IsMapOfGenus.mul_dartCount_le`.)
record Adm (γ : ℕ) (e : Mat) : Set where
  field
    mul-le : ∀ (P : N → Bool) (w : N → ℕ) (B r : ℕ) → (∀ n → w n ≤ B) →
             (∀ m n → (m ≡ n → ⊥) → P m ≡ true → P n ≡ true → r * e m n ≤ w m) →
             r * cnt e (λ m n → neb m n ∧ P m ∧ P n) ≤ 12 * (ΣN w + γ * B)

-- The pushforward of a symmetric matrix is symmetric.
module PushSym (f : N → N) (e : Mat) (esym : ∀ m n → e m n ≡ e n m) where
  Dbl : N → N → ℕ
  Dbl m' n' = ΣN λ m → ΣN λ n → δ (f m) m' * (δ (f n) n' * e m n)

  push-Dbl : ∀ m' n' → push f e m' n' ≡ Dbl m' n'
  push-Dbl m' n' = Σ-cong λ m → sym (Σ-*ᴺ (δ (f m) m') (λ n → δ (f n) n' * e m n))

  swap3 : ∀ a b c → a * (b * c) ≡ b * (a * c)
  swap3 = solve 3 (λ a b c → a :* (b :* c) := b :* (a :* c)) refl

  Dbl-sym : ∀ m' n' → Dbl m' n' ≡ Dbl n' m'
  Dbl-sym m' n' = trans (Σ-swap (λ m n → δ (f m) m' * (δ (f n) n' * e m n)))
    (Σ-cong λ n → Σ-cong λ m → trans (swap3 (δ (f m) m') (δ (f n) n') (e m n)) (cong (δ (f n) n' *_) (cong (δ (f m) m' *_) (esym m n))))

  push-sym : ∀ m n → push f e m n ≡ push f e n m
  push-sym m n = trans (push-Dbl m n) (trans (Dbl-sym m n) (sym (push-Dbl n m)))

open PushSym using (push-sym)

-- A run: an initial state and the joining map of every stage; the state after s stages is derived.
record Run : Set where
  field
    vc0 : N → ℕ
    e0  : Mat
    nxt : ℕ → N → N

  vc : ℕ → N → ℕ
  vc zero = vc0
  vc (suc s) = pushV (nxt s) (vc s)

  e : ℕ → Mat
  e zero = e0
  e (suc s) = push (nxt s) (e s)

  V : ℕ
  V = ΣN vc0

  vc-total : ∀ s → ΣN (vc s) ≡ V
  vc-total zero = refl
  vc-total (suc s) = trans (pushV-total (nxt s) (vc s)) (vc-total s)

∧-split : ∀ {a b : Bool} → a ∧ b ≡ true → a ≡ true × b ≡ true
∧-split {true} {true} h = refl , refl

∧-join : ∀ {a b : Bool} → a ≡ true → b ≡ true → a ∧ b ≡ true
∧-join refl refl = refl

-- The total mass of the clusters is 4 V + G cut.
total-mass : (G : ℕ) (vc : N → ℕ) (e : Mat) → ΣN (mass G vc e) ≡ 4 * ΣN vc + G * cut e
total-mass G vc e = trans (Σ-+ (λ m → 4 * vc m) (λ m → G * out e m))
  (cong₂ _+_ (Σ-*ᴺ 4 vc) (Σ-*ᴺ G (out e)))

-- The pushforward does not lose darts between clusters that stay.
push-≥ : (f : N → N) (e : Mat) {m n : N} → f m ≡ m → f n ≡ n → e m n ≤ push f e m n
push-≥ f e {m} {n} fm fn = begin
  e m n                      ≡⟨ sym (ℕP.*-identityˡ _) ⟩
  1 * e m n                  ≡⟨ cong (_* e m n) (sym (δ-≡ fn)) ⟩
  δ (f n) n * e m n          ≤⟨ Σ-≥ (λ n' → δ (f n') n * e m n') n ⟩
  S                          ≡⟨ sym (ℕP.*-identityˡ _) ⟩
  1 * S                      ≡⟨ cong (_* S) (sym (δ-≡ fm)) ⟩
  δ (f m) m * S              ≤⟨ Σ-≥ (λ m' → δ (f m') m * ΣN λ n' → δ (f n') n * e m' n') m ⟩
  push f e m n               ∎
  where S = ΣN λ n' → δ (f n') n * e m n'
