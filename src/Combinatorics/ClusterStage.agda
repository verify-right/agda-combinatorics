{-# OPTIONS --safe --without-K #-}
-- Clusters of a map as a multigraph on names, and the pushforward under a merging of names.
--
-- A state is a symmetric matrix `e` of edge counts between clusters (the diagonal counts darts inside a
-- cluster) and a vertex count `vc` per cluster. A stage replaces each name n by `f n`; the pushforward
-- adds the entries of the merged names. Everything below is arithmetic in ℕ over `Fin nN`.
open import Data.Nat.Base using (ℕ)

module Combinatorics.ClusterStage (nN : ℕ) where

open import Data.Nat.Base using (zero; suc; _+_; _*_; _≤_)
open import Data.Nat.Properties as ℕP using (*-comm; *-assoc; *-distribˡ-+; *-zeroʳ; +-mono-≤; *-monoʳ-≤; *-monoˡ-≤)
open import Data.Fin.Base using (Fin)
open import Data.Bool.Base using (Bool; true; false; _∧_; not)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; cong₂; sym; trans)
open import Function.Base using (_∘_)
open import Combinatorics.FinSum

N : Set
N = Fin nN

Mat : Set
Mat = N → N → ℕ

Rel : Set
Rel = N → N → Bool

b2n : Bool → ℕ
b2n true = 1
b2n false = 0

ΣN : (N → ℕ) → ℕ
ΣN = Σ nN

Σ-*ᴺ : (c : ℕ) (f : N → ℕ) → ΣN (λ i → c * f i) ≡ c * ΣN f
Σ-*ᴺ = Σ-* {nN}

-- Number of darts between clusters related by R.
cnt : Mat → Rel → ℕ
cnt e R = ΣN λ m → ΣN λ n → b2n (R m n) * e m n

-- Pushforward of a state along f : N → N.
push : (N → N) → Mat → Mat
push f e m' n' = ΣN λ m → δ (f m) m' * ΣN λ n → δ (f n) n' * e m n

pushV : (N → N) → (N → ℕ) → N → ℕ
pushV f v x = ΣN λ m → δ (f m) x * v m

pushV-total : (f : N → N) (v : N → ℕ) → ΣN (pushV f v) ≡ ΣN v
pushV-total f v = trans (Σ-fiber f (λ _ m → v m)) refl

private
  swap3 : (a b c : ℕ) → a * (b * c) ≡ b * (a * c)
  swap3 a b c = trans (sym (*-assoc a b c)) (trans (cong (_* c) (*-comm a b)) (*-assoc b a c))

  -- Σ_n' b(R m' n') Σ_n δ(f n, n') e m n = Σ_n b(R m' (f n)) e m n.
  fiber-row : (f : N → N) (e : Mat) (R : Rel) (m' m : N) →
    ΣN (λ n' → b2n (R m' n') * ΣN λ n → δ (f n) n' * e m n) ≡ ΣN λ n → b2n (R m' (f n)) * e m n
  fiber-row f e R m' m =
    trans (Σ-cong λ n' → trans (sym (Σ-*ᴺ (b2n (R m' n')) (λ n → δ (f n) n' * e m n))) (Σ-cong λ n → swap3 (b2n (R m' n')) (δ (f n) n') (e m n)))
          (Σ-fiber f (λ n' n → b2n (R m' n') * e m n))

-- Row sums after a stage.
push-row : (f : N → N) (e : Mat) (R : Rel) (m' : N) →
  ΣN (λ n' → b2n (R m' n') * push f e m' n') ≡ ΣN λ m → δ (f m) m' * ΣN λ n → b2n (R m' (f n)) * e m n
push-row f e R m' =
  trans (Σ-cong (λ n' → trans (sym (Σ-*ᴺ (b2n (R m' n')) (λ m → δ (f m) m' * ΣN λ n → δ (f n) n' * e m n))) (Σ-cong λ m → swap3 (b2n (R m' n')) (δ (f m) m') (ΣN λ n → δ (f n) n' * e m n))))
  (trans (Σ-swap (λ n' m → δ (f m) m' * (b2n (R m' n') * ΣN λ n → δ (f n) n' * e m n)))
  (Σ-cong λ m → trans (Σ-*ᴺ (δ (f m) m') (λ n' → b2n (R m' n') * ΣN λ n → δ (f n) n' * e m n)) (cong (δ (f m) m' *_) (fiber-row f e R m' m))))

-- Counting after a stage is counting before it with the relation pulled back.
push-cnt : (f : N → N) (e : Mat) (R : Rel) → cnt (push f e) R ≡ cnt e (λ m n → R (f m) (f n))
push-cnt f e R = trans (Σ-cong (push-row f e R)) (Σ-fiber f (λ m' m → ΣN λ n → b2n (R m' (f n)) * e m n))
