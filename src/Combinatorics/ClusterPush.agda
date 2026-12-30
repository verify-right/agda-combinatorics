{-# OPTIONS --safe --without-K #-}

-- Pushforward of dart counts respects composition, including the diagonal.
-- Observe a single matrix entry by counting against the indicator of its
-- ordered pair. This reduces composition to ClusterStage.push-cnt.
open import Data.Nat.Base using (ℕ)
module Combinatorics.ClusterPush (nN : ℕ) where

open import Data.Nat.Base using (_*_)
open import Data.Nat.Properties using (*-identityˡ)
open import Data.Bool.Base using (_∧_)
open import Data.Fin.Properties using (_≟_)
open import Function.Base using (id; _∘_)
open import Relation.Nullary using (yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; cong₂; sym; trans)
open import Combinatorics.ClusterMerge using (module Stage)
open Stage nN
open import Combinatorics.FinSum using (Σ-cong; Σ-δ; δ; δ-≡; δ-≢)

push-cong : ∀ {f g : N → N} {e d : Mat} → (∀ i → f i ≡ g i) → (∀ i j → e i j ≡ d i j) →
            ∀ m n → push f e m n ≡ push g d m n
push-cong {f} {g} fg ed m n = Σ-cong λ i → cong₂ _*_ (cong (λ k → δ k m) (fg i))
  (Σ-cong λ j → cong₂ _*_ (cong (λ k → δ k n) (fg j)) (ed i j))

push-id : ∀ e m n → push id e m n ≡ e m n
push-id e m n = trans (Σ-cong λ i → cong (δ i m *_) (Σ-δ (e i) n)) (Σ-δ (λ i → e i n) m)

private
  coeff : ∀ a m b n x → δ a m * (δ b n * x) ≡ b2n (eqb a m ∧ eqb b n) * x
  coeff a m b n x with a ≟ m | b ≟ n
  ... | no ne | _ rewrite δ-≢ ne = refl
  ... | yes am | no ne rewrite δ-≡ am | δ-≢ ne = refl
  ... | yes am | yes bn rewrite δ-≡ am | δ-≡ bn = *-identityˡ (1 * x)

  entry : ∀ f e m n → push f e m n ≡ cnt e (λ a b → eqb (f a) m ∧ eqb (f b) n)
  entry f e m n = Σ-cong λ a → trans
    (sym (Σ-*ᴺ (δ (f a) m) (λ b → δ (f b) n * e a b)))
    (Σ-cong λ b → coeff (f a) m (f b) n (e a b))

push-comp : ∀ f g e m n → push f (push g e) m n ≡ push (f ∘ g) e m n
push-comp f g e m n = trans (entry f (push g e) m n)
  (trans (push-cnt g e (λ a b → eqb (f a) m ∧ eqb (f b) n)) (sym (entry (f ∘ g) e m n)))
