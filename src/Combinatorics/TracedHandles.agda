{-# OPTIONS --safe --without-K #-}

-- A traced system is a list of matched reduction traces. Their handle
-- product has length equal to the traced total. This is not Decomposes
-- and does not supply the missing product
-- R * (h * (inv O * inv h)) ≈ H.

open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)

module Combinatorics.TracedHandles {N : ℕ} (fl : Fin N → Fin N)
  (fl-inv : ∀ d → fl (fl d) ≡ d) (fl-free : ∀ d → fl d ≢ d) where

open import Algebra using (Group)
open import Data.Fin.Properties using (_≟_)
open import Data.List.Base using (List; []; _∷_; foldr; map)
open import Data.Nat.Base using (_+_)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
import Relation.Binary.PropositionalEquality as ≡
open import Combinatorics.Quasimorphism using (Handles)
open import Combinatorics.CappedLoops fl fl-inv fl-free using (Traced; module Traced)
import Combinatorics.HandleTrace {Fin N} _≟_ fl fl-inv fl-free as HT
open HT using (Trace)
open Traced using (nil; cons)

-- A trace is a crossing count, a word and a `Reduces` derivation. The
-- matching witness `Closed` is not part of it.
traces : ∀ {Ls γ} → Traced Ls γ → List Trace
traces nil = []
traces (cons {L = L} {n = n} r _ t) = (n , L , r) ∷ traces t

-- The traced index is the sum of the crossing counts, first word on the left.
trace-count : ∀ {Ls γ} (t : Traced Ls γ) →
  foldr _+_ 0 (map proj₁ (traces t)) ≡ γ
trace-count nil = ≡.refl
trace-count (cons {n = n} _ _ t) = ≡.cong (n +_) (trace-count t)

module _ {c ℓ} (G : Group c ℓ) (f : Fin N → Group.Carrier G)
         (hf : ∀ d → Group._≈_ G (f (fl d)) (Group._⁻¹ G (f d))) where
  open Group G renaming (_∙_ to _*_)

  -- Word evaluation of `Combinatorics.HandleTrace` at `f`.
  ev : List (Fin N) → Carrier
  ev = HT.ev G f hf

  -- The handle product of the traces. Its length is the traced total.
  handles-traced : ∀ {Ls γ} (t : Traced Ls γ) →
    Σ Carrier (λ p →
      p ≈ foldr _*_ ε (map (λ tr → ev (proj₁ (proj₂ tr))) (traces t))
      × Handles G γ p)
  handles-traced t with HT.handles-traces G f hf (traces t)
  ... | p , p≈ , hp =
    p , p≈ , ≡.subst (λ n → Handles G n p) (trace-count t) hp
