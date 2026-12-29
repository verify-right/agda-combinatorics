{-# OPTIONS --safe --without-K #-}

-- A list of matched reduction traces multiplies to one handle word.
-- `matched-handles` sends each trace to a handle word, and
-- `handles-concat` multiplies those words. The carrier of the product
-- is the product of the evaluations: both sides are `foldr _*_ ε`,
-- with the first trace on the left. Both folds of [] are the identity.

open import Relation.Binary.Definitions using (DecidableEquality)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)

module Combinatorics.HandleTrace {D : Set} (_≟_ : DecidableEquality D) (fl : D → D)
  (fl-inv : ∀ d → fl (fl d) ≡ d) (fl-free : ∀ d → fl d ≢ d) where

open import Algebra using (Group)
open import Data.List.Base using (List; []; _∷_; foldr; map)
open import Data.Nat.Base using (ℕ; _+_)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Combinatorics.Quasimorphism using (Handles)
open import Combinatorics.MatchedReduction _≟_ fl fl-inv fl-free using (Reduces)

private
  module MH where
    open import Combinatorics.MatchedHandles _≟_ fl fl-inv fl-free
      public using (ev; matched-handles)
  module HC where
    open import Combinatorics.HandleConcat public using (Entry; handles-concat)
  module Eq where
    open import Relation.Binary.PropositionalEquality public using (cong; subst; refl)

-- A matched reduction trace: a crossing count, a word and a derivation.
Trace : Set
Trace = Σ ℕ (λ n → Σ (List D) (λ w → Reduces n w))

module _ {c ℓ} (G : Group c ℓ) (f : D → Group.Carrier G)
         (hf : ∀ d → Group._≈_ G (f (fl d)) (Group._⁻¹ G (f d))) where
  open Group G renaming (_∙_ to _*_)

  -- Word evaluation of `Combinatorics.MatchedHandles` at `f`.
  ev : List D → Carrier
  ev = MH.ev G f hf

  private
    matched-handles : ∀ {n w} → Reduces n w →
                      Σ Carrier (λ g → Handles G n g × ev w ≈ g)
    matched-handles = MH.matched-handles G f hf

    -- The handle word of one trace. Its length is the trace's crossing count.
    body : (t : Trace) →
           Σ Carrier (λ g → Handles G (proj₁ t) g × ev (proj₁ (proj₂ t)) ≈ g)
    body (n , w , r) with matched-handles r
    ... | g , h , eq = g , h , eq

    toEntry : Trace → HC.Entry G
    toEntry t = proj₁ t , proj₁ (body t) , proj₁ (proj₂ (body t))

    entries : List Trace → List (HC.Entry G)
    entries = map toEntry

    -- Pointwise `ev w ≈ g`, and `_≈_` is a congruence for `_∙_`.
    folds : (ts : List Trace) →
            foldr _*_ ε (map (λ t → ev (proj₁ (proj₂ t))) ts) ≈
            foldr _*_ ε (map (λ e → proj₁ (proj₂ e)) (entries ts))
    folds [] = refl
    folds (t ∷ ts) = ∙-cong (proj₂ (proj₂ (body t))) (folds ts)

    -- Each entry keeps `proj₁ t`, so the summed lengths agree.
    lengths : (ts : List Trace) →
              foldr _+_ 0 (map proj₁ (entries ts)) ≡ foldr _+_ 0 (map proj₁ ts)
    lengths [] = Eq.refl
    lengths (t ∷ ts) = Eq.cong (_+_ (proj₁ t)) (lengths ts)

  handles-traces :
    (ts : List Trace) →
    Σ Carrier (λ p →
      p ≈ foldr _*_ ε (map (λ t → ev (proj₁ (proj₂ t))) ts)
      × Handles G (foldr _+_ 0 (map proj₁ ts)) p)
  handles-traces ts with HC.handles-concat G (entries ts)
  ... | p , p≈gs , hp =
    p , trans p≈gs (sym (folds ts)) , Eq.subst (λ n → Handles G n p) (lengths ts) hp
