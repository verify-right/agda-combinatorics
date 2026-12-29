{-# OPTIONS --safe --without-K #-}

-- Origin labels along a contraction.
--
-- Fix a group and a labelling `f` of darts with `f (fl d) ≈ (f d)⁻¹`.  A word evaluates
-- by `CappedOrigin.ev`.  `Carry ss Ls` says that each word of `Ls` evaluates to a
-- `CappedAssembly.Prod` of the matching block of `ss`, so the blocks concatenate, in
-- order, to one label list.  `Own` is the start: every word is a product of one private
-- label, and an empty word with no label is the empty product `nilP`.
--
-- A rotation keeps its block (`prod-rot`).  Merging `x ∷ A` with `fl x ∷ B` replaces the
-- two blocks by their concatenation (`prod-merge`); the flat list is unchanged.  A
-- permutation of the words permutes the blocks by the same `↭` (`carry-perm`), so the
-- flat list is permuted by that block permutation.  Along `Contracts`, the blocks of the
-- system reached from `Own` are therefore a partition of the original labels: their
-- concatenation is a permutation of that list (`carry-contracts`).  An empty word
-- produced by a merge keeps the concatenated labels.  A loop-only survivor is only a
-- word of the resulting system.  Traces, handles, and `CardLe.Genus` are not used.

open import Algebra using (Group)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)

module Combinatorics.CappedCarry {N : ℕ} (fl : Fin N → Fin N) (fl-inv : ∀ d → fl (fl d) ≡ d)
  (fl-free : ∀ d → fl d ≢ d)
  {c ℓ} (G : Group c ℓ) (f : Fin N → Group.Carrier G)
  (hf : ∀ d → Group._≈_ G (f (fl d)) (Group._⁻¹ G (f d))) where

open import Level using (_⊔_)
open import Data.List.Base using (List; []; _∷_; _++_; concat)
open import Data.List.Properties using (++-assoc)
open import Data.Product.Base using (Σ; _,_; _×_)
open import Data.List.Relation.Binary.Permutation.Propositional
  using (_↭_; ↭-sym; ↭-reflexive)
  renaming (refl to ↭refl; prep to ↭prep; swap to ↭swap; trans to ↭trans)
open import Data.List.Relation.Binary.Permutation.Propositional.Properties
  using (++⁺ˡ; ++⁺ʳ; ++-comm)
open import Relation.Binary.PropositionalEquality using (refl; sym; cong)
open import Relation.Binary.Construct.Closure.ReflexiveTransitive using (ε; _◅_)
open import Combinatorics.CappedPerm {N} using (Sys)
open import Combinatorics.CappedSteps fl fl-inv fl-free using (Step; Contracts; perm; rot; merge)
open import Combinatorics.CappedAssembly using (Prod; nilP)
open import Combinatorics.CappedOrigin using (ev; prod-rot; prod-merge)

G₀ : Set c
G₀ = Group.Carrier G

evL : List (Fin N) → G₀
evL = ev G fl f hf

-- the flat label list of a block permutation
blocks-↭ : ∀ {a} {A : Set a} {xs ys : List (List A)} → xs ↭ ys → concat xs ↭ concat ys
blocks-↭ ↭refl = ↭refl
blocks-↭ (↭prep s p) = ++⁺ˡ s (blocks-↭ p)
blocks-↭ (↭swap {xs = xs} s t p) =
  ↭trans (↭-reflexive (sym (++-assoc s t (concat xs))))
    (↭trans (++⁺ʳ (concat xs) (++-comm s t))
      (↭trans (↭-reflexive (++-assoc t s (concat xs)))
        (++⁺ˡ t (++⁺ˡ s (blocks-↭ p)))))
blocks-↭ (↭trans p q) = ↭trans (blocks-↭ p) (blocks-↭ q)

module _ {ι : Set} (r : ι → G₀) where

  -- one labelled product per word; `ss` is the list of blocks, in the same order
  data Carry : List (List ι) → Sys → Set (c ⊔ ℓ) where
    []  : Carry [] []
    _∷_ : ∀ {s ss w Ls} → Prod G r s (evL w) → Carry ss Ls → Carry (s ∷ ss) (w ∷ Ls)

  -- each word is a product of its own label; an empty word may carry no label
  data Own : List ι → Sys → Set (c ⊔ ℓ) where
    []   : Own [] []
    none : ∀ {is Ls} → Own is Ls → Own is ([] ∷ Ls)
    one  : ∀ {i is w Ls} → Prod G r (i ∷ []) (evL w) → Own is Ls → Own (i ∷ is) (w ∷ Ls)

  -- the blocks of `Ms` partition `orig`: concatenation up to the permutations of the words
  record Partition (orig : List ι) (Ms : Sys) : Set (c ⊔ ℓ) where
    constructor partition
    field
      blocks : List (List ι)
      cover  : concat blocks ↭ orig
      rows   : Carry blocks Ms

  -- an empty word with an empty block is the empty product
  nil-word : Prod G r [] (evL [])
  nil-word = nilP (Group.refl G)

  spine : ∀ {is Ls} → Own is Ls → List (List ι)
  spine [] = []
  spine (none o) = [] ∷ spine o
  spine (one {i = i} _ o) = (i ∷ []) ∷ spine o

  own-rows : ∀ {is Ls} (o : Own is Ls) → Carry (spine o) Ls
  own-rows [] = []
  own-rows (none o) = nil-word ∷ own-rows o
  own-rows (one p o) = p ∷ own-rows o

  own-flat : ∀ {is Ls} (o : Own is Ls) → concat (spine o) ≡ is
  own-flat [] = refl
  own-flat (none o) = own-flat o
  own-flat (one {i = i} _ o) = cong (i ∷_) (own-flat o)

  -- the word permutation moves the products; built by the same `refl` / `prep` / `swap` / `trans`
  carry-perm : ∀ {ss Ls Ms} → Ls ↭ Ms → Carry ss Ls →
               Σ (List (List ι)) (λ ss′ → ss ↭ ss′ × Carry ss′ Ms)
  carry-perm {ss = ss} ↭refl rows = ss , ↭refl , rows
  carry-perm (↭prep _ p) (_∷_ {s = s} row rows) with carry-perm p rows
  ... | ss′ , q , rows′ = (s ∷ ss′) , ↭prep s q , row ∷ rows′
  carry-perm (↭swap _ _ p) (_∷_ {s = s} row₁ (_∷_ {s = t} row₂ rows)) with carry-perm p rows
  ... | ss′ , q , rows′ = (t ∷ s ∷ ss′) , ↭swap s t q , row₂ ∷ row₁ ∷ rows′
  carry-perm (↭trans p q) rows with carry-perm p rows
  ... | ss₁ , p′ , rows₁ with carry-perm q rows₁
  ... | ss₂ , q′ , rows₂ = ss₂ , ↭trans p′ q′ , rows₂

  -- rotation keeps the block
  carry-rot : ∀ {s ss} P Z Rest →
              Carry (s ∷ ss) ((P ++ Z) ∷ Rest) → Carry (s ∷ ss) ((Z ++ P) ∷ Rest)
  carry-rot P Z Rest (row ∷ rows) = prod-rot G fl f hf P Z row ∷ rows

  -- the two blocks become one, in order
  carry-merge : ∀ {s t ss} x A B Rest →
                Carry (s ∷ t ∷ ss) ((x ∷ A) ∷ (fl x ∷ B) ∷ Rest) →
                Carry ((s ++ t) ∷ ss) ((B ++ A) ∷ Rest)
  carry-merge x A B Rest (Ps ∷ Pt ∷ rows) = prod-merge G fl f hf x A B Ps Pt ∷ rows

  -- one step.  The flat list is unchanged by rotation and merge, and block-permuted by `perm`.
  carry-step : ∀ {ss Ls Ms} → Step Ls Ms → Carry ss Ls →
               Σ (List (List ι)) (λ ss′ → concat ss′ ↭ concat ss × Carry ss′ Ms)
  carry-step (perm p) rows with carry-perm p rows
  ... | ss′ , q , rows′ = ss′ , ↭-sym (blocks-↭ q) , rows′
  carry-step (rot P Z Rest) (_∷_ {s = s} {ss = ss} row rows) =
    (s ∷ ss) , ↭refl , carry-rot P Z Rest (row ∷ rows)
  carry-step (merge x A B Rest) (_∷_ {s = s} Ps (_∷_ {s = t} {ss = ss} Pt rows)) =
    ((s ++ t) ∷ ss) , ↭-reflexive (++-assoc s t (concat ss)) , carry-merge x A B Rest (Ps ∷ Pt ∷ rows)

  carry-star : ∀ {ss Ls Ms} → Contracts Ls Ms → Carry ss Ls →
               Σ (List (List ι)) (λ ss′ → concat ss′ ↭ concat ss × Carry ss′ Ms)
  carry-star {ss = ss} ε rows = ss , ↭refl , rows
  carry-star (s ◅ cs) rows with carry-step s rows
  ... | ss₁ , p , rows₁ with carry-star cs rows₁
  ... | ss₂ , q , rows₂ = ss₂ , ↭trans q p , rows₂

  -- a contraction carries the private labels onto a partition of the resulting words
  carry-contracts : ∀ {is Ls Ms} → Own is Ls → Contracts Ls Ms → Partition is Ms
  carry-contracts o cs with carry-star cs (own-rows o)
  ... | ss , p , rows = partition ss (↭trans p (↭-reflexive (own-flat o))) rows
