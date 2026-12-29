{-# OPTIONS --safe --without-K #-}

-- Injectivity of the dart representative, and duplicate-freeness of its image.
--
-- `toDart d = (rep d , side d)`.  The same image is the same representative and
-- the same side, and the side says which end of `{d, fl d}` was chosen, so that
-- end is recovered.  `fl` is an involution.  A duplicate-free system
-- (`CappedSystem.Valid.uniq`: `Unique (darts Ls)`, the concatenation of the
-- words) therefore stays duplicate-free after `map toDart`.  The family form
-- used by `CardLe` — `nN = length Ls`, `M = toM` — follows by list membership:
-- a dart of `M u` and of `M v` is the image of one dart of both words, and a
-- duplicate-free concatenation lists each dart in one word.  Not `CardLe.Genus`.

open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)

module Combinatorics.CappedImage {N : ℕ} (fl : Fin N → Fin N) (fl-inv : ∀ d → fl (fl d) ≡ d)
  (fl-free : ∀ d → fl d ≢ d) where

open import Data.Bool.Base using (true; false; if_then_else_)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Fin.Base using (zero; suc)
open import Data.List.Base using (List; []; _∷_; _++_; concat; map; lookup; length)
open import Data.List.Properties using (concat-map)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-map⁻; ∈-concat⁺′; ∈-lookup)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.List.Relation.Unary.Unique.Propositional using (Unique; head; tail)
open import Data.List.Relation.Unary.Unique.Propositional.Properties using (map⁺)
import Data.List.Relation.Unary.All as All
import Data.List.Relation.Unary.All.Properties as AllP
open import Data.Product.Base using (_,_)
open import Data.Product.Properties using (,-injective)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong; subst)
open import Combinatorics.CappedDart fl fl-inv fl-free using (toDart; toM; rep; side)
open import Combinatorics.CappedSystem fl fl-inv fl-free using (darts)

private
  -- the chosen side is that end; the other side is its partner
  rep-of : ∀ d → side d ≡ true → rep d ≡ d
  rep-of d sd = cong (λ b → if b then d else fl d) sd

  rep-other : ∀ d → side d ≡ false → rep d ≡ fl d
  rep-other d sd = cong (λ b → if b then d else fl d) sd

  -- an involution is injective
  from-fl : ∀ {d e} → fl d ≡ fl e → d ≡ e
  from-fl {d} {e} p = trans (sym (fl-inv d)) (trans (cong fl p) (fl-inv e))

-- same representative and the same side, hence the same end
toDart-inj : ∀ {d e} → toDart d ≡ toDart e → d ≡ e
toDart-inj {d} {e} eq with ,-injective eq
... | rd , sd = end (side d) refl sd
  where
  end : ∀ b → side d ≡ b → side d ≡ side e → d ≡ e
  end true p q =
    trans (sym (rep-of d p)) (trans rd (rep-of e (trans (sym q) p)))
  end false p q =
    from-fl (trans (sym (rep-other d p)) (trans rd (rep-other e (trans (sym q) p))))

private
  -- the two sides of a duplicate-free concatenation share no element
  ++-∉ : ∀ {A : Set} (xs ys : List A) → Unique (xs ++ ys) → ∀ {z} → z ∈ xs → z ∈ ys → ⊥
  ++-∉ [] ys _ ()
  ++-∉ (x ∷ xs) ys u (here refl) zy = All.lookup (AllP.++⁻ʳ xs (head u)) zy refl
  ++-∉ (_ ∷ xs) ys u (there zx) zy = ++-∉ xs ys (tail u) zx zy

  tail-uniq : ∀ {A : Set} (xs ys : List A) → Unique (xs ++ ys) → Unique ys
  tail-uniq [] ys u = u
  tail-uniq (_ ∷ xs) ys u = tail-uniq xs ys (tail u)

  -- each element lies in one block; the index is read off list membership
  blocks : ∀ {A : Set} (Ls : List (List A)) → Unique (concat Ls) →
           ∀ {z} (i j : Fin (length Ls)) → z ∈ lookup Ls i → z ∈ lookup Ls j → i ≡ j
  blocks [] _ ()
  blocks (L ∷ Ls) uq zero zero _ _ = refl
  blocks (L ∷ Ls) uq zero (suc j) zi zj =
    ⊥-elim (++-∉ L (concat Ls) uq zi (∈-concat⁺′ zj (∈-lookup {xs = Ls} j)))
  blocks (L ∷ Ls) uq (suc i) zero zi zj =
    ⊥-elim (++-∉ L (concat Ls) uq zj (∈-concat⁺′ zi (∈-lookup {xs = Ls} i)))
  blocks (L ∷ Ls) uq (suc i) (suc j) zi zj =
    cong suc (blocks Ls (tail-uniq L (concat Ls) uq) i j zi zj)

-- `map toDart` preserves a duplicate-free concatenation of the words
uniq-image : ∀ {Ls} → Unique (darts Ls) → Unique (concat (map (map toDart) Ls))
uniq-image {Ls} uq = subst Unique (sym (concat-map {f = toDart} Ls)) (map⁺ toDart-inj uq)

-- `CardLe`: `nN = length Ls`, `M = toM`.  A dart of `M u` and of `M v` forces `u ≡ v`.
toM-uniq : ∀ {Ls} → Unique (darts Ls) →
           ∀ {d} {u v : Fin (length Ls)} → d ∈ toM Ls u → d ∈ toM Ls v → u ≡ v
toM-uniq {Ls} uq {d} {u} {v} du dv with ∈-map⁻ toDart du | ∈-map⁻ toDart dv
... | x , xu , refl | y , yv , xy =
  blocks Ls uq u v xu (subst (_∈ lookup Ls v) (sym (toDart-inj xy)) yv)
