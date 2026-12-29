{-# OPTIONS --safe --without-K #-}

-- Changes of colour along a list.
--
-- `changes l` counts the places where consecutive entries differ; for
-- [a, a, b, a] with a ≠ b it is 2.  Concatenation adds changes up to one
-- (`changes-++-lo`, `changes-++-hi`).  A list of pairwise distinct
-- entries all occurring in `l` has length at most `changes l + 1`
-- (`distinct-le-changes`).
--
-- Port of `changes`, `changes_append` and `card_toFinset_le_changes`
-- (abc-lean, SurfaceMap/EdgeBound.lean), with finite sets replaced by
-- lists without repetition.

module Combinatorics.Changes where

open import Data.List using (List; []; _∷_; _++_; length)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.List.Relation.Unary.AllPairs using (_∷_) renaming ([] to []ᵖ)
open import Data.List.Relation.Unary.All as All using (All) renaming (_∷_ to _∷ᵃ_; [] to []ᵃ)
open import Data.List.Relation.Unary.Unique.Propositional using (Unique)
open import Data.Nat using (ℕ; zero; suc; _+_; _≤_; z≤n; s≤s)
open import Data.Nat.Properties using (≤-refl; ≤-trans; +-mono-≤; +-assoc; m≤n+m; n≤1+n; +-suc; ≤-reflexive; +-monoʳ-≤)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Product using (_×_; _,_)
open import Relation.Nullary using (Dec; yes; no)
open import Relation.Binary using (DecidableEquality)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst)

module _ {C : Set} (_≟_ : DecidableEquality C) where

  jumpD : ∀ {a b : C} → Dec (a ≡ b) → ℕ
  jumpD (yes _) = 0
  jumpD (no _) = 1

  jump : C → C → ℕ
  jump a b = jumpD (a ≟ b)

  jump-le : ∀ a b → jump a b ≤ 1
  jump-le a b = go (a ≟ b)
    where go : ∀ {a b : C} (d : Dec (a ≡ b)) → jumpD d ≤ 1
          go (yes _) = z≤n
          go (no _) = ≤-refl

  changes : List C → ℕ
  changes [] = 0
  changes (a ∷ []) = 0
  changes (a ∷ b ∷ l) = jump a b + changes (b ∷ l)

  changes-++-lo : ∀ l m → changes l + changes m ≤ changes (l ++ m)
  changes-++-lo [] m = ≤-refl
  changes-++-lo (a ∷ []) [] = z≤n
  changes-++-lo (a ∷ []) (b ∷ m) = m≤n+m (changes (b ∷ m)) (jump a b)
  changes-++-lo (a ∷ b ∷ l) m =
    ≤-trans (≤-reflexive (+-assoc (jump a b) _ _))
            (+-monoʳ-≤ (jump a b) (changes-++-lo (b ∷ l) m))

  changes-++-hi : ∀ l m → changes (l ++ m) ≤ suc (changes l + changes m)
  changes-++-hi [] m = n≤1+n _
  changes-++-hi (a ∷ []) [] = z≤n
  changes-++-hi (a ∷ []) (b ∷ m) = +-mono-≤ (jump-le a b) (≤-refl {changes (b ∷ m)})
  changes-++-hi (a ∷ b ∷ l) m =
    ≤-trans (+-monoʳ-≤ (jump a b) (changes-++-hi (b ∷ l) m))
            (≤-reflexive (trans (+-suc (jump a b) _) (cong suc (sym (+-assoc (jump a b) _ _)))))

  -- remove the entry a
  dropD : (a x : C) → List C → List C → Dec (x ≡ a) → List C
  dropD a x u r (yes _) = r
  dropD a x u r (no _) = x ∷ r

  drop : C → List C → List C
  drop a [] = []
  drop a (x ∷ u) = dropD a x u (drop a u) (x ≟ a)

  private
    drop-all : ∀ {a u} → All (_≢ a) u → drop a u ≡ u
    drop-all []ᵃ = refl
    drop-all {a} {x ∷ u} (p ∷ᵃ ps) = go (x ≟ a)
      where go : (d : Dec (x ≡ a)) → dropD a x u (drop a u) d ≡ x ∷ u
            go (yes q) = ⊥-elim (p q)
            go (no _) = cong (x ∷_) (drop-all ps)

    all-drop : ∀ {P : C → Set} {a u} → All P u → All P (drop a u)
    all-drop []ᵃ = []ᵃ
    all-drop {P} {a} {x ∷ u} (p ∷ᵃ ps) = go (x ≟ a)
      where go : (d : Dec (x ≡ a)) → All P (dropD a x u (drop a u) d)
            go (yes _) = all-drop ps
            go (no _) = p ∷ᵃ all-drop ps

  unique-drop : ∀ {a u} → Unique u → Unique (drop a u)
  unique-drop []ᵖ = []ᵖ
  unique-drop {a} {x ∷ u} (px ∷ pu) = go (x ≟ a)
    where go : (d : Dec (x ≡ a)) → Unique (dropD a x u (drop a u) d)
          go (yes _) = unique-drop pu
          go (no _) = all-drop px ∷ unique-drop pu

  mem-drop : ∀ {a y u} → y ∈ drop a u → y ∈ u × y ≢ a
  mem-drop {a} {y} {x ∷ u} m = go (x ≟ a) m
    where
    go : (d : Dec (x ≡ a)) → y ∈ dropD a x u (drop a u) d → y ∈ (x ∷ u) × y ≢ a
    go (yes _) m' with mem-drop m'
    ... | i , n = there i , n
    go (no n) (here p) = here p , λ q → n (trans (sym p) q)
    go (no n) (there m') with mem-drop m'
    ... | i , n' = there i , n'

  len-drop : ∀ {a u} → Unique u → length u ≤ suc (length (drop a u))
  len-drop []ᵖ = z≤n
  len-drop {a} {x ∷ u} (px ∷ pu) = go (x ≟ a)
    where
    go : (d : Dec (x ≡ a)) → suc (length u) ≤ suc (length (dropD a x u (drop a u) d))
    go (yes q) = s≤s (≤-reflexive (cong length (sym (drop-all (All.map (λ n r → n (trans q (sym r))) px)))))
    go (no _) = s≤s (len-drop pu)

  -- entries without repetition occurring in l: at most changes l + 1
  distinct-le-changes : ∀ l {u} → Unique u → (∀ {y} → y ∈ u → y ∈ l) →
                        length u ≤ suc (changes l)
  distinct-le-changes [] {[]} _ _ = z≤n
  distinct-le-changes [] {x ∷ u} _ sub with sub (here refl)
  ... | ()
  distinct-le-changes (a ∷ []) {u} uq sub = ≤-trans (len-drop {a} uq) (s≤s (≤-reflexive (cong length (empty (drop a u) sub'))))
    where
    sub' : ∀ {y} → y ∈ drop a u → ⊥
    sub' m with mem-drop m
    ... | i , n with sub i
    ... | here p = n p
    empty : ∀ (v : List C) → (∀ {y} → y ∈ v → ⊥) → v ≡ []
    empty [] _ = refl
    empty (x ∷ v) f = ⊥-elim (f (here refl))
  distinct-le-changes (a ∷ b ∷ l) {u} uq sub =
    step a b l uq sub (distinct-le-changes (b ∷ l)) (a ≟ b)
    where
    step : ∀ (a b : C) l {u} → Unique u → (∀ {y} → y ∈ u → y ∈ (a ∷ b ∷ l)) →
           (∀ {u'} → Unique u' → (∀ {y} → y ∈ u' → y ∈ (b ∷ l)) → length u' ≤ suc (changes (b ∷ l))) →
           (d : Dec (a ≡ b)) → length u ≤ suc (jumpD d + changes (b ∷ l))
    step a b l {u} uq sub ih (yes p) = ih uq (λ m → fix (sub m))
      where fix : ∀ {y} → y ∈ (a ∷ b ∷ l) → y ∈ (b ∷ l)
            fix (here q) = here (trans q p)
            fix (there m) = m
    step a b l {u} uq sub ih (no n) = ≤-trans (len-drop {a} uq)
      (s≤s (ih (unique-drop uq) (λ m → fix (mem-drop m))))
      where fix : ∀ {y} → _ → y ∈ (b ∷ l)
            fix (i , ne) with sub i
            ... | here q = ⊥-elim (ne q)
            ... | there m = m

  jump-same : ∀ {a b : C} → a ≡ b → jump a b ≡ 0
  jump-same {a} {b} p = go (a ≟ b)
    where go : (d : Dec (a ≡ b)) → jumpD d ≡ 0
          go (yes _) = refl
          go (no n) = ⊥-elim (n p)

  -- a list of one colour has no changes
  changes-const : ∀ {own} l → All (_≡ own) l → changes l ≡ 0
  changes-const [] _ = refl
  changes-const (a ∷ []) _ = refl
  changes-const (a ∷ b ∷ l) (pa ∷ᵃ pb ∷ᵃ ps) =
    trans (cong₂ _+_ (jump-same (trans pa (sym pb))) (changes-const (b ∷ l) (pb ∷ᵃ ps))) refl
