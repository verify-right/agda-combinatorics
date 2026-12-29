{-# OPTIONS --safe --without-K #-}

-- Brooks' counting quasimorphism on a free group.
--
-- Colour the letters (darts) by a function `colour`.  For a reduced word
-- l, ψ l is the number of colour changes along the inverse word, less
-- the number along l.  On the free group of reduced words, ψ is an odd
-- function, additive up to 3: three junctions are involved (the common
-- beginning of two words cancels, `exists-cancel`).  If all letters of l
-- have one colour, the number of distinct colours of the partners (the
-- entries of the inverse word) is at most ψ l + 1.
--
-- Port of `countingQuasimorphism`, `isQuasimorphism_countingQuasimorphism`
-- and `card_colours_le_countingQuasimorphism` (abc-lean,
-- SurfaceMap/EdgeBound.lean).
--
-- References: R. Brooks, Some remarks on bounded cohomology, Riemann
-- surfaces and related topics, Ann. of Math. Stud. 97 (1981);
-- D. Calegari, scl, MSJ Memoirs 20 (2009), ch. 2.

module Combinatorics.CountingQuasimorphism where

open import Data.Integer as ℤ using (ℤ; _+_; _-_; -_; +_)
open import Data.Integer.Properties as ℤₚ using ()
open import Data.Integer.Solver using (module +-*-Solver)
open import Data.List using (List; []; _∷_; _++_; length; map; reverse)
open import Data.List.Properties using (map-++; reverse-++)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.All using (All)
open import Data.List.Relation.Unary.All.Properties using (map⁺)
open import Data.List.Relation.Unary.Unique.Propositional using (Unique)
open import Data.Nat as ℕ using (ℕ)
open import Data.Product using (Σ; _,_; proj₁; proj₂)
open import Relation.Binary using (DecidableEquality)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)

open import Combinatorics.Changes
open import Combinatorics.Quasimorphism
import Combinatorics.FreeWord as FW

open +-*-Solver

module Counting {L C : Set} (_≟L_ : DecidableEquality L) (_≟C_ : DecidableEquality C)
         (flip : L → L) (flip-flip : ∀ a → flip (flip a) ≡ a) (colour : L → C) where

  open FW.Words _≟L_ flip flip-flip

  private
    cc : List C → ℕ
    cc = changes _≟C_

  -- value on a word
  ψ : List L → ℤ
  ψ l = + cc (map colour (invL l)) - + cc (map colour l)

  invL-++ : ∀ l m → invL (l ++ m) ≡ invL m ++ invL l
  invL-++ l m = trans (cong (λ t → reverse t) (map-++ flip l m)) (reverse-++ (map flip l) (map flip m))

  ψ-odd : ∀ l → ψ (invL l) ≡ - ψ l
  ψ-odd l = trans (cong (λ t → + cc (map colour t) - + cc (map colour (invL l))) (invL-invL l))
                  (lem (+ cc (map colour l)) (+ cc (map colour (invL l))))
    where lem : ∀ x y → x - y ≡ - (y - x)
          lem = solve 2 (λ x y → x :- y := :- (y :- x)) refl

  private
    cast : ∀ {m n} → m ℕ.≤ n → + m ℤ.≤ + n
    cast = ℤ.+≤+

    cw : List L → ℤ
    cw w = + cc (map colour w)

    ch-lo : ∀ w₁ w₂ → cw w₁ + cw w₂ ℤ.≤ cw (w₁ ++ w₂)
    ch-lo w₁ w₂ = subst (λ t → cw w₁ + cw w₂ ℤ.≤ + cc t) (sym (map-++ colour w₁ w₂))
                        (cast (changes-++-lo _≟C_ (map colour w₁) (map colour w₂)))

    ch-hi : ∀ w₁ w₂ → cw (w₁ ++ w₂) ℤ.≤ + 1 + (cw w₁ + cw w₂)
    ch-hi w₁ w₂ = subst (λ t → + cc t ℤ.≤ + 1 + (cw w₁ + cw w₂)) (sym (map-++ colour w₁ w₂))
                        (cast (changes-++-hi _≟C_ (map colour w₁) (map colour w₂)))

    cw-inv : ∀ l m → cw (invL (l ++ m)) ≡ cw (invL m ++ invL l)
    cw-inv l m = cong cw (invL-++ l m)

  -- ψ is additive up to one at a junction
  junction-lo : ∀ l m → ψ l + ψ m ℤ.≤ ψ (l ++ m) + + 1
  junction-lo l m = comb2 (subst (λ z → cw (invL m) + cw (invL l) ℤ.≤ z) (sym (cw-inv l m)) (ch-lo (invL m) (invL l)))
                          (ch-hi l m)
                          (solve 6 (λ a a' b b' p p' → (p' :- (b' :+ a')) :+ ((con (+ 1) :+ (a :+ b)) :- p)
                                       := ((p' :- p) :+ con (+ 1)) :- ((a' :- a) :+ (b' :- b))) refl (cw l) (cw (invL l)) (cw m) (cw (invL m)) (cw (l ++ m)) (cw (invL (l ++ m))))

  junction-hi : ∀ l m → ψ (l ++ m) ℤ.≤ ψ l + ψ m + + 1
  junction-hi l m = comb2 (subst (λ z → z ℤ.≤ + 1 + (cw (invL m) + cw (invL l))) (sym (cw-inv l m)) (ch-hi (invL m) (invL l)))
                          (ch-lo l m)
                          (solve 6 (λ a a' b b' p p' → ((con (+ 1) :+ (b' :+ a')) :- p') :+ (p :- (a :+ b))
                                       := (((a' :- a) :+ (b' :- b)) :+ con (+ 1)) :- (p' :- p)) refl (cw l) (cw (invL l)) (cw m) (cw (invL m)) (cw (l ++ m)) (cw (invL (l ++ m))))

  private
    -- three junctions: x⁻¹ y⁻¹ , y z and x⁻¹ z
    core : ∀ x y z → ψ (invL x ++ invL y) + ψ (y ++ z) ℤ.≤ ψ (invL x ++ z) + + 3
    core x y z = comb3 h₁ (junction-hi y z) (junction-lo (invL x) z)
      (solve 6 (λ X y z XY yz P →
          ((((X :+ (:- y)) :+ con (+ 1)) :- XY) :+ (((y :+ z) :+ con (+ 1)) :- yz)) :+ ((P :+ con (+ 1)) :- (X :+ z))
          := (P :+ con (+ 3)) :- (XY :+ yz)) refl
        (ψ (invL x)) (ψ y) (ψ z) (ψ (invL x ++ invL y)) (ψ (y ++ z)) (ψ (invL x ++ z)))
      where
      h₁ : ψ (invL x ++ invL y) ℤ.≤ ψ (invL x) + (- ψ y) + + 1
      h₁ = subst (λ t → ψ (invL x ++ invL y) ℤ.≤ ψ (invL x) + t + + 1) (ψ-odd y)
                 (junction-hi (invL x) (invL y))

  invL-cancel : ∀ {x y z} → Red (invL x ++ z) → mulL (invL x ++ invL y) (y ++ z) ≡ invL x ++ z
  invL-cancel {x} {y} {z} r =
    trans (mulL-++ (invL x) (invL y) (y ++ z))
      (trans (cong (mulL (invL x)) (cancel-prefix y z)) (mulL-append (invL x) r))

  countingQuasimorphism : IsQuasimorphism FreeGroup (λ g → ψ (proj₁ g)) (+ 3)
  countingQuasimorphism = record
    { φ-cong = cong ψ
    ; add-le = add
    ; odd = λ g → ψ-odd (proj₁ g)
    }
    where
    add : ∀ g h → ψ (proj₁ g) + ψ (proj₁ h) ℤ.≤ ψ (mulL (proj₁ g) (proj₁ h)) + + 3
    add (W , rW) (H , rH) = go (exists-cancel (invL W) (subst Red (sym (invL-invL W)) rW) rH)
      where
      go : Cancel (invL W) H → ψ W + ψ H ℤ.≤ ψ (mulL W H) + + 3
      go (cancel x y z el eh r) =
        subst (λ t → ψ t + ψ H ℤ.≤ ψ (mulL t H) + + 3) (sym eW)
          (subst (λ t → ψ (invL x ++ invL y) + ψ t ℤ.≤ ψ (mulL (invL x ++ invL y) t) + + 3) (sym eh)
            (subst (λ t → ψ (invL x ++ invL y) + ψ (y ++ z) ℤ.≤ ψ t + + 3) (sym (invL-cancel {x} {y} {z} r))
              (core x y z)))
        where
        eW : W ≡ invL x ++ invL y
        eW = trans (sym (invL-invL W)) (trans (cong invL el) (invL-++ y x))

  -- If all letters of l have one colour, the distinct colours of the
  -- partners (the entries of the inverse word) number at most ψ l + 1.
  card-colours-le : ∀ {own : C} l {u} → All (λ d → colour d ≡ own) l → Unique u →
                    (∀ {y} → y ∈ u → y ∈ map colour (invL l)) →
                    + length u ℤ.≤ ψ l + + 1
  card-colours-le {own} l {u} same uq sub =
    subst (λ t → + length u ℤ.≤ + cc (map colour (invL l)) - + t + + 1) (sym z)
      (subst (λ t → + length u ℤ.≤ t + + 1 ) (sym (ℤₚ-sub0 (+ cc (map colour (invL l)))))
        (subst (λ t → + length u ℤ.≤ t) (ℤₚ.+-comm (+ 1) (+ cc (map colour (invL l))))
          (cast (distinct-le-changes _≟C_ (map colour (invL l)) uq sub))))
    where
    z : cc (map colour l) ≡ 0
    z = changes-const _≟C_ (map colour l) (map⁺ same)
    ℤₚ-sub0 : ∀ x → x - + 0 ≡ x
    ℤₚ-sub0 = solve 1 (λ x → x :- con (+ 0) := x) refl
