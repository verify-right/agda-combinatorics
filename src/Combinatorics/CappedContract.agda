{-# OPTIONS --safe --without-K #-}
-- Contracting a non-loop edge of a multi-vertex system.
--
-- Let x ∈ X = x ∷ A and y = fl x ∈ Y = y ∷ B be darts of two different words of a system, the other words being
-- Rest.  Contracting the edge {x, y} replaces X and Y by one word B ++ A and removes x and y.
-- Vertex permutation (`σ-merge`): short-cutting x and then y in σ ∘ tr x y gives the vertex permutation of the
-- contracted system,
--     sc (sc (σS (X ∷ Y ∷ Rest) ∘ tr x y) x) y = σS ((B ++ A) ∷ Rest).
-- Proof: the rotations of X and Y compose with the transposition to the rotation of x ∷ B ++ y ∷ A
-- (`Combinatorics.WordSplit.nxt-split2`); the rotations of Rest commute with these (`Combinatorics.CappedPerm`);
-- short-cutting a dart fixed by the other factors cuts it out of the rotation (`Combinatorics.ShortcutCompose`,
-- `Combinatorics.WordCut.nxt-cut`).
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)

module Combinatorics.CappedContract {N : ℕ} where

open import Data.Fin.Properties using (_≟_)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List.Base using (List; []; _∷_; _++_; concat)
open import Data.List.Membership.Propositional using (_∈_; _∉_)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ˡ; ∈-++⁺ʳ; ∈-++⁻)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.List.Relation.Unary.Unique.Propositional using (Unique)
open import Data.List.Relation.Unary.AllPairs using (_∷_)
open import Data.List.Relation.Binary.Permutation.Propositional using (_↭_; ↭-refl)
open import Data.List.Relation.Binary.Permutation.Propositional.Properties using (++-commutativeMonoid)
open import Data.Product.Base using (_×_; _,_)
open import Relation.Binary.PropositionalEquality using (refl; sym; cong) renaming (trans to ≡-trans)
import Algebra.Solver.CommutativeMonoid as Sol
open import Combinatorics.Shortcut using (sc)
open import Combinatorics.ShortcutCompose using (sc-cong; sc-comp-left)
open import Combinatorics.TranspositionCycles using (tr; tr-inv)
open import Combinatorics.WordRotation {Fin N} _≟_ using (nxt; nxt-miss)
open import Combinatorics.WordKit {N} using (Disj; uniq-++; uniq-↭)
open import Combinatorics.WordCut {N} using (nxt-cut)
open import Combinatorics.WordSplit {N} using (nxt-split2)
open import Combinatorics.CappedPerm {N}

private
  open Sol (++-commutativeMonoid {A = Fin N}) using (solve; _⊕_; _⊜_)

  perm-W : ∀ (x : Fin N) A y B T → (x ∷ A) ++ y ∷ B ++ T ↭ (x ∷ B ++ y ∷ A) ++ T
  perm-W x A y B T = solve 5 (λ x a y b t → (x ⊕ a) ⊕ y ⊕ b ⊕ t ⊜ (x ⊕ b ⊕ y ⊕ a) ⊕ t) ↭-refl (x ∷ []) A (y ∷ []) B T

  perm-C : ∀ (x : Fin N) A y B T → (x ∷ A) ++ y ∷ B ++ T ↭ x ∷ y ∷ ((B ++ A) ++ T)
  perm-C x A y B T = solve 5 (λ x a y b t → (x ⊕ a) ⊕ y ⊕ b ⊕ t ⊜ x ⊕ y ⊕ ((b ⊕ a) ⊕ t)) ↭-refl (x ∷ []) A (y ∷ []) B T

  tailU : ∀ {a : Fin N} {L} → Unique (a ∷ L) → Unique L
  tailU (_ ∷ v) = v

-- The darts of the two words, moved to the front.
perm-front : ∀ (x : Fin N) A y B T → (x ∷ A) ++ y ∷ B ++ T ↭ x ∷ y ∷ ((B ++ A) ++ T)
perm-front = perm-C

-- The facts about distinctness used below, from Unique ((x ∷ A) ++ y ∷ B ++ darts Rest).
record Split (x y : Fin N) (A B : List (Fin N)) (Rest : Sys) : Set where
  field
    uX    : Unique (x ∷ A)
    uY    : Unique (y ∷ B)
    uR    : Unique (concat Rest)
    dXR   : Disj (x ∷ A) (concat Rest)
    dYR   : Disj (y ∷ B) (concat Rest)
    dXY   : Disj (x ∷ A) (y ∷ B)
    uW    : Unique (x ∷ B ++ y ∷ A)
    uBA   : Unique (B ++ A)
    uBAy  : Unique (B ++ y ∷ A)
    dBAR  : Disj (B ++ A) (concat Rest)

split : ∀ x y A B Rest → Unique ((x ∷ A) ++ y ∷ B ++ concat Rest) → Split x y A B Rest
split x y A B Rest u with uniq-++ (x ∷ A) _ u
... | uX , uYR , dXYR with uniq-++ (y ∷ B) _ uYR
...   | uY , uR , dYR = record
  { uX = uX ; uY = uY ; uR = uR
  ; dXR = λ h hR → dXYR h (∈-++⁺ʳ (y ∷ B) hR)
  ; dYR = dYR
  ; dXY = λ h hY → dXYR h (∈-++⁺ˡ hY)
  ; uW = proj₁ (uniq-++ (x ∷ B ++ y ∷ A) _ (uniq-↭ (perm-W x A y B (concat Rest)) u))
  ; uBA = proj₁ (uniq-++ (B ++ A) _ (tailU (tailU (uniq-↭ (perm-C x A y B (concat Rest)) u))))
  ; uBAy = tailU (proj₁ (uniq-++ (x ∷ B ++ y ∷ A) _ (uniq-↭ (perm-W x A y B (concat Rest)) u)))
  ; dBAR = λ {z} hBA hR → dBA z hBA hR
  }
  where
    open import Data.Product.Base using (proj₁)
    dBA : ∀ z → z ∈ B ++ A → z ∈ concat Rest → ⊥
    dBA z h hR with ∈-++⁻ B h
    ... | inj₁ hB = dYR (there hB) hR
    ... | inj₂ hA = dXYR (there hA) (∈-++⁺ʳ (y ∷ B) hR)

module Merge {x y : Fin N} {A B : List (Fin N)} {Rest : Sys} (S : Split x y A B Rest) where
  open Split S

  X Y W : List (Fin N)
  X = x ∷ A
  Y = y ∷ B
  W = x ∷ B ++ y ∷ A

  R : Fin N → Fin N
  R = σS Rest

  x≢y : x ≡ y → ⊥
  x≢y e = dXY (here refl) (here e)

  Rx : R x ≡ x
  Rx = σS-miss Rest x (dXR (here refl))

  Ry : R y ≡ y
  Ry = σS-miss Rest y (dYR (here refl))

  Rinj : ∀ {a b} → R a ≡ R b → a ≡ b
  Rinj = σS-inj Rest uR

  σ-fact : ∀ w → σS (X ∷ Y ∷ Rest) w ≡ R (nxt X (nxt Y w))
  σ-fact w = sym (≡-trans (σS-comm Rest X uR uX dXR (nxt Y w)) (cong (nxt X) (σS-comm Rest Y uR uY dYR w)))

  -- ρ = σ ∘ tr x y is R ∘ (rotation of x B y A)
  ρ-fact : ∀ w → σS (X ∷ Y ∷ Rest) (tr x y w) ≡ R (nxt W w)
  ρ-fact w = ≡-trans (σ-fact (tr x y w))
    (cong R (≡-trans (sym (nxt-split2 x y B A uW (tr x y w))) (cong (nxt W) (tr-inv x y x≢y w))))

  -- cutting x
  σ-cut-x : ∀ w → sc (λ v → σS (X ∷ Y ∷ Rest) (tr x y v)) x w ≡ R (nxt (B ++ y ∷ A) w)
  σ-cut-x w = ≡-trans (sc-cong ρ-fact x w)
    (≡-trans (sc-comp-left R (nxt W) Rinj x Rx w) (cong R (nxt-cut [] x (B ++ y ∷ A) uW w)))

  σ-merge : ∀ w → sc (sc (λ v → σS (X ∷ Y ∷ Rest) (tr x y v)) x) y w ≡ σS ((B ++ A) ∷ Rest) w
  σ-merge w = ≡-trans (sc-cong σ-cut-x y w)
    (≡-trans (sc-comp-left R (nxt (B ++ y ∷ A)) Rinj y Ry w)
      (≡-trans (cong R (nxt-cut B y A uBAy w))
        (σS-comm Rest (B ++ A) uR uBA dBAR w)))
