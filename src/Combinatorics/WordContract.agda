{-# OPTIONS --safe --without-K #-}
-- Contracting two chords of a one-vertex word.
--
-- Contracting an edge {d, e} of a rotation system with vertex permutation σ gives
--   cont σ d e = sc (sc (σ ∘ tr d e) d) e                (`Combinatorics.DartContraction`).
-- For the cycle x Q x' R, `cont` of the successor map is the product of the successor maps of the cycles Q and R
-- (`cont-nxt`): the transposition splits the vertex and the short-cuts remove x and x'.
-- A second contraction of letters y ∈ Q, y' ∈ R merges the two vertices again.  For the cycle
-- x A y B x' C y' D this gives the vertex permutation of the word C B A D (`cont2-nxt`),
-- the successor map of the word obtained by the crossing step of `Combinatorics.CrossingReduction`.
open import Data.Nat.Base using (ℕ)
module Combinatorics.WordContract {N : ℕ} where

open import Data.Fin.Base using (Fin)
open import Data.Fin.Properties using (_≟_)
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.List.Properties using (++-assoc)
open import Data.List.Membership.Propositional using (_∉_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Empty using (⊥)
open import Data.List.Relation.Unary.Unique.Propositional using (Unique)
open import Data.List.Relation.Unary.AllPairs using (_∷_)
import Data.List.Relation.Unary.All as All
import Data.List.Relation.Unary.All.Properties as AllP
open import Data.List.Relation.Binary.Permutation.Propositional using (_↭_; ↭-refl)
open import Data.List.Relation.Binary.Permutation.Propositional.Properties using (++-commutativeMonoid)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)
open import Relation.Nullary using (yes; no)
import Algebra.Solver.CommutativeMonoid as Sol
open import Combinatorics.Shortcut using (sc)
open import Combinatorics.ShortcutCompose
open import Combinatorics.TranspositionCycles using (tr; tr-inv; tc; at-i; at-j; other; tr-i; tr-j; tr-o)
open import Combinatorics.WordRotation {Fin N} _≟_
open import Combinatorics.WordKit {N}
open import Combinatorics.WordCut {N} using (nxt-cut)
open import Combinatorics.WordSplit {N}

-- Vertex permutation after contracting the edge {d, e}.
cont : (Fin N → Fin N) → Fin N → Fin N → Fin N → Fin N
cont σ d e = sc (sc (λ u → σ (tr d e u)) d) e

tr-sym : ∀ (i j y : Fin N) → (i ≡ j → ⊥) → tr i j y ≡ tr j i y
tr-sym i j y ne with tc i j y
... | at-i p = trans (tr-i i j y p) (sym (tr-j j i y (λ q → ne (trans (sym p) q)) p))
... | at-j np q = trans (tr-j i j y np q) (sym (tr-i j i y q))
... | other np nq = trans (tr-o i j y np nq) (sym (tr-o j i y nq np))

uniq-del : ∀ (P : List (Fin N)) a Q → Unique (P ++ a ∷ Q) → Unique (P ++ Q)
uniq-del []      a Q (_ ∷ u) = u
uniq-del (b ∷ P) a Q (p ∷ u) =
  AllP.++⁺ (AllP.++⁻ˡ P p) (All.tail (AllP.++⁻ʳ P p)) ∷ uniq-del P a Q u

-- The cycle x Q x' R is split into Q and R.
cont-nxt : ∀ x x' Q R → Unique (x ∷ Q ++ x' ∷ R) → ∀ z →
  cont (nxt (x ∷ Q ++ x' ∷ R)) x x' z ≡ nxt R (nxt Q z)
cont-nxt x x' Q R u z =
  trans (sc-cong (λ y → sc-cong (nxt-split2 x x' Q R u) x y) x' z)
    (trans (sc-cong (λ y → trans (sc-comp-right (nxt (x ∷ R)) (nxt (x' ∷ Q)) (nxt-inj (x' ∷ Q) (Sep.uQ s)) x
                                   (nxt-miss (x' ∷ Q) x xn) y)
                                 (nxt-cut [] x R (Sep.uR s) (nxt (x' ∷ Q) y))) x' z)
      (trans (sc-comp-left (nxt R) (nxt (x' ∷ Q)) (nxt-inj R (tailU (Sep.uR s))) x' (nxt-miss R x' x'R) z)
             (cong (nxt R) (nxt-cut [] x' Q (Sep.uQ s) z))))
  where
    s = sep x x' Q R u
    tailU : ∀ {a L} → Unique (a ∷ L) → Unique L
    tailU (_ ∷ v) = v
    xn : x ∉ (x' ∷ Q)
    xn (here e)  = Sep.a≢b s e
    xn (there h) = Sep.aQ s h
    x'R : x' ∉ R
    x'R = Sep.bR s

private
  open Sol (++-commutativeMonoid {A = Fin N}) using (solve; _⊕_; _⊜_)

  perm : ∀ (A : List (Fin N)) y B C y′ D →
    (A ++ y ∷ B) ++ (C ++ y′ ∷ D) ↭ y′ ∷ (B ++ A) ++ y ∷ (D ++ C)
  perm A y B C y′ D = solve 6 (λ a p b c q d → (a ⊕ p ⊕ b) ⊕ (c ⊕ q ⊕ d) ⊜ q ⊕ (b ⊕ a) ⊕ (p ⊕ (d ⊕ c))) ↭-refl A (y ∷ []) B C (y′ ∷ []) D

  tailU : ∀ {a : Fin N} {L} → Unique (a ∷ L) → Unique L
  tailU (_ ∷ v) = v

-- A second contraction merges the two vertices again.
cont2-nxt : ∀ x A y B x′ C y′ D → Unique (x ∷ (A ++ y ∷ B) ++ x′ ∷ (C ++ y′ ∷ D)) → ∀ z →
  cont (cont (nxt (x ∷ (A ++ y ∷ B) ++ x′ ∷ (C ++ y′ ∷ D))) x x′) y y′ z ≡ nxt (C ++ B ++ A ++ D) z
cont2-nxt x A y B x′ C y′ D u z =
  trans (sc-cong (λ v → sc-cong ρ-eq y v) y′ z)
    (trans (sc-cong (nxt-cut (y′ ∷ B ++ A) y (D ++ C) u″) y′ z)
      (trans (nxt-cut [] y′ ((B ++ A) ++ (D ++ C)) u₃ z)
        (trans (cong (λ L → nxt L z) eq) (nxt-rot (B ++ A ++ D) C u₄ z))))
  where
    Q = A ++ y ∷ B
    R = C ++ y′ ∷ D
    s = sep x x′ Q R u
    u₁ : Unique (Q ++ R)
    u₁ = uniq-del Q x′ R (tailU u)
    u″ : Unique (y′ ∷ (B ++ A) ++ y ∷ (D ++ C))
    u″ = uniq-↭ (perm A y B C y′ D) u₁
    s″ = sep y′ y (B ++ A) (D ++ C) u″
    u₃ : Unique (y′ ∷ (B ++ A) ++ (D ++ C))
    u₃ = uniq-del (y′ ∷ B ++ A) y (D ++ C) u″
    eq : (B ++ A) ++ (D ++ C) ≡ (B ++ A ++ D) ++ C
    eq = trans (++-assoc B A (D ++ C)) (sym (trans (++-assoc B (A ++ D) C) (cong (B ++_) (++-assoc A D C))))
    u₄ : Unique ((B ++ A ++ D) ++ C)
    u₄ = subst Unique eq (tailU u₃)
    yy′ : y ≡ y′ → ⊥
    yy′ e = Sep.a≢b s″ (sym e)
    rotR : ∀ v → nxt R v ≡ nxt (y′ ∷ D ++ C) v
    rotR v = sym (nxt-rot (y′ ∷ D) C (Sep.uR s″) v)
    rotQ : ∀ v → nxt Q v ≡ nxt (y ∷ B ++ A) v
    rotQ v = sym (nxt-rot (y ∷ B) A (Sep.uQ s″) v)
    ρ-eq : ∀ v → cont (nxt (x ∷ Q ++ x′ ∷ R)) x x′ (tr y y′ v) ≡ nxt (y′ ∷ (B ++ A) ++ y ∷ (D ++ C)) v
    ρ-eq v = trans (cont-nxt x x′ Q R u (tr y y′ v))
      (trans (rotR _) (trans (cong (nxt (y′ ∷ D ++ C)) (trans (rotQ _) (cong (nxt (y ∷ B ++ A)) (tr-sym y y′ v yy′))))
        (trans (sym (nxt-split2 y′ y (B ++ A) (D ++ C) u″ (tr y′ y v)))
               (cong (nxt (y′ ∷ (B ++ A) ++ y ∷ (D ++ C))) (tr-inv y′ y (λ e → yy′ (sym e)) v)))))
