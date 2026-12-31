{-# OPTIONS --safe --without-K #-}

-- The finite port budget of PlaneNet.DiscModel.read_patchValue_eq,
-- and the cost inequality in PlaneNet.eventually_reducesVertices_mul.
-- The separator is computed for each disc. Sum over copies before
-- taking the integer quotient. No assertion about dyadic rewrites.
-- https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/AbcAndZeta/NonTreeFunctional/VertexReduction/Main.lean

module Combinatorics.PatchBudget where

open import Data.Nat.Base using (ℕ; _+_; _*_; _^_; _/_; _≤_; NonZero)
open import Data.Nat.Properties using (≤-refl; ≤-trans; ≤-reflexive; +-mono-≤; *-monoʳ-≤;
  *-monoˡ-≤; *-cancelˡ-≤; *-comm; *-distribˡ-+; +-identityʳ; m^n≢0)
open import Data.Nat.DivMod using (m/n*n≤m; m*n/n≡m; /-monoˡ-≤; +-distrib-/-∣ʳ)
open import Data.Nat.Divisibility.Core using (divides-refl)
open import Data.Nat.Solver using (module +-*-Solver)
open +-*-Solver using (solve; _:*_; _:+_; _:=_; con)
open import Data.Fin.Base using (Fin)
open import Data.List.Base using (List; length)
open import Data.List.Relation.Unary.Unique.Propositional using (Unique)
open import Relation.Binary using (DecidableEquality)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; cong₂; trans; sym)
open import Combinatorics.FinSum using (Σ; Σ-+; Σ-*; Σ-mono)
import Combinatorics.CardLe
import Combinatorics.GenusSeparator

module Budget (G : ℕ) .{{nz : NonZero G}} where
  cap : ℕ → ℕ → ℕ
  cap V L = (8 * V) / G + L

  cap-le : ∀ V L → G * cap V L ≤ 8 * V + G * L
  cap-le V L = ≤-trans (≤-reflexive (*-distribˡ-+ G ((8 * V) / G) L))
    (+-mono-≤ (≤-trans (≤-reflexive (*-comm G ((8 * V) / G))) (m/n*n≤m (8 * V) G)) ≤-refl)

  fits : ∀ p V L → G * p ≤ 8 * V + G * L → p ≤ cap V L
  fits p V L h = ≤-trans (≤-reflexive (sym (m*n/n≡m p G))) (≤-trans
    (/-monoˡ-≤ G (≤-trans (≤-reflexive (*-comm p G)) (≤-trans h
      (≤-reflexive (cong (8 * V +_) (*-comm G L))))))
    (≤-reflexive (trans (+-distrib-/-∣ʳ (8 * V) (divides-refl L))
      (cong ((8 * V) / G +_) (m*n/n≡m L G)))))

  batch : ∀ {k} (p v l : Fin k → ℕ) V L →
          (∀ i → G * p i ≤ 8 * v i + G * l i) →
          Σ k v ≤ V → Σ k l ≤ L → Σ k p ≤ cap V L
  batch p v l V L h vertices legs = fits _ V L
    (≤-trans (≤-reflexive (sym (Σ-* G p))) (≤-trans (Σ-mono h)
      (≤-trans (≤-reflexive (trans (Σ-+ (λ i → 8 * v i) (λ i → G * l i))
        (cong₂ _+_ (Σ-* 8 v) (Σ-* G l))))
        (+-mono-≤ (*-monoʳ-≤ 8 vertices) (*-monoʳ-≤ G legs)))))

  -- Four times the requested cost is bounded by the full scaled
  -- budget plus three copies of that budget. The scale need only
  -- satisfy 104 g ≤ G for this part of the argument.
  shrink : ∀ M n g V → 104 * g ≤ G →
    2 * M * (n * (g * V)) + 3 * (M * (G * n)) * cap (g * V) (V / 4) ≤ M * (G * n) * V
  shrink M n g V gain = ≤-trans (≤-reflexive (factor M n g V G p))
    (≤-trans (*-monoʳ-≤ (M * n) small) (≤-reflexive (finish M n G V)))
    where
    p = cap (g * V) (V / 4)
    factor : ∀ a b c d e f → 2 * a * (b * (c * d)) + 3 * (a * (e * b)) * f ≡
      a * b * (2 * (c * d) + 3 * (e * f))
    factor = solve 6 (λ a b c d e f → con 2 :* a :* (b :* (c :* d)) :+ con 3 :* (a :* (e :* b)) :* f :=
      a :* b :* (con 2 :* (c :* d) :+ con 3 :* (e :* f))) refl
    finish : ∀ a b c d → a * b * (c * d) ≡ a * (c * b) * d
    finish = solve 4 (λ a b c d → a :* b :* (c :* d) := a :* (c :* b) :* d) refl
    expand : ∀ a b c d → 4 * (2 * (a * b) + 3 * (8 * (a * b) + c * d)) ≡
      104 * a * b + 3 * (c * (d * 4))
    expand = solve 4 (λ a b c d → con 4 :* (con 2 :* (a :* b) :+ con 3 :* (con 8 :* (a :* b) :+ c :* d)) :=
      con 104 :* a :* b :+ con 3 :* (c :* (d :* con 4))) refl
    small : 2 * (g * V) + 3 * (G * p) ≤ G * V
    small = *-cancelˡ-≤ 4 (≤-trans (*-monoʳ-≤ 4
      (+-mono-≤ (≤-refl {x = 2 * (g * V)}) (*-monoʳ-≤ 3 (cap-le (g * V) (V / 4)))))
      (≤-trans (≤-reflexive (expand g V G (V / 4)))
        (+-mono-≤ (*-monoˡ-≤ V gain) (*-monoʳ-≤ 3 (*-monoʳ-≤ G (m/n*n≤m V 4))))))

-- A batch may have different numbers of sites and different dart
-- alphabets. The maps must be planar for the genus contribution to vanish.
module Discs {k : ℕ} (r : ℕ) (v : Fin k → ℕ)
  (E : Fin k → Set) (dec : ∀ i → DecidableEquality (E i))
  (M : ∀ i → Fin (v i) → List (Combinatorics.CardLe.Dart (v i) (dec i)))
  (boundary : ∀ i → List (Combinatorics.CardLe.Dart (v i) (dec i)))
  (u : ∀ i j → Unique (M i j))
  (disc : ∀ i → Combinatorics.CardLe.Genus (v i) (dec i) (M i) (boundary i) 0)
  (deg : ∀ i j → length (M i j) ≤ 4) where
  private
    G = 2 ^ r
    module D (i : Fin k) = Combinatorics.GenusSeparator.Divide (v i) (dec i) (u i) (disc i) G
    module B = Budget G {{m^n≢0 2 r}}

  ports legs : Fin k → ℕ
  ports i = Σ (v i) (λ j → length (D.Patches.ordered i (192 * r) j))
  legs i = D.legs i

  fits : ∀ V L → Σ k v ≤ V → Σ k legs ≤ L → Σ k ports ≤ B.cap V L
  fits V L = B.batch ports v legs V L individual
    where
    individual : ∀ i → G * ports i ≤ 8 * v i + G * legs i
    individual i = ≤-trans (≤-reflexive (cong (G *_) (D.Patches.total i (192 * r))))
      (≤-trans (D.Small.ports-le i (deg i) r refl) (≤-reflexive (+-identityʳ _)))
