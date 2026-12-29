{-# OPTIONS --safe --without-K #-}
-- Exact change of V + F − E when an edge {d, e = α d} is deleted from a rotation system (padded model).
--
-- With the padded counts of `Combinatorics.DartDeletion` (V' = cycles of the deleted rotation, F' = cycles of the
-- deleted face permutation) and E = E' + 1 edges before deletion:
--   * `delete-merge-euler`: if d and e lie on different faces,  V' + F' + E ≡ V + F + E' + 4,
--     that is, V + F − E is unchanged (the real counts are V, F − 1, E − 1);
--   * `delete-split-euler`: if d and e lie on one face,         V' + F' + E ≡ V + F + E' + 6,
--     that is, V + F − E grows by 2 (the real counts are V, F + 1, E − 1: the edge is a bridge or the genus drops).
-- `delete-planar`: deleting a face of length one (σ d = e = α d, so φ d = d) is the merge case.
-- This is the planar step of word reduction: an adjacent pair d (fl d) in a one-vertex word is such an edge.
--
-- Reference: Mohar, Thomassen, Graphs on Surfaces, §3.2.
module Combinatorics.DeletionEuler where

open import Data.Nat.Base using (ℕ; zero; suc; _+_)
open import Data.Empty using (⊥)
import Data.Nat.Properties as ℕP
open import Data.Nat.Tactic.RingSolver using (solve-∀)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (_,_)
open import Function.Definitions using (Injective)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; cong; sym; cong₂)
open import Combinatorics.Orbit
open import Combinatorics.OrbitCount using (module Count)
open Count using (cycles)
open import Combinatorics.Shortcut
open import Combinatorics.ShortcutCycles
open import Combinatorics.TranspositionCycles
open import Combinatorics.DartDeletion

private
  variable n : ℕ


r1 : ∀ v f e' → v + 2 + (f + 1) + suc e' ≡ v + f + e' + 4
r1 = solve-∀

r2 : ∀ v f e' → v + 2 + (f + 3) + suc e' ≡ v + f + e' + 6
r2 = solve-∀

module _ (σ α : Fin n → Fin n) (inj : Injective _≡_ _≡_ σ) (inv : ∀ x → α (α x) ≡ x)
         (d e : Fin n) (de : d ≡ e → ⊥) (αd : α d ≡ e)
         (n1 : σ d ≡ d → ⊥) (n2 : sc σ d e ≡ e → ⊥)
         (n3 : sc (λ y → α (σ (tr d e y))) e d ≡ d → ⊥) where

  private
    φ : Fin n → Fin n
    φ y = α (σ y)
    ainj : Injective _≡_ _≡_ α
    ainj p = trans (sym (inv _)) (trans (cong α p) (inv _))
    φinj : Injective _≡_ _≡_ φ
    φinj p = inj (ainj p)
    nfe : φ d ≡ e → ⊥
    nfe p = n1 (FaceDelete.α-e σ α inj inv d e de αd (σ d) p)
    Fm : Fin n → Fin n
    Fm y = tr d e (α (sc (sc σ d) e y))
    fm : cycles Fm ≡ cycles (face-delete φ d e)
    fm = cycles-cong (FaceDelete.main σ α inj inv d e de αd)

  delete-merge-euler : (Reach φ d e → ⊥) → ∀ E' →
    cycles (sc (sc σ d) e) + cycles Fm + suc E' ≡ cycles σ + cycles φ + E' + 4
  delete-merge-euler nr E' =
    trans (cong₂ (λ a b → a + b + suc E') (vertices-delete σ inj d e n1 n2) fm)
      (arith (cycles σ) (cycles φ) E' (cycles (face-delete φ d e)) (faces-delete-merge φ φinj d e de nr nfe n3))
    where
      arith : ∀ v f e' f' → f' + 1 ≡ f + 2 → v + 2 + f' + suc e' ≡ v + f + e' + 4
      arith v f e' f' h with ℕP.+-cancelʳ-≡ 1 f' (f + 1) (trans h (sym (ℕP.+-assoc f 1 1)))
      ... | refl = r1 v f e'

  delete-split-euler : Reach φ d e → ∀ E' →
    cycles (sc (sc σ d) e) + cycles Fm + suc E' ≡ cycles σ + cycles φ + E' + 6
  delete-split-euler r E' =
    trans (cong₂ (λ a b → a + b + suc E') (vertices-delete σ inj d e n1 n2) fm)
      (arith (cycles σ) (cycles φ) E' (cycles (face-delete φ d e)) (faces-delete-split φ φinj d e de r nfe n3))
    where
      arith : ∀ v f e' f' → f' ≡ f + 3 → v + 2 + f' + suc e' ≡ v + f + e' + 6
      arith v f e' .(f + 3) refl = r2 v f e'

  -- A face of length one (φ d = d) is a merge.
  delete-planar : φ d ≡ d → ∀ E' →
    cycles (sc (sc σ d) e) + cycles Fm + suc E' ≡ cycles σ + cycles φ + E' + 4
  delete-planar fix = delete-merge-euler nr
    where
      fixed : ∀ k → iter k φ d ≡ d
      fixed zero = refl
      fixed (suc k) = trans (cong φ (fixed k)) fix
      nr : Reach φ d e → ⊥
      nr (k , p) = de (trans (sym (fixed k)) p)
