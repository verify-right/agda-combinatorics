{-# OPTIONS --safe --without-K #-}
-- Cycle counts when the two darts d and e = α d of an edge are deleted from a rotation system.
--
-- Deletion is done in a padded model: the darts stay in `Fin n` and the deleted ones become fixed points.
-- The vertex permutation σ becomes `sc (sc σ d) e` (each dart is cut out of its σ-cycle, `Combinatorics.Shortcut`).
-- The face permutation φ = α ∘ σ becomes `sc (sc (φ ∘ tr d e) e) d`: the transposition exchanges the two face
-- corners at the edge, and cutting out d and e then leaves the faces of the map without the edge.
--
-- Results, for injective σ, φ and d ≠ e, when no deleted dart is alone in its cycle at the moment it is cut:
--   * `vertices-delete`: the padded vertex count grows by 2 (the two deleted darts); the real count is unchanged.
--   * `faces-delete-split`: if d and e lie on one face, the padded face count is F + 3, so the real count is F + 1.
--   * `faces-delete-merge`: otherwise the padded face count is F + 1, so the real count is F − 1.
-- `FaceDelete.main`: the face permutation after deletion equals (tr d e ∘ α) ∘ σ', with σ' the deleted rotation.
-- `delete-euler`: E + 2 ≤ V + F + 2γ implies (E − 1) + 2 ≤ (V' − 2) + (F' − 2) + 2γ, so deleting an edge keeps
-- the Euler inequality for the same γ. The inequality, not equality, covers disconnected results.
--
-- Reference: Mohar, Thomassen, Graphs on Surfaces, §3.2 (deleting an edge changes the number of faces by ±1).
module Combinatorics.DartDeletion where

open import Data.Nat.Base using (ℕ; _+_; _≤_; _*_)
open import Data.Empty using (⊥)
import Data.Nat.Properties as ℕP
open import Data.Fin.Base using (Fin)
open import Function.Definitions using (Injective)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; cong; sym; subst)
open import Combinatorics.Orbit
open import Combinatorics.OrbitCount using (module Count)
open Count using (cycles)
open import Combinatorics.Shortcut
open import Combinatorics.ShortcutCycles
open import Combinatorics.TranspositionCycles

private variable n : ℕ

-- Cutting two points out of one permutation.
cycles-cut2 : (π : Fin n → Fin n) → Injective _≡_ _≡_ π → (x y : Fin n) →
              (π x ≡ x → ⊥) → (sc π x y ≡ y → ⊥) → cycles (sc (sc π x) y) ≡ cycles π + 2
cycles-cut2 π inj x y nx ny =
  trans (cycles-shortcut (sc π x) (shortcut-inj π inj x) y ny)
        (trans (cong (_+ 1) (cycles-shortcut π inj x nx)) (ℕP.+-assoc (cycles π) 1 1))

vertices-delete : (σ : Fin n → Fin n) → Injective _≡_ _≡_ σ → (d e : Fin n) →
                  (σ d ≡ d → ⊥) → (sc σ d e ≡ e → ⊥) → cycles (sc (sc σ d) e) ≡ cycles σ + 2
vertices-delete σ inj d e = cycles-cut2 σ inj d e

-- The face permutation after deletion.
face-delete : (Fin n → Fin n) → Fin n → Fin n → Fin n → Fin n
face-delete φ d e = sc (sc (λ y → φ (tr d e y)) e) d

faces-delete-split : (φ : Fin n → Fin n) → Injective _≡_ _≡_ φ → (d e : Fin n) → (d ≡ e → ⊥) → Reach φ d e →
                     (φ d ≡ e → ⊥) → (sc (λ y → φ (tr d e y)) e d ≡ d → ⊥) →
                     cycles (face-delete φ d e) ≡ cycles φ + 3
faces-delete-split φ inj d e de r nfe nd =
  trans (cycles-cut2 ψ ψinj e d nfe' nd)
        (trans (cong (_+ 2) (cycles-tr-split-right φ inj d e de r)) (ℕP.+-assoc (cycles φ) 1 2))
  where
    ψ : _ → _
    ψ y = φ (tr d e y)
    ψinj : Injective _≡_ _≡_ ψ
    ψinj p = tr-inj d e de (inj p)
    nfe' : ψ e ≡ e → ⊥
    nfe' p = nfe (trans (sym (cong φ (tr-j d e e (λ q → de (sym q)) refl))) p)

faces-delete-merge : (φ : Fin n → Fin n) → Injective _≡_ _≡_ φ → (d e : Fin n) → (d ≡ e → ⊥) → (Reach φ d e → ⊥) →
                     (φ d ≡ e → ⊥) → (sc (λ y → φ (tr d e y)) e d ≡ d → ⊥) →
                     cycles (face-delete φ d e) + 1 ≡ cycles φ + 2
faces-delete-merge φ inj d e de nr nfe nd =
  trans (cong (_+ 1) (cycles-cut2 ψ ψinj e d nfe' nd))
        (trans (ℕP.+-assoc (cycles ψ) 2 1)
          (trans (sym (ℕP.+-assoc (cycles ψ) 1 2)) (cong (_+ 2) m)))
  where
    ψ : _ → _
    ψ y = φ (tr d e y)
    ψinj : Injective _≡_ _≡_ ψ
    ψinj p = tr-inj d e de (inj p)
    nfe' : ψ e ≡ e → ⊥
    nfe' p = nfe (trans (sym (cong φ (tr-j d e e (λ q → de (sym q)) refl))) p)
    m : cycles ψ + 1 ≡ cycles φ
    m = cycles-tr-merge-right φ inj d e de nr

------------------------------------------------------------------------
-- The deleted face permutation is the composite of the deleted involution and the deleted rotation.
--
-- With φ = α ∘ σ, α d = e = α e⁻¹ and α an involution, deleting the edge {d, e} from α and σ separately,
--   α' = tr d e ∘ α   and   σ' = sc (sc σ d) e,
-- gives α' ∘ σ' = `face-delete φ d e`, pointwise.

module FaceDelete (σ α : Fin n → Fin n) (inj : Injective _≡_ _≡_ σ) (inv : ∀ x → α (α x) ≡ x)
                  (d e : Fin n) (de : d ≡ e → ⊥) (αd : α d ≡ e) where

  open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
  open import Data.Empty using (⊥-elim)
  open import Relation.Nullary using (Dec; yes; no)
  import Data.Fin.Properties as FP

  ed : e ≡ d → ⊥
  ed p = de (sym p)

  αe : α e ≡ d
  αe = trans (cong α (sym αd)) (inv d)

  α-d : ∀ x → α x ≡ d → x ≡ e
  α-d x p = trans (sym (inv x)) (trans (cong α p) αd)

  α-e : ∀ x → α x ≡ e → x ≡ d
  α-e x p = trans (sym (inv x)) (trans (cong α p) αe)

  Tα : ∀ x → (x ≡ d → ⊥) → (x ≡ e → ⊥) → tr d e (α x) ≡ α x
  Tα x nd ne = tr-o d e (α x) (λ p → ne (α-d x p)) (λ p → nd (α-e x p))

  ψ : Fin n → Fin n
  ψ y = α (σ (tr d e y))

  ψ-o : ∀ y → (y ≡ d → ⊥) → (y ≡ e → ⊥) → ψ y ≡ α (σ y)
  ψ-o y nd ne = cong (λ t → α (σ t)) (tr-o d e y nd ne)

  ψ-e : ψ e ≡ α (σ d)
  ψ-e = cong (λ t → α (σ t)) (tr-j d e e ed refl)

  ψ-d : ψ d ≡ α (σ e)
  ψ-d = cong (λ t → α (σ t)) (tr-i d e d refl)

  -- sc ψ e d
  scψ-d-hit : α (σ e) ≡ e → sc ψ e d ≡ α (σ d)
  scψ-d-hit p = trans (sc-hit ψ e d de (trans ψ-d p)) ψ-e

  scψ-d-miss : (α (σ e) ≡ e → ⊥) → sc ψ e d ≡ α (σ e)
  scψ-d-miss p = trans (sc-miss ψ e d de (λ q → p (trans (sym ψ-d) q))) ψ-d

  main-d : tr d e (α (sc (sc σ d) e d)) ≡ sc (sc ψ e) d d
  main-d = trans (cong (λ t → tr d e (α t)) (trans (sc-miss (sc σ d) e d de (λ q → de (trans (sym (sc-x σ d)) q))) (sc-x σ d)))
             (trans (cong (tr d e) αd) (trans (tr-j d e e ed refl) (sym (sc-x (sc ψ e) d))))

  main-e : tr d e (α (sc (sc σ d) e e)) ≡ sc (sc ψ e) d e
  main-e = trans (cong (λ t → tr d e (α t)) (sc-x (sc σ d) e))
             (trans (cong (tr d e) αe) (trans (tr-i d e d refl)
               (sym (trans (sc-miss (sc ψ e) d e ed (λ q → ed (trans (sym (sc-x ψ e)) q))) (sc-x ψ e)))))

  -- y outside {d, e}, split on σ y
  Goal : Fin n → Set
  Goal y = tr d e (α (sc (sc σ d) e y)) ≡ sc (sc ψ e) d y

  ψ-ne : ∀ y → (y ≡ d → ⊥) → (y ≡ e → ⊥) → (σ y ≡ d → ⊥) → ψ y ≡ e → ⊥
  ψ-ne y nd ne np r = np (α-e (σ y) (trans (sym (ψ-o y nd ne)) r))

  K3 : ∀ y → (y ≡ d → ⊥) → (y ≡ e → ⊥) → (σ y ≡ d → ⊥) → (σ y ≡ e → ⊥) → Goal y
  K3 y nd ne np nq = trans (cong (λ t → tr d e (α t)) lhs) (trans (Tα (σ y) np nq) (sym rhs))
    where
      s1 : sc σ d y ≡ σ y
      s1 = sc-miss σ d y nd np
      lhs : sc (sc σ d) e y ≡ σ y
      lhs = trans (sc-miss (sc σ d) e y ne (λ q → nq (trans (sym s1) q))) s1
      s2 : sc ψ e y ≡ α (σ y)
      s2 = trans (sc-miss ψ e y ne (ψ-ne y nd ne np)) (ψ-o y nd ne)
      rhs : sc (sc ψ e) d y ≡ α (σ y)
      rhs = trans (sc-miss (sc ψ e) d y nd (λ q → nq (α-d (σ y) (trans (sym s2) q)))) s2

  K1 : ∀ y → (y ≡ d → ⊥) → (y ≡ e → ⊥) → σ y ≡ d → Dec (σ d ≡ e) → Goal y
  K1 y nd ne p (yes q) = trans (cong (λ t → tr d e (α t)) lhs) (trans (Tα (σ e) nσd nσe) (sym rhs))
    where
      s1 : sc σ d y ≡ e
      s1 = trans (sc-hit σ d y nd p) q
      nσe0 : σ e ≡ d → ⊥
      nσe0 r = ne (inj (trans p (sym r)))
      lhs : sc (sc σ d) e y ≡ σ e
      lhs = trans (sc-hit (sc σ d) e y ne s1) (sc-miss σ d e ed nσe0)
      nσd : σ e ≡ d → ⊥
      nσd = nσe0
      nσe : σ e ≡ e → ⊥
      nσe r = de (inj (trans q (sym r)))
      ψy : ψ y ≡ e
      ψy = trans (ψ-o y nd ne) (trans (cong α p) αd)
      t1 : sc ψ e y ≡ d
      t1 = trans (sc-hit ψ e y ne ψy) (trans ψ-e (trans (cong (λ t → α t) q) αe))
      nψd : α (σ e) ≡ e → ⊥
      nψd r = nσe0 (α-e (σ e) r)
      rhs : sc (sc ψ e) d y ≡ α (σ e)
      rhs = trans (sc-hit (sc ψ e) d y nd t1) (scψ-d-miss nψd)
  K1 y nd ne p (no q) = trans (cong (λ t → tr d e (α t)) lhs) (trans (Tα (σ d) nσd q) (sym rhs))
    where
      s1 : sc σ d y ≡ σ d
      s1 = sc-hit σ d y nd p
      lhs : sc (sc σ d) e y ≡ σ d
      lhs = trans (sc-miss (sc σ d) e y ne (λ r → q (trans (sym s1) r))) s1
      nσd : σ d ≡ d → ⊥
      nσd r = nd (inj (trans p (sym r)))
      ψy : ψ y ≡ e
      ψy = trans (ψ-o y nd ne) (trans (cong α p) αd)
      t1 : sc ψ e y ≡ α (σ d)
      t1 = trans (sc-hit ψ e y ne ψy) ψ-e
      rhs : sc (sc ψ e) d y ≡ α (σ d)
      rhs = trans (sc-miss (sc ψ e) d y nd (λ r → q (α-d (σ d) (trans (sym t1) r)))) t1

  K2 : ∀ y → (y ≡ d → ⊥) → (y ≡ e → ⊥) → (σ y ≡ d → ⊥) → σ y ≡ e → Dec (σ e ≡ d) → Goal y
  K2 y nd ne np q r' = go r'
    where
      s1 : sc σ d y ≡ e
      s1 = trans (sc-miss σ d y nd np) q
      lhs0 : sc (sc σ d) e y ≡ sc σ d e
      lhs0 = sc-hit (sc σ d) e y ne s1
      ψy : ψ y ≡ d
      ψy = trans (ψ-o y nd ne) (trans (cong α q) αe)
      t1 : sc ψ e y ≡ d
      t1 = trans (sc-miss ψ e y ne (λ z → de (trans (sym ψy) z))) ψy
      rhs0 : sc (sc ψ e) d y ≡ sc ψ e d
      rhs0 = sc-hit (sc ψ e) d y nd t1
      go : Dec (σ e ≡ d) → Goal y
      go (yes r) = trans (cong (λ t → tr d e (α t)) (trans lhs0 (sc-hit σ d e ed r)))
                     (trans (Tα (σ d) (λ z → ed (inj (trans r (sym z)))) (λ z → nd (sym (inj (trans z (sym q))))))
                       (sym (trans rhs0 (scψ-d-hit (trans (cong α r) αd)))))
      go (no r) = trans (cong (λ t → tr d e (α t)) (trans lhs0 (sc-miss σ d e ed r)))
                    (trans (Tα (σ e) r (λ z → ne (inj (trans q (sym z)))))
                      (sym (trans rhs0 (scψ-d-miss (λ z → r (α-e (σ e) z))))))

  main-o : ∀ y → (y ≡ d → ⊥) → (y ≡ e → ⊥) → Goal y
  main-o y nd ne with tc d e (σ y)
  ... | at-i p = K1 y nd ne p (FP._≟_ (σ d) e)
  ... | at-j np q = K2 y nd ne np q (FP._≟_ (σ e) d)
  ... | other np nq = K3 y nd ne np nq

  main : ∀ y → tr d e (α (sc (sc σ d) e y)) ≡ sc (sc ψ e) d y
  main y with tc d e y
  ... | at-i p = subst (λ t → tr d e (α (sc (sc σ d) e t)) ≡ sc (sc ψ e) d t) (sym p) main-d
  ... | at-j ny p = subst (λ t → tr d e (α (sc (sc σ d) e t)) ≡ sc (sc ψ e) d t) (sym p) main-e
  ... | other ny ne = main-o y ny ne

------------------------------------------------------------------------
-- Deleting an edge keeps the Euler inequality for the same γ.
--
-- Counts are padded: the two deleted darts are fixed points of σ' and φ', hence two extra vertices and two
-- extra faces. With E edges before and E − 1 after, `E + 2 ≤ V + F + 2γ` becomes `(E − 1) + 2 ≤ (V' − 2) + (F' − 2) + 2γ`.

open import Data.Nat.Tactic.RingSolver using (solve-∀)

private
  eq1 : ∀ E → E + 5 ≡ (E + 2) + 3
  eq1 = solve-∀
  eq2 : ∀ a b γ → (a + b + 2 * γ) + 3 ≡ (a + (b + 1) + 2 * γ) + 2
  eq2 = solve-∀
  eq3 : ∀ a f γ → (a + f + 2 * γ) + 2 ≡ (a + 2) + f + 2 * γ
  eq3 = solve-∀

  -- F' ≥ F + 1 for the padded face counts, and V' = V + 2.
  arith : ∀ E a b f γ → E + 2 ≤ a + b + 2 * γ → b + 1 ≤ f → E + 5 ≤ (a + 2) + f + 2 * γ
  arith E a b f γ h g =
    ℕP.≤-trans (ℕP.≤-reflexive (eq1 E))
      (ℕP.≤-trans (ℕP.+-monoˡ-≤ 3 h)
        (ℕP.≤-trans (ℕP.≤-reflexive (eq2 a b γ))
          (ℕP.≤-trans (ℕP.+-monoˡ-≤ 2 (ℕP.+-monoˡ-≤ (2 * γ) (ℕP.+-monoʳ-≤ a g)))
            (ℕP.≤-reflexive (eq3 a f γ)))))

open import Relation.Nullary using (Dec; yes; no)
open import Data.Nat.Base using (s≤s; z≤n)

delete-euler : (σ α : Fin n → Fin n) → Injective _≡_ _≡_ σ → (inv : ∀ x → α (α x) ≡ x) →
               (d e : Fin n) (de : d ≡ e → ⊥) (αd : α d ≡ e) (γ E : ℕ) →
               (σ d ≡ d → ⊥) → (sc σ d e ≡ e → ⊥) →
               (sc (λ y → α (σ (tr d e y))) e d ≡ d → ⊥) →
               E + 2 ≤ cycles σ + cycles (λ y → α (σ y)) + 2 * γ →
               E + 5 ≤ cycles (sc (sc σ d) e) + cycles (λ y → tr d e (α (sc (sc σ d) e y))) + 2 * γ
delete-euler σ α inj inv d e de αd γ E n1 n2 n3 h =
  subst (λ c → E + 5 ≤ c + cycles (λ y → tr d e (α (sc (sc σ d) e y))) + 2 * γ) (sym (vertices-delete σ inj d e n1 n2))
    (subst (λ c → E + 5 ≤ (cycles σ + 2) + c + 2 * γ) (sym (cycles-cong (FaceDelete.main σ α inj inv d e de αd)))
      (arith E (cycles σ) (cycles φ) _ γ h faces))
  where
    φ : _ → _
    φ y = α (σ y)
    ainj : Injective _≡_ _≡_ α
    ainj p = trans (sym (inv _)) (trans (cong α p) (inv _))
    φinj : Injective _≡_ _≡_ φ
    φinj p = inj (ainj p)
    nfe : φ d ≡ e → ⊥
    nfe p = n1 (FaceDelete.α-e σ α inj inv d e de αd (σ d) p)
    faces : cycles φ + 1 ≤ cycles (face-delete φ d e)
    faces = go (reach? φinj e d)
      where
        go : Dec (Reach φ d e) → cycles φ + 1 ≤ cycles (face-delete φ d e)
        go (yes r) = ℕP.≤-trans (ℕP.+-monoʳ-≤ (cycles φ) (s≤s z≤n))
                       (ℕP.≤-reflexive (sym (faces-delete-split φ φinj d e de r nfe n3)))
        go (no nr) = ℕP.≤-reflexive (sym (ℕP.+-cancelʳ-≡ 1 _ _
                       (trans (faces-delete-merge φ φinj d e de nr nfe n3) (sym (ℕP.+-assoc (cycles φ) 1 1)))))
