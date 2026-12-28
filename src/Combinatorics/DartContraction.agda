{-# OPTIONS --safe --without-K #-}
-- Cycle counts when an edge {d, e = α d} of a rotation system is contracted.
--
-- Padded model, as in `Combinatorics.DartDeletion`: the darts d and e stay in `Fin n` as fixed points.
-- Contraction merges the two vertices and then removes the darts:
--   σ' = sc (sc (σ ∘ tr d e) d) e,    α' = tr d e ∘ α,    φ' = α' ∘ σ' = sc (sc (α ∘ σ) d) e   (`FaceContract.main`).
-- The face permutation after contraction is the old one with d and e cut out; the vertex permutation σ ∘ tr d e has
-- one cycle fewer than σ when d and e lie on different vertices (`cycles-tr-merge-right`).
--
-- Results, for injective σ, an involution α with α d = e and d ≠ e, and darts that are not alone in their cycle:
--   * `vertices-contract`: if d and e are on different vertices, V' = V + 1 (padded), i.e. one vertex fewer in real counts.
--   * `faces-contract`: F' = F + 2 (padded), i.e. the number of faces is unchanged.
--   * `contract-euler`: E + 2 ≤ V + F + 2γ implies (E − 1) + 2 ≤ (V' − 2) + (F' − 2) + 2γ.
-- Reference: Mohar, Thomassen, Graphs on Surfaces, §3.2 (contracting a non-loop edge).
module Combinatorics.DartContraction where

open import Data.Nat.Base using (ℕ; _+_; _≤_; _*_)
import Data.Nat.Properties as ℕP
open import Data.Nat.Tactic.RingSolver using (solve-∀)
open import Data.Empty using (⊥)
open import Data.Fin.Base using (Fin)
import Data.Fin.Properties as FP
open import Function.Definitions using (Injective)
open import Relation.Nullary using (Dec; yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; cong; sym; subst)
open import Combinatorics.Orbit
open import Combinatorics.OrbitCount using (module Count)
open Count using (cycles)
open import Combinatorics.Shortcut
open import Combinatorics.ShortcutCycles
open import Combinatorics.TranspositionCycles
open import Combinatorics.DartDeletion using (cycles-cut2; module FaceDelete)

private variable n : ℕ

module FaceContract (σ α : Fin n → Fin n) (inj : Injective _≡_ _≡_ σ) (inv : ∀ x → α (α x) ≡ x)
                    (d e : Fin n) (de : d ≡ e → ⊥) (αd : α d ≡ e) where

  open FaceDelete σ α inj inv d e de αd using (ed; αe; α-d; α-e; Tα)

  ρ : Fin n → Fin n
  ρ y = σ (tr d e y)

  φ : Fin n → Fin n
  φ y = α (σ y)

  ρ-o : ∀ y → (y ≡ d → ⊥) → (y ≡ e → ⊥) → ρ y ≡ σ y
  ρ-o y nd ne = cong σ (tr-o d e y nd ne)

  ρ-d : ρ d ≡ σ e
  ρ-d = cong σ (tr-i d e d refl)

  ρ-e : ρ e ≡ σ d
  ρ-e = cong σ (tr-j d e e ed refl)

  Goal : Fin n → Set
  Goal y = tr d e (α (sc (sc ρ d) e y)) ≡ sc (sc φ d) e y

  main-d : Goal d
  main-d = trans (cong (λ t → tr d e (α t)) (trans (sc-miss (sc ρ d) e d de (λ q → de (trans (sym (sc-x ρ d)) q))) (sc-x ρ d)))
             (trans (cong (tr d e) αd) (trans (tr-j d e e ed refl)
               (sym (trans (sc-miss (sc φ d) e d de (λ q → de (trans (sym (sc-x φ d)) q))) (sc-x φ d)))))

  main-e : Goal e
  main-e = trans (cong (λ t → tr d e (α t)) (sc-x (sc ρ d) e))
             (trans (cong (tr d e) αe) (trans (tr-i d e d refl) (sym (sc-x (sc φ d) e))))

  -- sc ρ d e and sc φ d e
  ρ-sc-e-hit : σ d ≡ d → sc ρ d e ≡ σ e
  ρ-sc-e-hit p = trans (sc-hit ρ d e ed (trans ρ-e p)) ρ-d

  ρ-sc-e-miss : (σ d ≡ d → ⊥) → sc ρ d e ≡ σ d
  ρ-sc-e-miss p = trans (sc-miss ρ d e ed (λ q → p (trans (sym ρ-e) q))) ρ-e

  φ-sc-e-hit : α (σ e) ≡ d → sc φ d e ≡ α (σ d)
  φ-sc-e-hit p = sc-hit φ d e ed p

  φ-sc-e-miss : (α (σ e) ≡ d → ⊥) → sc φ d e ≡ α (σ e)
  φ-sc-e-miss p = sc-miss φ d e ed p

  K3 : ∀ y → (y ≡ d → ⊥) → (y ≡ e → ⊥) → (σ y ≡ d → ⊥) → (σ y ≡ e → ⊥) → Goal y
  K3 y nd ne np nq = trans (cong (λ t → tr d e (α t)) lhs) (trans (Tα (σ y) np nq) (sym rhs))
    where
      s1 : sc ρ d y ≡ σ y
      s1 = trans (sc-miss ρ d y nd (λ q → np (trans (sym (ρ-o y nd ne)) q))) (ρ-o y nd ne)
      lhs : sc (sc ρ d) e y ≡ σ y
      lhs = trans (sc-miss (sc ρ d) e y ne (λ q → nq (trans (sym s1) q))) s1
      r1 : sc φ d y ≡ α (σ y)
      r1 = sc-miss φ d y nd (λ q → nq (α-d (σ y) q))
      rhs : sc (sc φ d) e y ≡ α (σ y)
      rhs = trans (sc-miss (sc φ d) e y ne (λ q → np (α-e (σ y) (trans (sym r1) q)))) r1

  K1 : ∀ y → (y ≡ d → ⊥) → (y ≡ e → ⊥) → σ y ≡ d → Dec (σ e ≡ e) → Goal y
  K1 y nd ne p (yes q) = trans (cong (λ t → tr d e (α t)) lhs) (trans (Tα (σ d) nσd nσde) (sym rhs))
    where
      s1 : sc ρ d y ≡ e
      s1 = trans (sc-hit ρ d y nd (trans (ρ-o y nd ne) p)) (trans ρ-d q)
      nσd : σ d ≡ d → ⊥
      nσd z = nd (inj (trans p (sym z)))
      nσde : σ d ≡ e → ⊥
      nσde z = de (inj (trans z (sym q)))
      lhs : sc (sc ρ d) e y ≡ σ d
      lhs = trans (sc-hit (sc ρ d) e y ne s1) (ρ-sc-e-miss nσd)
      r1 : sc φ d y ≡ e
      r1 = trans (sc-miss φ d y nd (λ z → ed (trans (sym (trans (cong α p) αd)) z))) (trans (cong α p) αd)
      rhs : sc (sc φ d) e y ≡ α (σ d)
      rhs = trans (sc-hit (sc φ d) e y ne r1) (φ-sc-e-hit (trans (cong α q) αe))
  K1 y nd ne p (no q) = trans (cong (λ t → tr d e (α t)) lhs) (trans (Tα (σ e) nσd q) (sym rhs))
    where
      s1 : sc ρ d y ≡ σ e
      s1 = trans (sc-hit ρ d y nd (trans (ρ-o y nd ne) p)) ρ-d
      nσd : σ e ≡ d → ⊥
      nσd z = ne (inj (trans p (sym z)))
      lhs : sc (sc ρ d) e y ≡ σ e
      lhs = trans (sc-miss (sc ρ d) e y ne (λ z → q (trans (sym s1) z))) s1
      r1 : sc φ d y ≡ e
      r1 = trans (sc-miss φ d y nd (λ z → ed (trans (sym (trans (cong α p) αd)) z))) (trans (cong α p) αd)
      rhs : sc (sc φ d) e y ≡ α (σ e)
      rhs = trans (sc-hit (sc φ d) e y ne r1) (φ-sc-e-miss (λ z → q (α-d (σ e) z)))

  K2 : ∀ y → (y ≡ d → ⊥) → (y ≡ e → ⊥) → (σ y ≡ d → ⊥) → σ y ≡ e → Dec (σ d ≡ d) → Goal y
  K2 y nd ne np p r' = go r'
    where
      s1 : sc ρ d y ≡ e
      s1 = trans (sc-miss ρ d y nd (λ z → np (trans (sym (ρ-o y nd ne)) z))) (trans (ρ-o y nd ne) p)
      lhs0 : sc (sc ρ d) e y ≡ sc ρ d e
      lhs0 = sc-hit (sc ρ d) e y ne s1
      r1 : sc φ d y ≡ α (σ d)
      r1 = trans (sc-hit φ d y nd (trans (cong α p) αe)) refl
      go : Dec (σ d ≡ d) → Goal y
      go (yes z) = trans (cong (λ t → tr d e (α t)) (trans lhs0 (ρ-sc-e-hit z)))
                     (trans (Tα (σ e) (λ w → de (inj (trans z (sym w)))) (λ w → ne (inj (trans p (sym w)))))
                       (sym (trans (sc-hit (sc φ d) e y ne (trans r1 (trans (cong (λ t → α t) z) αd)))
                                   (φ-sc-e-miss (λ w → ne (inj (trans p (sym (α-d (σ e) w)))))))))
      go (no z) = trans (cong (λ t → tr d e (α t)) (trans lhs0 (ρ-sc-e-miss z)))
                    (trans (Tα (σ d) z (λ w → nd (inj (trans p (sym w)) ) ))
                      (sym (trans (sc-miss (sc φ d) e y ne (λ w → z (α-e (σ d) (trans (sym r1) w)))) r1)))

  main-o : ∀ y → (y ≡ d → ⊥) → (y ≡ e → ⊥) → Goal y
  main-o y nd ne with tc d e (σ y)
  ... | at-i p = K1 y nd ne p (FP._≟_ (σ e) e)
  ... | at-j np q = K2 y nd ne np q (FP._≟_ (σ d) d)
  ... | other np nq = K3 y nd ne np nq

  main : ∀ y → Goal y
  main y with tc d e y
  ... | at-i p = subst Goal (sym p) main-d
  ... | at-j ny p = subst Goal (sym p) main-e
  ... | other ny ne = main-o y ny ne

private
  eq1 : ∀ E → E + 5 ≡ (E + 2) + 3
  eq1 = solve-∀
  eq2 : ∀ a b γ → (a + b + 2 * γ) + 3 ≡ (a + 1) + (b + 2) + 2 * γ
  eq2 = solve-∀
  eq3 : ∀ a → a + 2 ≡ (a + 1) + 1
  eq3 = solve-∀

contract-euler : (σ α : Fin n → Fin n) → Injective _≡_ _≡_ σ → (inv : ∀ x → α (α x) ≡ x)
                 (d e : Fin n) (de : d ≡ e → ⊥) (αd : α d ≡ e) (γ E : ℕ) →
                 (Reach σ d e → ⊥) →
                 (σ e ≡ d → ⊥) → (sc (λ y → σ (tr d e y)) d e ≡ e → ⊥) →
                 (σ d ≡ e → ⊥) → (sc (λ y → α (σ y)) d e ≡ e → ⊥) →
                 E + 2 ≤ cycles σ + cycles (λ y → α (σ y)) + 2 * γ →
                 E + 5 ≤ cycles (sc (sc (λ y → σ (tr d e y)) d) e)
                       + cycles (λ y → tr d e (α (sc (sc (λ y → σ (tr d e y)) d) e y))) + 2 * γ
contract-euler σ α inj inv d e de αd γ E nr n1 n2 n3 n4 h =
  subst (λ c → E + 5 ≤ cycles σ' + c + 2 * γ) (sym (cycles-cong (FaceContract.main σ α inj inv d e de αd)))
    (subst (λ c → E + 5 ≤ c + cycles φ' + 2 * γ) (sym V')
      (subst (λ c → E + 5 ≤ (cycles σ + 1) + c + 2 * γ) (sym F')
        (ℕP.≤-trans (ℕP.≤-reflexive (eq1 E)) (ℕP.≤-trans (ℕP.+-monoˡ-≤ 3 h) (ℕP.≤-reflexive (eq2 (cycles σ) (cycles (λ y → α (σ y))) γ))))))
  where
    ρ φ : Fin _ → Fin _
    ρ y = σ (tr d e y)
    φ y = α (σ y)
    σ' φ' : Fin _ → Fin _
    σ' = sc (sc ρ d) e
    φ' = sc (sc φ d) e
    ainj : Injective _≡_ _≡_ α
    ainj p = trans (sym (inv _)) (trans (cong α p) (inv _))
    φinj : Injective _≡_ _≡_ φ
    φinj p = inj (ainj p)
    ρinj : Injective _≡_ _≡_ ρ
    ρinj p = tr-inj d e de (inj p)
    m : cycles ρ + 1 ≡ cycles σ
    m = cycles-tr-merge-right σ inj d e de nr
    V' : cycles σ' ≡ cycles σ + 1
    V' = ℕP.+-cancelʳ-≡ 1 _ _
           (trans (cong (_+ 1) (cycles-cut2 ρ ρinj d e n1' n2))
             (trans (ℕP.+-assoc (cycles ρ) 2 1)
               (trans (sym (ℕP.+-assoc (cycles ρ) 1 2)) (trans (cong (_+ 2) m) (eq3 (cycles σ))))))
      where n1' : ρ d ≡ d → ⊥
            n1' z = n1 (trans (sym (cong σ (tr-i d e d refl))) z)
    F' : cycles φ' ≡ cycles φ + 2
    F' = cycles-cut2 φ φinj d e n3' n4
      where n3' : φ d ≡ d → ⊥
            n3' z = n3 (FaceDelete.α-d σ α inj inv d e de αd (σ d) z)
