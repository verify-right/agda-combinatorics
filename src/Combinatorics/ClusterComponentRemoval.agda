{-# OPTIONS --safe --without-K #-}
-- Removing a one-vertex, one-loop component from a component-aware padded state.
--
-- Let {d, e = α d} be a loop at a vertex of degree 2: σ d = e and σ e = d. Both darts are φ-fixed (φ = α ∘ σ).
-- Padding d and e (σ' = tr d e ∘ σ, α' = tr d e ∘ α) splits the σ-orbit {d, e} into two fixed points
-- (`cycles-tr-split`) and leaves φ unchanged. So V grows by 1, F by 0 and the padded E by 3, which the
-- Euler inequality E + 2 (c + 1) ≤ V + F + 2γ pays for by lowering c by one (`remove-loop`).
module Combinatorics.ClusterComponentRemoval where

open import Data.Nat.Base as ℕ using (ℕ; _+_; _*_; _≤_)
open import Data.Nat.Tactic.RingSolver using (solve-∀)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (_,_)
open import Function.Definitions using (Injective)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; cong; sym; subst)
open import Relation.Nullary using (yes; no)
import Data.Fin.Properties as FP
import Data.Nat.Properties as ℕP
open import Combinatorics.Orbit
open import Combinatorics.OrbitCount using (module Count)
open Count using (cycles)
open import Combinatorics.ShortcutCycles using (Reach; cycles-cong)
open import Combinatorics.TranspositionCycles
open import Combinatorics.DartDeletion using (module FaceDelete)
open import Combinatorics.ClusterComponents using (StateC)

record LoopComponent {n γ c} (S : StateC n γ c) (d e : Fin n) : Set where
  open StateC S
  field
    d≢e : d ≡ e → ⊥
    αd  : α d ≡ e
    σd  : σ d ≡ e
    σe  : σ e ≡ d

e1 : ∀ E c → (E + 3) + 2 * ℕ.suc c ≡ (E + 2 * ℕ.suc (ℕ.suc c)) + 1
e1 = solve-∀

e2 : ∀ V F γ → (V + F + 2 * γ) + 1 ≡ (V + 1) + F + 2 * γ
e2 = solve-∀

arith : ∀ E V F c γ → E + 2 * ℕ.suc (ℕ.suc c) ≤ V + F + 2 * γ → (E + 3) + 2 * ℕ.suc c ≤ (V + 1) + F + 2 * γ
arith E V F c γ h = ℕP.≤-trans (ℕP.≤-reflexive eq) (ℕP.≤-trans (ℕP.+-monoˡ-≤ 1 h) (ℕP.≤-reflexive eq'))
  where
    eq : (E + 3) + 2 * ℕ.suc c ≡ (E + 2 * ℕ.suc (ℕ.suc c)) + 1
    eq = e1 E c
    eq' : (V + F + 2 * γ) + 1 ≡ (V + 1) + F + 2 * γ
    eq' = e2 V F γ

remove-loop : ∀ {n γ c} (S : StateC n γ (ℕ.suc c)) (d e : Fin n) → LoopComponent S d e → StateC n γ c
remove-loop {n} {γ} {c} S d e L = record
  { σ = σ' ; α = α' ; E = E + 3 ; σ-inj = σ'-inj ; α-inv = α'-inv
  ; euler = subst (λ x → (E + 3) + 2 * ℕ.suc c ≤ x + cycles (λ y → α' (σ' y)) + 2 * γ) (sym V')
      (subst (λ x → (E + 3) + 2 * ℕ.suc c ≤ (cycles σ + 1) + x + 2 * γ) (sym F')
        (arith E (cycles σ) (cycles (λ y → α (σ y))) c γ euler))
  }
  where
    open StateC S
    open LoopComponent L
    open FaceDelete σ α σ-inj α-inv d e d≢e αd using (αe; α-d; α-e; Tα)
    σ' α' : Fin n → Fin n
    σ' y = tr d e (σ y)
    α' y = tr d e (α y)
    σ'-inj : Injective _≡_ _≡_ σ'
    σ'-inj p = σ-inj (tr-inj d e d≢e p)
    a'd : α' d ≡ d
    a'd = trans (cong (tr d e) αd) (tr-j d e e (λ q → d≢e (sym q)) refl)
    a'e : α' e ≡ e
    a'e = trans (cong (tr d e) αe) (tr-i d e d refl)
    α'-inv : ∀ x → α' (α' x) ≡ x
    α'-inv x with x FP.≟ d
    ... | yes px = trans (cong α' (trans (cong α' px) a'd)) (trans a'd (sym px))
    ... | no nd with x FP.≟ e
    ... | yes px = trans (cong α' (trans (cong α' px) a'e)) (trans a'e (sym px))
    ... | no ne = trans (cong α' (Tα x nd ne)) (trans (cong (tr d e) (α-inv x)) (tr-o d e x nd ne))
    V' : cycles σ' ≡ cycles σ + 1
    V' = cycles-tr-split σ σ-inj d e d≢e (1 , σd)
    -- σ y avoids {d, e} unless y ∈ {d, e}
    σ-d : ∀ y → σ y ≡ d → y ≡ e
    σ-d y p = σ-inj (trans p (sym σe))
    σ-e : ∀ y → σ y ≡ e → y ≡ d
    σ-e y p = σ-inj (trans p (sym σd))
    s'd : σ' d ≡ d
    s'd = trans (cong (tr d e) σd) (tr-j d e e (λ q → d≢e (sym q)) refl)
    s'e : σ' e ≡ e
    s'e = trans (cong (tr d e) σe) (tr-i d e d refl)
    φd : α' (σ' d) ≡ α (σ d)
    φd = trans (cong α' s'd) (trans a'd (sym (trans (cong α σd) αe)))
    φe : α' (σ' e) ≡ α (σ e)
    φe = trans (cong α' s'e) (trans a'e (sym (trans (cong α σe) αd)))
    φo : ∀ y → (y ≡ d → ⊥) → (y ≡ e → ⊥) → α' (σ' y) ≡ α (σ y)
    φo y nd ne = trans (cong α' (tr-o d e (σ y) nsd nse)) (Tα (σ y) nsd nse)
      where
        nsd : σ y ≡ d → ⊥
        nsd p = ne (σ-d y p)
        nse : σ y ≡ e → ⊥
        nse p = nd (σ-e y p)
    φ≡ : ∀ y → α' (σ' y) ≡ α (σ y)
    φ≡ y with y FP.≟ d
    ... | yes px = trans (cong (λ t → α' (σ' t)) px) (trans φd (cong (λ t → α (σ t)) (sym px)))
    ... | no nd with y FP.≟ e
    ... | yes px = trans (cong (λ t → α' (σ' t)) px) (trans φe (cong (λ t → α (σ t)) (sym px)))
    ... | no ne = φo y nd ne
    F' : cycles (λ y → α' (σ' y)) ≡ cycles (λ y → α (σ y))
    F' = cycles-cong φ≡
