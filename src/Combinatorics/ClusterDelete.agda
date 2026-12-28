{-# OPTIONS --safe --without-K #-}
-- Iterated edge deletion in the padded model of `Combinatorics.ClusterContract`.
--
-- Deleting an edge {d, α d} turns d and α d into padding: σ' = sc (sc σ d) e, α' = tr d e ∘ α.  `delete-state` shows
-- that the padded Euler inequality survives with E raised by 3 (`delete-euler`), so deletion iterates along a list
-- of edges (`delete-all`); the side conditions of `delete-euler` are required of each edge when it is deleted.
module Combinatorics.ClusterDelete where

open import Data.Nat.Base as ℕ using (ℕ; _+_; _*_; _≤_)
open import Data.Nat.Tactic.RingSolver using (solve-∀)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Fin.Base using (Fin)
open import Data.List.Base using (List; []; _∷_; length)
open import Data.Unit using (⊤; tt)
open import Data.Product.Base using (Σ; _×_; _,_)
open import Function.Definitions using (Injective)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; cong; sym)
open import Combinatorics.Orbit
open import Combinatorics.OrbitCount using (module Count)
open Count using (cycles)
open import Combinatorics.Shortcut
open import Combinatorics.ShortcutCycles using (Reach)
open import Relation.Nullary using (yes; no)
import Data.Fin.Properties as FP
import Data.Nat.Properties as ℕP
open import Combinatorics.TranspositionCycles
open import Combinatorics.DartDeletion using (module FaceDelete)
open import Combinatorics.DartDeletion using (delete-euler)
open import Combinatorics.ClusterContract using (State)

-- An edge {d, e} of a state that can be deleted: the hypotheses of `delete-euler`.
record Deletable {n γ} (S : State n γ) (d e : Fin n) : Set where
  open State S
  field
    d≢e : d ≡ e → ⊥
    αd  : α d ≡ e
    n1  : σ d ≡ d → ⊥
    n2  : sc σ d e ≡ e → ⊥
    n3  : sc (λ y → α (σ (tr d e y))) e d ≡ d → ⊥

delete-state : ∀ {n γ} (S : State n γ) (d e : Fin n) → Deletable S d e → State n γ
delete-state {n} {γ} S d e C = record
  { σ = σ'
  ; α = α'
  ; E = E + 3
  ; σ-inj = σ'-inj
  ; α-inv = α'-inv
  ; euler = ℕP.≤-trans (ℕP.≤-reflexive (ℕP.+-assoc E 3 2))
      (delete-euler σ α σ-inj α-inv d e d≢e αd γ E n1 n2 n3 euler)
  }
  where
    open State S
    open Deletable C
    open FaceDelete σ α σ-inj α-inv d e d≢e αd using (αe; α-d; α-e; Tα)
    σ' : Fin n → Fin n
    σ' = sc (sc σ d) e
    α' : Fin n → Fin n
    α' y = tr d e (α y)
    σ'-inj : Injective _≡_ _≡_ σ'
    σ'-inj = shortcut-inj _ (shortcut-inj _ σ-inj d) e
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

