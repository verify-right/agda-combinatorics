{-# OPTIONS --safe --without-K #-}
-- Iterated edge contraction in the padded model.
--
-- A state is a rotation system (σ, α) on Fin n with σ injective, α an involution (it may fix the padding darts) and
-- the padded Euler inequality E + 2 ≤ V + F + 2γ (`Combinatorics.DartContraction`). One contraction of an edge
-- {d, α d} gives a state again, with E raised by 3 (two padding vertices and two padding faces, one edge fewer).
-- `contract-state` shows that the invariants survive, so contraction can be iterated along any list of edges
-- (`contract-all`); the side conditions of `contract-euler` are required of each edge at the moment it is contracted.
module Combinatorics.ClusterContract where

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
open import Combinatorics.DartContraction using (contract-euler)

record State (n γ : ℕ) : Set where
  field
    σ α   : Fin n → Fin n
    E     : ℕ
    σ-inj : Injective _≡_ _≡_ σ
    α-inv : ∀ x → α (α x) ≡ x
    euler : E + 2 ≤ cycles σ + cycles (λ y → α (σ y)) + 2 * γ

-- An edge {d, e} of a state that can be contracted: the hypotheses of `contract-euler`.
record Contractible {n γ} (S : State n γ) (d e : Fin n) : Set where
  open State S
  field
    d≢e : d ≡ e → ⊥
    αd  : α d ≡ e
    nr  : Reach σ d e → ⊥
    c1  : σ e ≡ d → ⊥
    c2  : sc (λ y → σ (tr d e y)) d e ≡ e → ⊥
    c3  : σ d ≡ e → ⊥
    c4  : sc (λ y → α (σ y)) d e ≡ e → ⊥

contract-state : ∀ {n γ} (S : State n γ) (d e : Fin n) → Contractible S d e → State n γ
contract-state {n} {γ} S d e C = record
  { σ = σ'
  ; α = α'
  ; E = E + 3
  ; σ-inj = σ'-inj
  ; α-inv = α'-inv
  ; euler = ℕP.≤-trans (ℕP.≤-reflexive (ℕP.+-assoc E 3 2))
      (contract-euler σ α σ-inj α-inv d e d≢e αd γ E nr c1 c2 c3 c4 euler)
  }
  where
    open State S
    open Contractible C
    open FaceDelete σ α σ-inj α-inv d e d≢e αd using (αe; α-d; α-e; Tα)
    σ' : Fin n → Fin n
    σ' = sc (sc (λ y → σ (tr d e y)) d) e
    α' : Fin n → Fin n
    α' y = tr d e (α y)
    σ'-inj : Injective _≡_ _≡_ σ'
    σ'-inj = shortcut-inj _ (shortcut-inj _ (λ p → tr-inj d e d≢e (σ-inj p)) d) e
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

-- A list of edges contracted one after the other; each must be contractible in the state reached so far.
Contractions : ∀ {n γ} → State n γ → List (Fin n × Fin n) → Set
Contractions S []             = ⊤
Contractions S ((d , e) ∷ ds) = Σ (Contractible S d e) λ C → Contractions (contract-state S d e C) ds

contract-all : ∀ {n γ} (S : State n γ) (ds : List (Fin n × Fin n)) → Contractions S ds → State n γ
contract-all S []             _        = S
contract-all S ((d , e) ∷ ds) (C , cs) = contract-all (contract-state S d e C) ds cs

-- Each contraction adds 3 to the padded edge count.
contract-all-E : ∀ {n γ} (S : State n γ) (ds : List (Fin n × Fin n)) (cs : Contractions S ds) →
                 State.E (contract-all S ds cs) ≡ State.E S + 3 * length ds
contract-all-E S []             _        = sym (ℕP.+-identityʳ _)
contract-all-E S ((d , e) ∷ ds) (C , cs) =
  trans (contract-all-E (contract-state S d e C) ds cs) (trans (ℕP.+-assoc (State.E S) 3 _) (cong (State.E S +_) (sym (eq3 (length ds)))))
  where eq3 : ∀ k → 3 * ℕ.suc k ≡ 3 + 3 * k
        eq3 = solve-∀
