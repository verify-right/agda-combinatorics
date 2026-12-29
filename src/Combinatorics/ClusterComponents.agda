{-# OPTIONS --safe --without-K #-}
-- Component-aware padded states: E + 2 (c + 1) <= V + F + 2 gamma.
--
-- The slack c counts components beyond the first that the Euler bound may account for.  Contraction and
-- deletion keep c (`contract-euler`, `delete-euler` applied to E + 2c).  Removing a whole component lowers c;
-- see `Combinatorics.ClusterComponentRemoval`.
module Combinatorics.ClusterComponents where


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
open import Combinatorics.DartDeletion using (module FaceDelete; delete-euler)
open import Combinatorics.DartContraction using (contract-euler)

record StateC (n γ c : ℕ) : Set where
  field
    σ α   : Fin n → Fin n
    E     : ℕ
    σ-inj : Injective _≡_ _≡_ σ
    α-inv : ∀ x → α (α x) ≡ x
    euler : E + 2 * ℕ.suc c ≤ cycles σ + cycles (λ y → α (σ y)) + 2 * γ

shift : ∀ E c → E + 2 * ℕ.suc c ≡ (E + 2 * c) + 2
shift = solve-∀

shift3 : ∀ E c → (E + 3) + 2 * ℕ.suc c ≡ (E + 2 * c) + 5
shift3 = solve-∀

-- An edge {d, e} of a state that can be contracted: the hypotheses of `contract-euler`.
record ContractibleC {n γ c} (S : StateC n γ c) (d e : Fin n) : Set where
  open StateC S
  field
    d≢e : d ≡ e → ⊥
    αd  : α d ≡ e
    nr  : Reach σ d e → ⊥
    c1  : σ e ≡ d → ⊥
    c2  : sc (λ y → σ (tr d e y)) d e ≡ e → ⊥
    c3  : σ d ≡ e → ⊥
    c4  : sc (λ y → α (σ y)) d e ≡ e → ⊥

contract-stateC : ∀ {n γ c} (S : StateC n γ c) (d e : Fin n) → ContractibleC S d e → StateC n γ c
contract-stateC {n} {γ} {c} S d e C = record
  { σ = σ'
  ; α = α'
  ; E = E + 3
  ; σ-inj = σ'-inj
  ; α-inv = α'-inv
  ; euler = ℕP.≤-trans (ℕP.≤-reflexive (shift3 E c))
      (contract-euler σ α σ-inj α-inv d e d≢e αd γ (E + 2 * c) nr c1 c2 c3 c4
        (ℕP.≤-trans (ℕP.≤-reflexive (sym (shift E c))) euler))
  }
  where
    open StateC S
    open ContractibleC C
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

-- An edge {d, e} of a state that can be deleted: the hypotheses of `delete-euler`.
record DeletableC {n γ c} (S : StateC n γ c) (d e : Fin n) : Set where
  open StateC S
  field
    d≢e : d ≡ e → ⊥
    αd  : α d ≡ e
    n1  : σ d ≡ d → ⊥
    n2  : sc σ d e ≡ e → ⊥
    n3  : sc (λ y → α (σ (tr d e y))) e d ≡ d → ⊥

delete-stateC : ∀ {n γ c} (S : StateC n γ c) (d e : Fin n) → DeletableC S d e → StateC n γ c
delete-stateC {n} {γ} {c} S d e C = record
  { σ = σ'
  ; α = α'
  ; E = E + 3
  ; σ-inj = σ'-inj
  ; α-inv = α'-inv
  ; euler = ℕP.≤-trans (ℕP.≤-reflexive (shift3 E c))
      (delete-euler σ α σ-inj α-inv d e d≢e αd γ (E + 2 * c) n1 n2 n3
        (ℕP.≤-trans (ℕP.≤-reflexive (sym (shift E c))) euler))
  }
  where
    open StateC S
    open DeletableC C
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


-- Contractions and deletions along lists of edges, as in `Combinatorics.ClusterContract` and `Combinatorics.ClusterDelete`.
DeletionsC : ∀ {n γ c} → StateC n γ c → List (Fin n × Fin n) → Set
DeletionsC S []             = ⊤
DeletionsC S ((d , e) ∷ ds) = Σ (DeletableC S d e) λ C → DeletionsC (delete-stateC S d e C) ds

delete-allC : ∀ {n γ c} (S : StateC n γ c) (ds : List (Fin n × Fin n)) → DeletionsC S ds → StateC n γ c
delete-allC S []             _        = S
delete-allC S ((d , e) ∷ ds) (C , cs) = delete-allC (delete-stateC S d e C) ds cs
