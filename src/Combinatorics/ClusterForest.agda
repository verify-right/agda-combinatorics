{-# OPTIONS --safe --without-K #-}
-- When an edge can be contracted.
--
-- The side conditions of `ClusterContract.Contractible` reduce to two: the ends d and e = α d of the edge lie on
-- different vertices (¬ Reach σ d e), and they are not both vertices of degree one (σ d = d and σ e = e would make
-- {d, e} a component, the one-edge map, whose single face has length two).
-- Edges of a spanning tree of a cluster satisfy the first condition when contracted one after the other.
module Combinatorics.ClusterForest where

open import Data.Nat.Base using (ℕ; suc; _+_)
import Data.Nat.Properties as ℕP
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Fin.Base using (Fin)
open import Function.Definitions using (Injective)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; cong; sym)
open import Combinatorics.Orbit using (iter; iter-+; periodic)
open import Combinatorics.Shortcut
open import Combinatorics.ShortcutCycles using (Reach)
open import Combinatorics.TranspositionCycles using (tr; tr-i; tr-j)
open import Combinatorics.ClusterContract

-- If σ e = d then d reaches e: the orbit of e closes.
reach-back : ∀ {n} {σ : Fin n → Fin n} → Injective _≡_ _≡_ σ → ∀ d e → σ e ≡ d → Reach σ d e
reach-back {σ = σ} inj d e h with periodic inj e
... | k , _ , per = k , trans (cong (iter k σ) (sym h)) (trans (sym (iter-+ k 1 σ e)) (trans (cong (λ m → iter m σ e) (ℕP.+-comm k 1)) per))

contractible : ∀ {n γ} (S : State n γ) (d e : Fin n) →
               (d ≡ e → ⊥) → State.α S d ≡ e → (Reach (State.σ S) d e → ⊥) →
               (State.σ S d ≡ d → State.σ S e ≡ e → ⊥) → Contractible S d e
contractible {n} S d e d≢e αd nr nf = record
  { d≢e = d≢e ; αd = αd ; nr = nr
  ; c1 = c1 ; c2 = c2 ; c3 = c3 ; c4 = c4 }
  where
    open State S
    αe : α e ≡ d
    αe = trans (cong α (sym αd)) (α-inv d)
    c1 : σ e ≡ d → ⊥
    c1 h = nr (reach-back σ-inj d e h)
    c3 : σ d ≡ e → ⊥
    c3 h = nr (1 , h)
    ρ : Fin n → Fin n
    ρ y = σ (tr d e y)
    ρe : ρ e ≡ σ d
    ρe = cong σ (tr-j d e e (λ q → d≢e (sym q)) refl)
    ρd : ρ d ≡ σ e
    ρd = cong σ (tr-i d e d refl)
    c2 : sc ρ d e ≡ e → ⊥
    c2 q with classify ρ d e
    ... | self p = d≢e (sym p)
    ... | hit ne h = nf (trans (sym ρe) h) (trans (sym ρd) (trans (sym (sc-hit ρ d e ne h)) q))
    ... | miss ne nh = c3 (trans (sym ρe) (trans (sym (sc-miss ρ d e ne nh)) q))
    c4 : sc (λ y → α (σ y)) d e ≡ e → ⊥
    c4 q with classify (λ y → α (σ y)) d e
    ... | self p = d≢e (sym p)
    ... | hit ne h = nf (trans (sym (α-inv (σ d))) (trans (cong α (trans (sym (sc-hit (λ y → α (σ y)) d e ne h)) q)) αe))
                        (trans (sym (α-inv (σ e))) (trans (cong α h) αd))
    ... | miss ne nh = c1 (trans (sym (α-inv (σ e))) (trans (cong α (trans (sym (sc-miss (λ y → α (σ y)) d e ne nh)) q)) αe))
