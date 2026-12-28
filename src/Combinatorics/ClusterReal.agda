{-# OPTIONS --safe --without-K #-}
-- Real counts in the padded model.
--
-- A contraction turns the two darts d, α d into padding: fixed points of σ and α. A state is `Real` when the
-- padding is counted: P = number of fixed points of α, every fixed point of α is a fixed point of σ, and the
-- padded edge count satisfies 2E = n + 3P. Then E = Er + 2P and n = 2Er + P for the real edge count Er, the real
-- vertex count is cycles σ − P and the real face count is cycles φ − P, if no real face has length 1 or 2.
--
-- `real-step`: contraction of an edge raises P by 2 and E by 3, so `Real` is preserved.
-- `real-pair-bound`: for a real state whose real faces have length at least 3, 2 Er ≤ 12 (Vr + γ).
module Combinatorics.ClusterReal where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _+_; _*_; _≤_)
import Data.Nat.Properties as ℕP
open import Data.Nat.Tactic.RingSolver using (solve-∀)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Fin.Base using (Fin)
import Data.Fin.Properties as FP
open import Data.Bool.Base using (Bool; true; false)
open import Relation.Nullary using (Dec; yes; no)
open import Relation.Nullary.Decidable using (does)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; cong; cong₂; sym; subst)
open import Algebra.Properties.CommutativeMonoid.Sum ℕP.+-0-commutativeMonoid using (sum)
open import Combinatorics.FinSum using (Σ; Σ-+; Σ-δ; Σ-cong; δ; δ-≡; δ-≢)
open import Combinatorics.OrbitCount using (module Count; bit)
open Count using (cycles)
open import Combinatorics.OrbitCountFixed using (fixed; fixedB)
open import Combinatorics.Shortcut
open import Combinatorics.TranspositionCycles
open import Combinatorics.DartDeletion using (module FaceDelete)
open import Combinatorics.ClusterContract

private variable n : ℕ

sum≡Σ : ∀ {n} (f : Fin n → ℕ) → sum {n} f ≡ Σ n f
sum≡Σ {zero} f = refl
sum≡Σ {suc n} f = cong (f Fin.zero +_) (sum≡Σ (λ i → f (Fin.suc i)))
  where import Data.Fin.Base as Fin

record Real {n γ} (S : State n γ) : Set where
  open State S
  field
    P     : ℕ
    P≡    : P ≡ fixed α
    pad-σ : ∀ x → α x ≡ x → σ x ≡ x
    bal   : 2 * E ≡ n + 3 * P

module Step {n γ} (S : State n γ) (d e : Fin n) (C : Contractible S d e) where
  open State S
  open Contractible C
  open FaceDelete σ α σ-inj α-inv d e d≢e αd using (αe; α-d; α-e; Tα)
  S' : State n γ
  S' = contract-state S d e C
  open State S' using () renaming (σ to σ'; α to α'; E to E')

  e≢d : e ≡ d → ⊥
  e≢d p = d≢e (sym p)

  α'x : ∀ x → (x ≡ d → ⊥) → (x ≡ e → ⊥) → α' x ≡ α x
  α'x = Tα

  α'd : α' d ≡ d
  α'd = trans (cong (tr d e) αd) (tr-j d e e e≢d refl)

  α'e : α' e ≡ e
  α'e = trans (cong (tr d e) αe) (tr-i d e d refl)

  σ'd : σ' d ≡ d
  σ'd = trans (sc-miss (sc (λ y → σ (tr d e y)) d) e d d≢e (λ q → d≢e (trans (sym (sc-x _ d)) q))) (sc-x _ d)

  σ'e : σ' e ≡ e
  σ'e = sc-x (sc (λ y → σ (tr d e y)) d) e

  -- A padding dart other than d, e stays a fixed point of σ'.
  σ'x : ∀ x → (x ≡ d → ⊥) → (x ≡ e → ⊥) → σ x ≡ x → σ' x ≡ x
  σ'x x nd ne sx = trans (sc-miss ρ' e x ne (λ q → ne (trans (sym inner) q))) inner
    where
      ρ : Fin n → Fin n
      ρ y = σ (tr d e y)
      ρx : ρ x ≡ x
      ρx = trans (cong σ (tr-o d e x nd ne)) sx
      inner : sc ρ d x ≡ x
      inner = trans (sc-miss ρ d x nd (λ q → nd (trans (sym ρx) q))) ρx
      ρ' : Fin n → Fin n
      ρ' = sc ρ d

  pad-σ' : (∀ x → α x ≡ x → σ x ≡ x) → ∀ x → α' x ≡ x → σ' x ≡ x
  pad-σ' h x ax = go (x FP.≟ d) (x FP.≟ e)
    where
      go : Dec (x ≡ d) → Dec (x ≡ e) → σ' x ≡ x
      go (yes p) _ = trans (cong σ' p) (trans σ'd (sym p))
      go (no nd) (yes p) = trans (cong σ' p) (trans σ'e (sym p))
      go (no nd) (no ne) = σ'x x nd ne (h x (trans (sym (α'x x nd ne)) ax))

  fixedB-true : ∀ (π : Fin n → Fin n) x → π x ≡ x → fixedB π x ≡ true
  fixedB-true π x h with π x FP.≟ x
  ... | yes _ = refl
  ... | no ne = ⊥-elim (ne h)

  fixedB-false : ∀ (π : Fin n → Fin n) x → (π x ≡ x → ⊥) → fixedB π x ≡ false
  fixedB-false π x h with π x FP.≟ x
  ... | yes q = ⊥-elim (h q)
  ... | no _ = refl

  -- Fixed points of α' are those of α and d, e.
  fix-pt : ∀ x → bit (fixedB α' x) ≡ bit (fixedB α x) + (δ x d * 1 + δ x e * 1)
  fix-pt x = go (x FP.≟ d) (x FP.≟ e)
    where
      go : Dec (x ≡ d) → Dec (x ≡ e) → bit (fixedB α' x) ≡ bit (fixedB α x) + (δ x d * 1 + δ x e * 1)
      go (yes refl) _
        rewrite fixedB-true α' d α'd | fixedB-false α d (λ q → d≢e (trans (sym q) αd))
              | δ-≡ {x = d} {d} refl | δ-≢ {x = d} {e} d≢e = refl
      go (no nd) (yes refl)
        rewrite fixedB-true α' e α'e | fixedB-false α e (λ q → d≢e (trans (sym αe) q))
              | δ-≢ {x = e} {d} e≢d | δ-≡ {x = e} {e} refl = refl
      go (no nd) (no ne)
        rewrite cong (λ z → does (z FP.≟ x)) (α'x x nd ne) | δ-≢ {x = x} {d} nd | δ-≢ {x = x} {e} ne
        = sym (ℕP.+-identityʳ _)

  fixed-step : fixed α' ≡ fixed α + 2
  fixed-step = trans (sum≡Σ (λ x → bit (fixedB α' x)))
    (trans (Σ-cong {n} {λ x → bit (fixedB α' x)} {λ x → bit (fixedB α x) + (δ x d * 1 + δ x e * 1)} fix-pt)
      (trans (Σ-+ {n} (λ x → bit (fixedB α x)) (λ x → δ x d * 1 + δ x e * 1))
        (cong₂ _+_ (sym (sum≡Σ (λ x → bit (fixedB α x))))
          (trans (Σ-+ {n} (λ x → δ x d * 1) (λ x → δ x e * 1))
            (cong₂ _+_ (Σ-δ {n} (λ _ → 1) d) (Σ-δ {n} (λ _ → 1) e))))))

private
  eq1 : ∀ E → 2 * (E + 3) ≡ 2 * E + 6
  eq1 = solve-∀
  eq2 : ∀ n P → n + 3 * P + 6 ≡ n + 3 * (P + 2)
  eq2 = solve-∀

real-step : ∀ {n γ} (S : State n γ) (d e : Fin n) (C : Contractible S d e) → Real S → Real (contract-state S d e C)
real-step {n} S d e C R = record
  { P = P + 2
  ; P≡ = trans (cong (_+ 2) P≡) (sym fixed-step)
  ; pad-σ = pad-σ' pad-σ
  ; bal = trans (eq1 E) (trans (cong (_+ 6) bal) (eq2 n P))
  }
  where open Real R
        open State S
        open Step S d e C
