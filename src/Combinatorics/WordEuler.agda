{-# OPTIONS --safe --without-K #-}
-- Euler genus formula for matched words (padded model).
--
-- Let w be a matched word (`Closed`) of distinct darts in `Fin N` with a trace `Reduces n w` of n crossing steps,
-- and let φ_w = alp w ∘ nxt w be its face permutation (`Combinatorics.WordFaces`).  Then
--     2 · cycles φ_w + length w + 4 n = 2 N + ε w,      ε [] = 0, ε (_ ∷ _) = 2.
-- In real counts (one vertex, length w / 2 edges, F = cycles φ_w − (N − length w) faces) this is the Euler formula
-- 2 − 2n = 1 − length w / 2 + F: each crossing step lowers the genus by exactly one, and each adjacent pair
-- is a planar step.  The proof is by induction on the trace:
--   * adjacent step: `Combinatorics.WordAdjacent.faces-adjacent`, one more face;
--   * crossing step: `Combinatorics.WordCross.faces-cross`, four more faces after a rotation of the prefix
--     (`Combinatorics.WordKit.nxt-rot`), and `Combinatorics.WordCross.Torus.faces-torus` for x y x⁻¹ y⁻¹.
-- Reference for the formula: Mohar, Thomassen, Graphs on Surfaces, Thm 3.2.4 (Euler's formula with genus).
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)

module Combinatorics.WordEuler {N : ℕ} (fl : Fin N → Fin N) (fl-inv : ∀ d → fl (fl d) ≡ d) (fl-free : ∀ d → fl d ≢ d) where

open import Data.Nat.Base using (zero; suc; _+_; _*_)
open import Data.Nat.Tactic.RingSolver using (solve-∀)
import Data.Nat.Properties as ℕP
open import Data.Fin.Properties using (_≟_)
open import Data.List.Base using (List; []; _∷_; _++_; length)
open import Data.List.Properties using (++-assoc; ++-conicalˡ; ++-conicalʳ)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.DecPropositional (_≟_ {N}) using (_∈?_)
open import Data.List.Relation.Binary.Permutation.Propositional using (_↭_; ↭-trans; ↭-sym; ↭-reflexive)
open import Data.List.Relation.Binary.Permutation.Propositional.Properties using (++-comm; ∈-resp-↭; ↭-length)
open import Data.Product.Base using (_,_; _×_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List.Relation.Unary.Unique.Propositional using (Unique)
open import Relation.Nullary using (Dec)
open import Relation.Nullary using (yes; no)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong; cong₂)
open import Combinatorics.ShortcutCycles using (cycles-cong)
open import Combinatorics.OrbitCount using (module Count)
open Count using (cycles)
open import Combinatorics.WordRotation {Fin N} _≟_ using (nxt)
open import Combinatorics.WordKit {N} using (nxt-rot)
open import Combinatorics.MatchedReduction {Fin N} _≟_ fl fl-inv fl-free
open import Combinatorics.WordFaces fl fl-inv fl-free
open import Combinatorics.WordCross fl fl-inv fl-free
open import Combinatorics.WordAdjacent fl fl-inv fl-free

ε : List (Fin N) → ℕ
ε [] = 0
ε (_ ∷ _) = 2

ε-ne : ∀ {L : List (Fin N)} → (L ≡ [] → ⊥) → ε L ≡ 2
ε-ne {[]} ne = ⊥-elim (ne refl)
ε-ne {_ ∷ _} ne = refl

ε-ins : ∀ (P : List (Fin N)) a L → ε (P ++ a ∷ L) ≡ 2
ε-ins [] a L = refl
ε-ins (_ ∷ P) a L = refl

ε-len : ∀ {L L′ : List (Fin N)} → length L ≡ length L′ → ε L ≡ ε L′
ε-len {[]} {[]} _ = refl
ε-len {_ ∷ _} {_ ∷ _} _ = refl

nilDec : ∀ (L : List (Fin N)) → (L ≡ [] → ⊥) ⊎ L ≡ []
nilDec [] = inj₂ refl
nilDec (_ ∷ _) = inj₁ (λ ())

-- The face permutation does not depend on the cyclic position of the first letter.
alp-↭ : ∀ {w w′ : List (Fin N)} → w ↭ w′ → ∀ z → alp w z ≡ alp w′ z
alp-↭ {w} {w′} p z = go (z ∈? w)
  where
    go : Dec (z ∈ w) → alp w z ≡ alp w′ z
    go (yes h) = trans (alp-in h) (sym (alp-in (∈-resp-↭ p h)))
    go (no n) = trans (alp-out n) (sym (alp-out (λ h → n (∈-resp-↭ (↭-sym p) h))))

φ-rot : ∀ (P Z : List (Fin N)) → Unique (P ++ Z) → ∀ z → φ (P ++ Z) z ≡ φ (Z ++ P) z
φ-rot P Z u z = trans (alp-↭ (++-comm P Z) (nxt (P ++ Z) z)) (cong (alp (Z ++ P)) (nxt-rot P Z u z))

faces-rot : ∀ (P Z : List (Fin N)) → Unique (P ++ Z) → cycles (φ (P ++ Z)) ≡ cycles (φ (Z ++ P))
faces-rot P Z u = cycles-cong (φ-rot P Z u)

private
  ar-nil : ∀ m → 2 * m + 0 + 4 * 0 ≡ 2 * m + 0
  ar-nil = solve-∀
  ar-adj : ∀ f l n → 2 * f + suc (suc l) + 4 * n ≡ 2 * (f + 1) + l + 4 * n
  ar-adj = solve-∀
  ar-pair : ∀ f n → 2 * f + 2 + 4 * n ≡ (2 * f + 0 + 4 * n) + 2
  ar-pair = solve-∀
  ar-cross : ∀ f l n → 2 * f + suc (suc (suc (suc l))) + 4 * suc n ≡ 2 * (f + 4) + l + 4 * n
  ar-cross = solve-∀
  ar-torus : ∀ f n → 2 * f + 4 + 4 * suc n ≡ (2 * (f + 3) + 0 + 4 * n) + 2
  ar-torus = solve-∀

-- A word d d⁻¹ alone, or after a planar step: nothing is left.
adj-nil : ∀ {n} {A C : List (Fin N)} → A ≡ [] → C ≡ [] → ∀ d → (cw : Closed (A ++ d ∷ fl d ∷ C)) →
  2 * cycles (φ (A ++ C)) + length (A ++ C) + 4 * n ≡ 2 * N + ε (A ++ C) →
  2 * cycles (φ (A ++ d ∷ fl d ∷ C)) + length (A ++ d ∷ fl d ∷ C) + 4 * n ≡ 2 * N + ε (A ++ d ∷ fl d ∷ C)
adj-nil {n} refl refl d cw ih =
  trans (cong (λ f → 2 * f + 2 + 4 * n) faces-pair)
    (trans (ar-pair (cycles (φ [])) n) (cong (_+ 2) (trans ih (ℕP.+-identityʳ _))))
  where open Pair d cw

eq-ZP : ∀ (P A B C E : List (Fin N)) x y →
  (x ∷ A ++ y ∷ B ++ fl x ∷ C ++ fl y ∷ E) ++ P ≡ W x A y B C (E ++ P)
eq-ZP P A B C E x y =
  cong (x ∷_) (trans (++-assoc A (y ∷ B ++ fl x ∷ C ++ fl y ∷ E) P)
    (trans (cong (λ T → A ++ y ∷ T) (trans (++-assoc B (fl x ∷ C ++ fl y ∷ E) P)
              (cong (B ++_) (cong (fl x ∷_) (++-assoc C (fl y ∷ E) P)))))
      (sym (++-assoc A (y ∷ B) (fl x ∷ C ++ fl y ∷ (E ++ P))))))

eq-VP : ∀ (P A B C E : List (Fin N)) → (C ++ B ++ A ++ E) ++ P ≡ V A B C (E ++ P)
eq-VP P A B C E = trans (++-assoc C (B ++ A ++ E) P)
  (cong (C ++_) (trans (++-assoc B (A ++ E) P) (cong (B ++_) (++-assoc A E P))))

torus-case : ∀ {n} {P A B C E : List (Fin N)} → P ≡ [] → A ≡ [] → B ≡ [] → C ≡ [] → E ≡ [] → ∀ x y →
  (cw : Closed (P ++ x ∷ A ++ y ∷ B ++ fl x ∷ C ++ fl y ∷ E)) →
  2 * cycles (φ (P ++ C ++ B ++ A ++ E)) + length (P ++ C ++ B ++ A ++ E) + 4 * n ≡ 2 * N + ε (P ++ C ++ B ++ A ++ E) →
  2 * cycles (φ (P ++ x ∷ A ++ y ∷ B ++ fl x ∷ C ++ fl y ∷ E)) + length (P ++ x ∷ A ++ y ∷ B ++ fl x ∷ C ++ fl y ∷ E) + 4 * suc n
    ≡ 2 * N + ε (P ++ x ∷ A ++ y ∷ B ++ fl x ∷ C ++ fl y ∷ E)
torus-case {n} refl refl refl refl refl x y cw ih =
  trans (ar-torus (cycles (φ W₀)) n)
    (trans (cong (λ f → 2 * f + 0 + 4 * n + 2) faces-torus)
      (cong (_+ 2) (trans ih (ℕP.+-identityʳ _))))
  where open Torus x y cw

faces-trace : ∀ {n w} → Reduces n w → Closed w → 2 * cycles (φ w) + length w + 4 * n ≡ 2 * N + ε w
faces-trace nil _ = trans (cong (λ c → 2 * c + 0 + 4 * 0) faces-nil) (ar-nil N)
faces-trace {n} (adj {A = A} {C = C} d r) cw = go (nilDec (A ++ C))
  where
    open Adj A d C cw using (p; cw′; faces-adjacent)
    ih = faces-trace r cw′
    go : (A ++ C ≡ [] → ⊥) ⊎ A ++ C ≡ [] →
         2 * cycles (φ (A ++ d ∷ fl d ∷ C)) + length (A ++ d ∷ fl d ∷ C) + 4 * n ≡ 2 * N + ε (A ++ d ∷ fl d ∷ C)
    go (inj₁ ne) =
      trans (cong (λ l → 2 * cycles (φ (A ++ d ∷ fl d ∷ C)) + l + 4 * n) (↭-length p))
        (trans (ar-adj (cycles (φ (A ++ d ∷ fl d ∷ C))) (length (A ++ C)) n)
          (trans (cong (λ f → 2 * f + length (A ++ C) + 4 * n) (sym (faces-adjacent ne)))
            (trans (trans ih (cong (2 * N +_) (ε-ne ne))) (cong (2 * N +_) (sym (ε-ins A d _))))))
    go (inj₂ e) = adj-nil {n} {A} {C} (++-conicalˡ A C e) (++-conicalʳ A C e) d cw ih
faces-trace {suc n} (cross P x y A B C E r) cw = go (nilDec (V A B C (E ++ P)))
  where
    Z : List (Fin N)
    Z = x ∷ A ++ y ∷ B ++ fl x ∷ C ++ fl y ∷ E
    w w′ : List (Fin N)
    w = P ++ Z
    w′ = P ++ C ++ B ++ A ++ E
    ps = step-ds (cross-step P x y A B C E refl refl)
    perm : w ↭ proj₁ ps ++ w′
    perm = proj₁ (proj₂ ps)
    cw′ : Closed w′
    cw′ = closed-rest cw perm (proj₁ (proj₂ (proj₂ ps)))
    ih = faces-trace r cw′
    cwr : Closed (W x A y B C (E ++ P))
    cwr = closed-rest {ds = []} cw (↭-trans (++-comm P Z) (↭-reflexive (eq-ZP P A B C E x y))) (λ ())
    Fw : cycles (φ w) ≡ cycles (φ (W x A y B C (E ++ P)))
    Fw = trans (faces-rot P Z (Closed.uniq cw)) (cong (λ L → cycles (φ L)) (eq-ZP P A B C E x y))
    Fw′ : cycles (φ w′) ≡ cycles (φ (V A B C (E ++ P)))
    Fw′ = trans (faces-rot P (C ++ B ++ A ++ E) (Closed.uniq cw′)) (cong (λ L → cycles (φ L)) (eq-VP P A B C E))
    perm′ : w′ ↭ V A B C (E ++ P)
    perm′ = ↭-trans (++-comm P (C ++ B ++ A ++ E)) (↭-reflexive (eq-VP P A B C E))
    go : (V A B C (E ++ P) ≡ [] → ⊥) ⊎ V A B C (E ++ P) ≡ [] →
         2 * cycles (φ w) + length w + 4 * suc n ≡ 2 * N + ε w
    go (inj₁ ne) =
      trans (cong (λ l → 2 * cycles (φ w) + l + 4 * suc n) (↭-length perm))
        (trans (ar-cross (cycles (φ w)) (length w′) n)
          (trans (cong (λ f → 2 * f + length w′ + 4 * n) (sym hF))
            (trans ih (cong (2 * N +_) (trans (trans (ε-len (↭-length perm′)) (ε-ne ne)) (sym (ε-ins P x _)))))))
      where
        hF : cycles (φ w′) ≡ cycles (φ w) + 4
        hF = trans Fw′ (trans (Cross.faces-cross x A y B C (E ++ P) cwr ne) (cong (_+ 4) (sym Fw)))
    go (inj₂ e) = torus-case {n} P0 A0 B0 C0 E0 x y cw ih
      where
        C0 = ++-conicalˡ C _ e
        e1 = ++-conicalʳ C _ e
        B0 = ++-conicalˡ B _ e1
        e2 = ++-conicalʳ B _ e1
        A0 = ++-conicalˡ A _ e2
        e3 = ++-conicalʳ A _ e2
        E0 = ++-conicalˡ E P e3
        P0 = ++-conicalʳ E P e3
