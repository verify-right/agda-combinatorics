{-# OPTIONS --safe --without-K #-}
-- Deleting a point from a permutation by short-cutting.
--
-- For π : Fin n → Fin n and a point x, `shortcut π x` sends x to itself and every y with π y = x to π x;
-- all other points keep their image. On a cycle (… → y → x → z → …) it removes x and leaves a fixed point at x,
-- so the cycles of `shortcut π x` are those of π with x taken out of its cycle, plus the cycle {x}.
-- Result (`shortcut-inj`): `shortcut π x` is injective when π is.
module Combinatorics.Shortcut where

open import Data.Nat.Base using (ℕ)
open import Data.Empty using (⊥)
open import Data.Fin.Base using (Fin)
open import Data.Fin.Properties using (_≟_)
open import Data.Empty using (⊥-elim)
open import Function.Definitions using (Injective)
open import Relation.Nullary using (Dec; yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong)

private variable n : ℕ

-- Decision on the two tests, as a function of their outcomes.
sc : {n : ℕ} → (Fin n → Fin n) → Fin n → Fin n → Fin n
sc π x y = go (y ≟ x) (π y ≟ x)
  where
    go : Dec (y ≡ x) → Dec (π y ≡ x) → Fin _
    go (yes _) _       = x
    go (no _)  (yes _) = π x
    go (no _)  (no _)  = π y

sc-x : (π : Fin n → Fin n) (x : Fin n) → sc π x x ≡ x
sc-x π x with x ≟ x
... | yes _ = refl
... | no ¬e = ⊥-elim (¬e refl)

sc-self : (π : Fin n → Fin n) (x y : Fin n) → y ≡ x → sc π x y ≡ x
sc-self π x y e with y ≟ x
... | yes _ = refl
... | no ¬e = ⊥-elim (¬e e)

sc-hit : (π : Fin n → Fin n) (x y : Fin n) → (y ≡ x → ⊥) → π y ≡ x → sc π x y ≡ π x
sc-hit π x y ne e with y ≟ x
... | yes e' = ⊥-elim (ne e')
... | no _ with π y ≟ x
...   | yes _ = refl
...   | no ¬e = ⊥-elim (¬e e)

sc-miss : (π : Fin n → Fin n) (x y : Fin n) → (y ≡ x → ⊥) → (π y ≡ x → ⊥) → sc π x y ≡ π y
sc-miss π x y ne ne' with y ≟ x
... | yes e' = ⊥-elim (ne e')
... | no _ with π y ≟ x
...   | yes e = ⊥-elim (ne' e)
...   | no _ = refl

data Case (π : Fin n → Fin n) (x y : Fin n) : Set where
  self : y ≡ x → Case π x y
  hit  : (y ≡ x → ⊥) → π y ≡ x → Case π x y
  miss : (y ≡ x → ⊥) → (π y ≡ x → ⊥) → Case π x y

classify : (π : Fin n → Fin n) (x y : Fin n) → Case π x y
classify π x y with y ≟ x
... | yes p = self p
... | no p with π y ≟ x
...   | yes h = hit p h
...   | no h = miss p h

shortcut-inj : (π : Fin n → Fin n) → Injective _≡_ _≡_ π → ∀ (x : Fin n) → Injective _≡_ _≡_ (sc π x)
shortcut-inj π inj x {y} {y'} e = go (classify π x y) (classify π x y')
  where
    go : Case π x y → Case π x y' → y ≡ y'
    go (self p) (self q) = trans p (sym q)
    go (self p) (hit q h) = ⊥-elim (q (inj (trans h (trans (sym (sc-self π x y p)) (trans e (sc-hit π x y' q h))))))
    go (self p) (miss q h) = ⊥-elim (h (sym (trans (sym (sc-self π x y p)) (trans e (sc-miss π x y' q h)))))
    go (hit q h) (self p) = ⊥-elim (q (inj (trans h (sym (trans (sym (sc-hit π x y q h)) (trans e (sc-self π x y' p)))))))
    go (hit q h) (hit q' h') = inj (trans h (sym h'))
    go (hit q h) (miss q' h') = ⊥-elim (q' (sym (inj (trans (sym (sc-hit π x y q h)) (trans e (sc-miss π x y' q' h'))))))
    go (miss q h) (self p) = ⊥-elim (h (trans (sym (sc-miss π x y q h)) (trans e (sc-self π x y' p))))
    go (miss q h) (hit q' h') = ⊥-elim (q (inj (trans (sym (sc-miss π x y q h)) (trans e (sc-hit π x y' q' h')))))
    go (miss q h) (miss q' h') = inj (trans (sym (sc-miss π x y q h)) (trans e (sc-miss π x y' q' h')))
