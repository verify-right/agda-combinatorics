{-# OPTIONS --safe --without-K #-}
-- The successor map of a word with distinct letters has one cycle on the letters of the word.
--
-- In the padded model every letter of `Fin N` outside the word is a fixed point, so the cycle count is
-- N − length w + 1 (`cycles-nxt`).  The proof cuts letters out one at a time: cutting a letter adds a cycle
-- (`Combinatorics.ShortcutCycles.cycles-shortcut`) and gives the successor map of the shorter word
-- (`Combinatorics.WordCut.nxt-cut`).  The base case is the identity (`cycles-id`).
open import Data.Nat.Base using (ℕ)
module Combinatorics.WordCycles {N : ℕ} where

open import Data.Nat.Base using (zero; suc; _+_)
open import Data.Nat.Tactic.RingSolver using (solve-∀)
import Data.Nat.Properties as ℕP
open import Data.Fin.Base using (Fin; toℕ)
open import Data.Fin.Properties using (_≟_)
open import Data.List.Base using (List; []; _∷_; length)
open import Data.List.Relation.Unary.Unique.Propositional using (Unique)
open import Data.List.Relation.Unary.AllPairs using (_∷_)
import Data.List.Relation.Unary.Any as Any
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong)
open import Relation.Nullary using (Dec; yes; no)
open import Data.Empty using (⊥; ⊥-elim)
open import Combinatorics.Orbit using (iter)
open import Combinatorics.OrbitCount using (module Count)
open Count using (cycles; sum-const1)
open import Combinatorics.Shortcut using (sc)
open import Combinatorics.ShortcutCycles using (bit-yes; sum-cong; cycles-shortcut; cycles-cong)
open import Combinatorics.WordRotation {Fin N} _≟_
open import Combinatorics.WordCut {N}

private
  iter-id : ∀ k (y : Fin N) → iter k (λ z → z) y ≡ y
  iter-id zero    y = refl
  iter-id (suc k) y = iter-id k y

cycles-id : cycles (λ (y : Fin N) → y) ≡ N
cycles-id = trans (sum-cong (λ y → bit-yes y (λ k → ℕP.≤-reflexive (cong toℕ (sym (iter-id k y)))))) (sum-const1 N)

-- nxt of a single letter is the identity.
nxt-single : ∀ a y → nxt (a ∷ []) y ≡ y
nxt-single a y = go (y ≟ a)
  where
    go : Dec (y ≡ a) → nxt (a ∷ []) y ≡ y
    go (yes e) = trans (cong (nxt (a ∷ [])) e) (trans (nxt-split [] a [] (λ ())) (sym e))
    go (no ne) = nxt-miss (a ∷ []) y (λ { (Any.here e) → ne e })

private
  arith : ∀ c l → c + suc (suc l) ≡ (c + 1) + suc l
  arith = solve-∀

cycles-nxt : ∀ a r → Unique (a ∷ r) → cycles (nxt (a ∷ r)) + suc (length r) ≡ N + 1
cycles-nxt a [] u = trans (cong (_+ 1) (trans (cycles-cong (nxt-single a)) cycles-id)) refl
cycles-nxt a (b ∷ r) u@(_ ∷ u′) =
  trans (arith c (length r)) (trans (cong (_+ suc (length r)) (sym step)) (cycles-nxt b r u′))
  where
    c = cycles (nxt (a ∷ b ∷ r))
    inj = nxt-inj (a ∷ b ∷ r) u
    cut : ∀ y → sc (nxt (a ∷ b ∷ r)) a y ≡ nxt (b ∷ r) y
    cut = nxt-cut [] a (b ∷ r) u
    nf : nxt (a ∷ b ∷ r) a ≡ a → ⊥
    nf e = uniq-∉suf a (b ∷ r) u (Any.here (sym (trans (sym (nxt-split [] a (b ∷ r) (λ ()))) e)))
    step : cycles (nxt (b ∷ r)) ≡ c + 1
    step = trans (sym (cycles-cong cut)) (cycles-shortcut (nxt (a ∷ b ∷ r)) inj a nf)
