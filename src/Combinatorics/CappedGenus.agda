{-# OPTIONS --safe --without-K #-}

-- Euler genus along a contraction to traced loop words.
--
-- `Contracts Ls Ms` preserves Euler's formula (`CappedSteps.euler-contracts`), and a trace
-- `Traced Ms n` is Euler's formula for `Ms` with genus `n` and one component per word
-- (`CappedLoops.euler-traced`).  The component count in this development is the length of
-- that loop-only list, not a reachability predicate.  The two equations
--     Euler Ls γ (length Ms)    and    Euler Ls n (length Ms)
-- therefore give `n ≡ γ` (`handles-genus`), by cancelling the common terms and the factor 4.
-- The index `n` of `Traced` is the sum of the `Reduces` counts of the surviving words.
--
-- Not `CardLe.Genus`.  The carriers do not match, so no `Genus` record is built.
-- `CardLe nN _≟E_` takes darts `Dart = E × Bool` with partner `fl (e , b) = (e , not b)`,
-- a family `M : Fin nN → List Dart` and a boundary `out : List Dart`.  Its field `genus`
-- asks for `Decomposes G {Fin nN} (λ v → wordG G f (M v)) γ (allFin nN) (wordG G f out)`
-- at every `Group 0ℓ 0ℓ`.  A capped system is a `List (List (Fin N))` with an arbitrary
-- fixed-point-free `fl : Fin N → Fin N`.  Missing translation, and nothing else:
--     toDart : Fin N → E × Bool
--     toDart-fl : ∀ d → toDart (fl d) ≡ CardLe.fl (toDart d)
--     toM : (Ls : Sys) → Fin (length Ls) → List (E × Bool)
--     toM-word : ∀ Ls i → toM Ls i ≡ map toDart (lookup Ls i)
--     toOut : List (Fin N) → List (E × Bool)
--     toOut-word : ∀ out → toOut out ≡ map toDart out
-- with `E` and `_≟E_` part of the bridge (`CardLe` needs decidable equality on `E`).
-- `wordG` is the same left fold as `CappedOrigin.ev`.  `uniq` and `leg` are
-- `CappedSystem.Valid.uniq` and `Ordinary.leg-out` of the cap; `decomposes-assemble`
-- consumes a `Prod` and an `Hs`.

open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)

module Combinatorics.CappedGenus {N : ℕ} (fl : Fin N → Fin N) (fl-inv : ∀ d → fl (fl d) ≡ d)
  (fl-free : ∀ d → fl d ≢ d) where

open import Data.Nat.Base using (_+_; _*_; nonZero)
open import Data.Nat.Properties using (+-cancelˡ-≡; *-cancelˡ-≡)
open import Data.List.Base using (concat; length)
open import Data.List.Relation.Unary.Unique.Propositional using (Unique)
open import Relation.Binary.PropositionalEquality using (sym; trans)
open import Combinatorics.OrbitCount using (module Count)
open Count using (cycles)
open import Combinatorics.CappedSystem fl fl-inv fl-free using (Valid; module Valid; Euler; φS; emp; darts)
open import Combinatorics.CappedSteps fl fl-inv fl-free using (Contracts; valid-contracts; euler-contracts)
open import Combinatorics.CappedLoops fl fl-inv fl-free using (Traced; euler-traced)

-- the traced loop words have Euler genus n and one component each; the certificate carries it back
euler-loops : ∀ {Ls Ms n} → Contracts Ls Ms → Valid Ls → Traced Ms n → Euler Ls n (length Ms)
euler-loops {Ls} {Ms} {n} cs V t =
  euler-contracts {Ls} {Ms} {n} {length Ms} cs V (euler-traced {Ms} {n} t u)
  where
  u : Unique (concat Ms)
  u = Valid.uniq (valid-contracts {Ls} {Ms} cs V)

-- same component count: the two genus parameters are equal
genus-sum : ∀ {Ls γ n c} → Euler Ls γ c → Euler Ls n c → γ ≡ n
genus-sum {Ls} {γ} {n} eγ en = *-cancelˡ-≡ γ n 4 step
  where
  base : ℕ
  base = 2 * length Ls + 2 * (cycles (φS Ls) + emp Ls) + length (darts Ls)
  step : 4 * γ ≡ 4 * n
  step = +-cancelˡ-≡ base (4 * γ) (4 * n) (trans eγ (sym en))

-- the handle counts of the surviving words sum to the Euler genus
handles-genus : ∀ {Ls Ms γ n} → Contracts Ls Ms → Valid Ls → Traced Ms n →
                Euler Ls γ (length Ms) → n ≡ γ
handles-genus {Ls} {Ms} {γ} {n} cs V t e =
  sym (genus-sum {Ls} {γ} {n} {length Ms} e (euler-loops {Ls} {Ms} {n} cs V t))
