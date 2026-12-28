{-# OPTIONS --safe --without-K #-}
-- Rotation systems (combinatorial maps) and their Euler characteristic.
--
-- A rotation system on n darts is a pair of permutations (σ, α) of Fin n, where α is a fixed-point-free
-- involution (it pairs the two darts of an edge) and σ rotates the darts around a vertex. The faces are the
-- orbits of φ = σ ∘ α. The number of cycles of a permutation π is the number of darts x that are least in
-- their orbit, that is toℕ x ≤ toℕ (πᵏ x) for all k < n. This is decidable and needs no quotient types.
--
-- Euler characteristic: χ = V − E + F with V = cycles σ, E = n / 2 and F = cycles φ. It is stated as
-- V + F = E + χ in ℕ where subtraction is avoided. A connected map of genus g has χ = 2 − 2g.
--
-- Reference: Mohar, Thomassen, Graphs on Surfaces, Johns Hopkins 2001, §3.1 and §3.2;
-- Lando, Zvonkin, Graphs on Surfaces and Their Applications, Springer 2004, §1.3.
module Combinatorics.RotationSystem where

open import Data.Nat.Base using (ℕ; zero; suc; _≤_; _+_)
open import Data.Nat.Properties using (_≤?_)
open import Data.Fin.Base using (Fin; toℕ)
open import Data.Vec.Base using (Vec; allFin; foldr)
open import Data.Bool.Base using (Bool; true; false; _∧_)
open import Relation.Nullary.Decidable using (does)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans)
open import Function.Base using (_∘_; id)

private variable n : ℕ

iter : {A : Set} → ℕ → (A → A) → A → A
iter zero    f = id
iter (suc k) f = f ∘ iter k f

-- x is least in its π-orbit, tested on the first n iterates.
least : (π : Fin n → Fin n) → Fin n → Bool
least {n} π x = go n
  where
    go : ℕ → Bool
    go zero    = true
    go (suc k) = does (toℕ x ≤? toℕ (iter k π x)) ∧ go k

bit : Bool → ℕ
bit true  = 1
bit false = 0

-- Number of cycles of π.
cycles : (π : Fin n → Fin n) → ℕ
cycles π = foldr _ (λ x acc → bit (least π x) + acc) 0 (allFin _)

-- Rotation system on n darts: an involution α without fixed points and a permutation σ.
record Rotation (n : ℕ) : Set where
  field
    σ α : Fin n → Fin n

-- Face permutation φ = σ ∘ α.
φ : Rotation n → Fin n → Fin n
φ r = Rotation.σ r ∘ Rotation.α r

-- V + F, to be compared with n/2 + χ.
vertices+faces : Rotation n → ℕ
vertices+faces r = cycles (Rotation.σ r) + cycles (φ r)

-- Example: one edge (n = 2), α swaps the darts, σ = id. Two vertices, one face: V + F = 3 = E + 2 (a sphere).
open import Data.Fin.Base using () renaming (zero to fz; suc to fs)

private
  swap : Fin 2 → Fin 2
  swap fz = fs fz
  swap (fs fz) = fz

  oneEdge : Rotation 2
  oneEdge = record { σ = id ; α = swap }

  oneEdge-sphere : vertices+faces oneEdge ≡ 3
  oneEdge-sphere = refl

-- Edge bound from the Euler characteristic.
-- Let a connected map have V vertices, E edges and F faces, V − E + F = 2 − 2γ (stated without subtraction), and
-- let every face have at least three darts, so 3F ≤ 2E. Then E + 6 ≤ 3(V + 2γ).
-- Reference: Mohar, Thomassen, Graphs on Surfaces, Prop. 4.2.1 (edge bound by Euler's formula).
module EdgeBound where
  open import Data.Nat.Base using (_*_)
  open import Data.Nat.Base using (_*_)
  import Data.Nat.Properties as ℕP
  import Data.Nat.Solver as NS
  open import Relation.Binary.PropositionalEquality using (cong; sym; subst)
  open NS.+-*-Solver

  edge-bound : ∀ V E F γ → V + F + 2 * γ ≡ E + 2 → 3 * F ≤ 2 * E → E + 6 ≤ 3 * (V + 2 * γ)
  edge-bound V E F γ eq h = ℕP.+-cancelʳ-≤ (3 * F) (E + 6) (3 * (V + 2 * γ)) step
    where
      total : 3 * (V + 2 * γ) + 3 * F ≡ 3 * E + 6
      total = trans (solve 3 (λ v f g → con 3 :* (v :+ con 2 :* g) :+ con 3 :* f := con 3 :* (v :+ f :+ con 2 :* g)) refl V F γ)
                    (trans (cong (3 *_) eq) (solve 1 (λ e → con 3 :* (e :+ con 2) := con 3 :* e :+ con 6) refl E))
      step : (E + 6) + 3 * F ≤ 3 * (V + 2 * γ) + 3 * F
      step = subst ((E + 6) + 3 * F ≤_) (sym total)
               (sub2 h)
        where
          sub2 : 3 * F ≤ 2 * E → (E + 6) + 3 * F ≤ 3 * E + 6
          sub2 h' = ℕP.≤-trans (ℕP.+-monoʳ-≤ (E + 6) h') (ℕP.≤-reflexive (solve 1 (λ e → (e :+ con 6) :+ con 2 :* e := con 3 :* e :+ con 6) refl E))

-- Faces given by their lengths. If a map has F faces of lengths ℓ₁ … ℓ_F, each at least three, and its darts
-- are the union of the faces, then 3F ≤ Σ ℓᵢ = 2E. This avoids counting orbits of φ: a map is presented by its
-- face cycles, and the Euler relation is the definition of its genus.
module FaceLengths where
  open import Data.Vec.Base using (Vec; []; _∷_; sum)
  open import Data.Vec.Relation.Unary.All using (All; []; _∷_)
  open import Data.Nat.Base using (_*_)
  import Data.Nat.Properties as ℕP
  open import Relation.Binary.PropositionalEquality using (sym; subst)

  three-F≤sum : ∀ {F} (ℓ : Vec ℕ F) → All (3 ≤_) ℓ → 3 * F ≤ sum ℓ
  three-F≤sum []        []         = ℕP.≤-refl
  three-F≤sum {suc F} (l ∷ ls) (h ∷ hs) =
    subst (_≤ sum (l ∷ ls)) (sym (ℕP.*-suc 3 F)) (ℕP.+-mono-≤ h (three-F≤sum ls hs))

  -- Edge bound for a map with prescribed face lengths.
  edge-bound-faces : ∀ {F} (ℓ : Vec ℕ F) → All (3 ≤_) ℓ → ∀ V E γ →
                     sum ℓ ≡ 2 * E → V + F + 2 * γ ≡ E + 2 → E + 6 ≤ 3 * (V + 2 * γ)
  edge-bound-faces ℓ big V E γ tot eul =
    EdgeBound.edge-bound V E _ γ eul (ℕP.≤-trans (three-F≤sum ℓ big) (ℕP.≤-reflexive tot))

-- Ordered adjacent pairs. A simple map has 2E ordered adjacent pairs of vertices. From E + 6 ≤ 3(V + 2γ) one gets
-- 2E ≤ 12 (V + γ), the form used to divide maps of small genus into bounded clusters (abc-lean
-- `IsMapOfGenus.card_le`, which proves it for maps given by rotation systems on a free group).
module PairBound where
  open import Data.Nat.Base using (_*_)
  import Data.Nat.Properties as ℕP
  import Data.Nat.Solver as NS
  open NS.+-*-Solver

  pair-bound : ∀ V E γ → E + 6 ≤ 3 * (V + 2 * γ) → 2 * E ≤ 12 * (V + γ)
  pair-bound V E γ h = ℕP.≤-trans step1 (ℕP.≤-trans (ℕP.≤-reflexive eq1) step2)
    where
      step1 : 2 * E ≤ 2 * (3 * (V + 2 * γ))
      step1 = ℕP.*-monoʳ-≤ 2 (ℕP.≤-trans (ℕP.m≤m+n E 6) h)
      eq1 : 2 * (3 * (V + 2 * γ)) ≡ 6 * V + 12 * γ
      eq1 = solve 2 (λ v g → con 2 :* (con 3 :* (v :+ con 2 :* g)) := con 6 :* v :+ con 12 :* g) refl V γ
      step2 : 6 * V + 12 * γ ≤ 12 * (V + γ)
      step2 = ℕP.≤-trans (ℕP.+-monoˡ-≤ (12 * γ) (ℕP.*-monoˡ-≤ V (ℕP.m≤n+m 6 6)))
                (ℕP.≤-reflexive (solve 2 (λ v g → con 12 :* v :+ con 12 :* g := con 12 :* (v :+ g)) refl V γ))
