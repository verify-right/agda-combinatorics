{-# OPTIONS --safe --without-K #-}
-- Capped multi-vertex dart systems (padded model).
--
-- A system is a list of vertex words `Ls` of distinct darts of `Fin N`; the partner `fl` pairs darts of a
-- fixed-point-free involution.  The vertex permutation is the product of the successor maps `nxt L` of the
-- words (disjoint supports), the partner map `alp` is `Combinatorics.WordFaces.alp` of all darts, and
-- φ = alp ∘ σ is the face permutation.  Real counts: V = length Ls, 2E = number of darts,
-- F = cycles φ + (number of empty words) − (N − number of darts); the empty vertices carry one face each.
-- With c components and genus γ, Euler's formula V + F + 2γ = E + 2c reads, without subtraction,
--     2 V + 2 (cycles φ + empties) + darts + 4 γ = 2 N + 4 c           (`Euler`).
--
-- Capping.  Ordinary vertices carry legs `out`: darts of the ordinary words whose partners are in no ordinary
-- word.  The cap is one more vertex with word reverse (map fl out); the capped system is closed under fl
-- (`valid-capped`), and its Euler genus is the genus of the boundary-ordered system.  The cap changes the
-- counts by one vertex and |out| darts (`capped-counts`).
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)

module Combinatorics.CappedSystem {N : ℕ} (fl : Fin N → Fin N) (fl-inv : ∀ d → fl (fl d) ≡ d)
  (fl-free : ∀ d → fl d ≢ d) where

open import Data.Nat.Base using (suc; _+_; _*_)
import Data.Nat.Properties as ℕP
open import Data.Fin.Properties using (_≟_)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List.Base using (List; []; _∷_; _++_; length; map; reverse; concat)
open import Data.List.Properties using (length-++; length-map; length-reverse; ++-assoc; ++-identityʳ; map-++; reverse-++)
open import Data.List.Membership.Propositional using (_∈_; _∉_)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ˡ; ∈-++⁺ʳ; ∈-++⁻; ∈-map⁺; ∈-map⁻)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.List.Relation.Unary.Any.Properties using (reverse⁺; reverse⁻)
open import Data.List.Relation.Unary.Unique.Propositional using (Unique)
open import Data.List.Relation.Unary.Unique.Propositional.Properties using (map⁺; ++⁺)
import Data.List.Relation.Binary.Permutation.Propositional
open import Data.List.Relation.Binary.Permutation.Propositional.Properties using (↭-reverse)
open import Combinatorics.WordKit {N} using (uniq-↭)
import Data.List.Relation.Unary.All as All
import Data.List.Relation.Unary.All.Properties as AllP
open import Data.Product.Base using (_×_; _,_; Σ)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Function.Base using (id; _∘_)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong; cong₂; subst)
open import Combinatorics.OrbitCount using (module Count)
open Count using (cycles)
open import Combinatorics.WordRotation {Fin N} _≟_ using (nxt)
open import Combinatorics.WordFaces fl fl-inv fl-free using (alp; fl-inj)

Sys : Set
Sys = List (List (Fin N))

-- all darts, vertex by vertex
darts : Sys → List (Fin N)
darts = concat

-- vertex permutation: the product of the vertex rotations
σS : Sys → Fin N → Fin N
σS [] z = z
σS (L ∷ Ls) z = nxt L (σS Ls z)

-- face permutation
φS : Sys → Fin N → Fin N
φS Ls z = alp (darts Ls) (σS Ls z)

-- number of empty vertices
emp : Sys → ℕ
emp [] = 0
emp ([] ∷ Ls) = suc (emp Ls)
emp ((_ ∷ _) ∷ Ls) = emp Ls

-- distinct darts, closed under the partner
record Valid (Ls : Sys) : Set where
  field
    uniq : Unique (darts Ls)
    clos : ∀ {d} → d ∈ darts Ls → fl d ∈ darts Ls

-- Euler's formula with genus γ and c components
Euler : Sys → ℕ → ℕ → Set
Euler Ls γ c = 2 * length Ls + 2 * (cycles (φS Ls) + emp Ls) + length (darts Ls) + 4 * γ ≡ 2 * N + 4 * c

------------------------------------------------------------------------
-- The cap

cap : List (Fin N) → List (Fin N)
cap out = reverse (map fl out)

capped : Sys → List (Fin N) → Sys
capped Ls out = Ls ++ cap out ∷ []

-- ordinary vertices with legs `out`
record Ordinary (Ls : Sys) (out : List (Fin N)) : Set where
  field
    uniq   : Unique (darts Ls)
    uniq-o : Unique out
    leg-in : ∀ {d} → d ∈ out → d ∈ darts Ls
    leg-out : ∀ {d} → d ∈ out → fl d ∈ darts Ls → ⊥
    paired : ∀ {d} → d ∈ darts Ls → d ∈ out ⊎ fl d ∈ darts Ls

darts-capped : ∀ Ls out → darts (capped Ls out) ≡ darts Ls ++ cap out
darts-capped [] out = ++-identityʳ (cap out)
darts-capped (L ∷ Ls) out = trans (cong (L ++_) (darts-capped Ls out)) (sym (++-assoc L (darts Ls) (cap out)))

length-darts-++ : ∀ Ls Ms → length (darts (Ls ++ Ms)) ≡ length (darts Ls) + length (darts Ms)
length-darts-++ [] Ms = refl
length-darts-++ (L ∷ Ls) Ms =
  trans (length-++ L {darts (Ls ++ Ms)})
    (trans (cong (length L +_) (length-darts-++ Ls Ms))
      (trans (sym (ℕP.+-assoc (length L) _ _)) (cong (_+ length (darts Ms)) (sym (length-++ L {darts Ls})))))

-- The cap adds one vertex and |out| darts.
capped-counts : ∀ Ls out → length (capped Ls out) ≡ suc (length Ls) × length (darts (capped Ls out)) ≡ length (darts Ls) + length out
capped-counts Ls out = trans (length-++ Ls) (ℕP.+-comm (length Ls) 1)
  , trans (cong length (darts-capped Ls out))
      (trans (length-++ (darts Ls)) (cong (length (darts Ls) +_) (trans (length-reverse (map fl out)) (length-map fl out))))

cap-∈ : ∀ {d out} → d ∈ cap out → fl d ∈ out
cap-∈ {d} {out} h with ∈-map⁻ fl (reverse⁻ h)
... | e , eo , refl = subst′ eo
  where
    subst′ : e ∈ out → fl (fl e) ∈ out
    subst′ q = Relation.Binary.PropositionalEquality.subst (_∈ out) (sym (fl-inv e)) q

∈-cap : ∀ {d out} → d ∈ out → fl d ∈ cap out
∈-cap {d} {out} h = reverse⁺ (∈-map⁺ fl h)

------------------------------------------------------------------------
-- The capped system is valid.

cap-uniq : ∀ {out} → Unique out → Unique (cap out)
cap-uniq {out} u = uniq-↭ (Data.List.Relation.Binary.Permutation.Propositional.↭-sym (↭-reverse (map fl out))) (map⁺ (λ e → fl-inj e) u)

valid-capped : ∀ {Ls out} → Ordinary Ls out → Valid (capped Ls out)
valid-capped {Ls} {out} o = record { uniq = subst Unique (sym (darts-capped Ls out)) u ; clos = c }
  where
    open Ordinary o
    u : Unique (darts Ls ++ cap out)
    u = ++⁺ uniq (cap-uniq uniq-o) (λ (dL , dC) → leg-out (cap-∈ dC) (subst (_∈ darts Ls) (sym (fl-inv _)) dL))
    c : ∀ {d} → d ∈ darts (capped Ls out) → fl d ∈ darts (capped Ls out)
    c {d} h = subst (fl d ∈_) (sym (darts-capped Ls out)) (go (subst (d ∈_) (darts-capped Ls out) h))
      where
        go : d ∈ darts Ls ++ cap out → fl d ∈ darts Ls ++ cap out
        go h′ with ∈-++⁻ (darts Ls) h′
        ... | inj₁ hL with paired hL
        ...   | inj₁ hO = ∈-++⁺ʳ (darts Ls) (∈-cap hO)
        ...   | inj₂ hf = ∈-++⁺ˡ hf
        go h′ | inj₂ hC = ∈-++⁺ˡ (leg-in (cap-∈ hC))
