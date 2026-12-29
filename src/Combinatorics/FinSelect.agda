{-# OPTIONS --safe --without-K #-}

-- Finite sums over `Fin n` and the list of indices selected by a Boolean predicate.
--
-- `sel p` lists the `i : Fin n` with `p i ≡ true`, in increasing order and without
-- repetition.  Its length is the sum of `bit (p i)`.  This turns a count of
-- neighbours into the length of a list of distinct colours.

module Combinatorics.FinSelect where

open import Data.Bool.Base using (Bool; true; false)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Integer as ℤ using (ℤ; _+_; +_)
open import Data.Integer.Properties as ℤₚ using ()
open import Data.List using (List; []; _∷_; length; map; tabulate)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-map⁺; ∈-map⁻)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.List.Relation.Unary.All using (All) renaming (_∷_ to _∷ᵃ_; [] to []ᵃ)
open import Data.List.Relation.Unary.All.Properties using (All¬⇒¬Any)
open import Data.List.Relation.Unary.Unique.Propositional using (Unique)
open import Data.List.Relation.Unary.Unique.Propositional.Properties using (map⁺)
open import Data.List.Relation.Unary.AllPairs using (_∷_; [])
open import Data.Nat.Base as ℕ using (ℕ; suc; _≤_)

open import Data.Product.Base using (_,_)
open import Function.Base using (_∘_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)
import Data.Fin.Properties as FP
open import Combinatorics.FinSum using (Σ)
open import Combinatorics.Quasimorphism using (bit; cnt)

private variable n : ℕ

-- The integer sum over Fin n.
Σℤ : (n : ℕ) → (Fin n → ℤ) → ℤ
Σℤ ℕ.zero f = + 0
Σℤ (suc n) f = f zero + Σℤ n (f ∘ suc)

Σℤ-cong : {f g : Fin n → ℤ} → (∀ i → f i ≡ g i) → Σℤ n f ≡ Σℤ n g
Σℤ-cong {ℕ.zero} h = refl
Σℤ-cong {suc n} h = cong₂ _+_ (h zero) (Σℤ-cong (h ∘ suc))

Σℤ-mono : {f g : Fin n → ℤ} → (∀ i → f i ℤ.≤ g i) → Σℤ n f ℤ.≤ Σℤ n g
Σℤ-mono {ℕ.zero} h = ℤ.+≤+ ℕ.z≤n
Σℤ-mono {suc n} h = ℤₚ.+-mono-≤ (h zero) (Σℤ-mono (h ∘ suc))

Σℤ-+ : (f g : Fin n → ℤ) → Σℤ n (λ i → f i + g i) ≡ Σℤ n f + Σℤ n g
Σℤ-+ {ℕ.zero} f g = refl
Σℤ-+ {suc n} f g = trans (cong (λ t → (f zero + g zero) + t) (Σℤ-+ (f ∘ suc) (g ∘ suc)))
  (solve-4 (f zero) (g zero) (Σℤ n (f ∘ suc)) (Σℤ n (g ∘ suc)))
  where
  open import Data.Integer.Solver using (module +-*-Solver)
  open +-*-Solver
  solve-4 : ∀ a b c d → a + b + (c + d) ≡ (a + c) + (b + d)
  solve-4 = solve 4 (λ a b c d → a :+ b :+ (c :+ d) := (a :+ c) :+ (b :+ d)) refl

Σℤ-+ℕ : (f : Fin n → ℕ) → + Σ n f ≡ Σℤ n (λ i → + f i)
Σℤ-+ℕ {ℕ.zero} f = refl
Σℤ-+ℕ {suc n} f = trans (ℤₚ.pos-+ (f zero) (Σ n (f ∘ suc))) (cong (λ t → + f zero + t) (Σℤ-+ℕ (f ∘ suc)))
  where open import Data.Nat.Base using ()
        
-- The number of indices flagged by T, among g 0, ..., g (n-1).
cnt-tab : ∀ {ι : Set} (T : ι → Bool) (g : Fin n → ι) → cnt T (tabulate g) ≡ Σ n (λ i → bit (T (g i)))
cnt-tab {ℕ.zero} T g = refl
cnt-tab {suc n} T g = cong (bit (T (g zero)) ℕ.+_) (cnt-tab T (g ∘ suc))

pick : ∀ {n} → Bool → List (Fin (suc n)) → List (Fin (suc n))
pick true r = zero ∷ r
pick false r = r

sel : (Fin n → Bool) → List (Fin n)
sel {ℕ.zero} p = []
sel {suc n} p = pick (p zero) (map suc (sel (p ∘ suc)))

sel-length : (p : Fin n → Bool) → length (sel p) ≡ Σ n (λ i → bit (p i))
sel-length {ℕ.zero} p = refl
sel-length {suc n} p = go (p zero)
  where
  ih = sel-length (p ∘ suc)
  l' = length (map suc (sel (p ∘ suc)))
  lmap : l' ≡ Σ n (λ i → bit (p (suc i)))
  lmap = trans (Data.List.Properties.length-map suc (sel (p ∘ suc))) ih
    where import Data.List.Properties
  go : ∀ b → length (pick b (map suc (sel (p ∘ suc)))) ≡ bit b ℕ.+ Σ n (λ i → bit (p (suc i)))
  go true = cong suc lmap
  go false = lmap

sel-unique : (p : Fin n → Bool) → Unique (sel p)
sel-unique {ℕ.zero} p = []
sel-unique {suc n} p = go (p zero)
  where
  uq : Unique (map suc (sel (p ∘ suc)))
  uq = map⁺ (λ {x} {y} h → FP.suc-injective h) (sel-unique (p ∘ suc))
  nz : ∀ xs → All (λ x → zero ≡ x → ⊥) (map suc xs)
  nz [] = []ᵃ
  nz (x ∷ xs) = (λ ()) ∷ᵃ nz xs
  go : ∀ b → Unique (pick b (map suc (sel (p ∘ suc))))
  go true = nz (sel (p ∘ suc)) ∷ uq
  go false = uq

sel-mem⁻ : (p : Fin n → Bool) {i : Fin n} → i ∈ sel p → p i ≡ true
sel-mem⁻ {ℕ.zero} p {()} _
sel-mem⁻ {suc n} p {i} h = go (p zero) refl i h
  where
  rec : ∀ j → suc j ∈ map suc (sel (p ∘ suc)) → p (suc j) ≡ true
  rec j m with ∈-map⁻ suc m
  ... | k , k∈ , eq = subst (λ t → p t ≡ true) (sym eq) (sel-mem⁻ (p ∘ suc) k∈)
    where open import Relation.Binary.PropositionalEquality using (subst)
  zero∉ : zero ∈ map suc (sel (p ∘ suc)) → ⊥
  zero∉ m with ∈-map⁻ suc m
  ... | k , _ , ()
  go : ∀ b → p zero ≡ b → ∀ i → i ∈ pick b (map suc (sel (p ∘ suc))) → p i ≡ true
  go true e zero _ = e
  go true e (suc j) (here ())
  go true e (suc j) (there m) = rec j m
  go false e zero m = ⊥-elim (zero∉ m)
  go false e (suc j) m = rec j m

sel-mem⁺ : (p : Fin n → Bool) {i : Fin n} → p i ≡ true → i ∈ sel p
sel-mem⁺ {ℕ.zero} p {()} _
sel-mem⁺ {suc n} p {i} h = go (p zero) refl i h
  where
  go : ∀ b → p zero ≡ b → ∀ i → p i ≡ true → i ∈ pick b (map suc (sel (p ∘ suc)))
  go true e zero _ = here refl
  go true e (suc j) h = there (∈-map⁺ suc (sel-mem⁺ (p ∘ suc) h))
  go false e zero h = ⊥-elim (bad (trans (sym e) h))
    where bad : false ≡ true → ⊥
          bad ()
  go false e (suc j) h = ∈-map⁺ suc (sel-mem⁺ (p ∘ suc) h)
