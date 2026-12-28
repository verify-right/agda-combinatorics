{-# OPTIONS --safe --without-K #-}
-- Contraction identifies vertices.
--
-- Contracting the edge {d, e} (e = α d) replaces σ by σ' = sc (sc ρ d) e, where ρ = σ ∘ tr d e merges the two
-- vertex cycles of d and e into one cycle of ρ.  Every σ'-orbit lies inside one ρ-cycle (`contract-reach`):
-- vertices of the contracted map are unions of the vertices joined by contracted edges.
module Combinatorics.ClusterIdentify where

open import Data.Nat.Base using (ℕ; zero; suc; _+_)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (_,_; _×_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; cong; sym)
open import Combinatorics.Orbit using (iter)
open import Combinatorics.Shortcut
open import Combinatorics.ShortcutCycles using (Reach; reach-trans)
open import Combinatorics.TranspositionCycles using (tr)

private variable n : ℕ

reach-refl : ∀ {π : Fin n → Fin n} z → Reach π z z
reach-refl z = 0 , refl

reach-1 : ∀ (π : Fin n → Fin n) z → Reach π z (π z)
reach-1 π z = 1 , refl

-- A shortcut stays inside any reflexive transitive relation that contains the steps of the original map.
sc-rel : (R : Fin n → Fin n → Set) → (∀ z → R z z) → (∀ {a b c} → R a b → R b c → R a c) →
         (π : Fin n → Fin n) (x : Fin n) → (∀ z → R z (π z)) → ∀ z → R z (sc π x z)
sc-rel R rf tr' π x st z with classify π x z
... | self p = subst-R (sym (sc-self π x z p)) (subst-R p (rf z))
  where subst-R : ∀ {a b c} → a ≡ b → R c a → R c b
        subst-R refl r = r
... | hit ne h = subst-R (sym (sc-hit π x z ne h)) (tr' (subst-R h (st z)) (st x))
  where subst-R : ∀ {a b c} → a ≡ b → R c a → R c b
        subst-R refl r = r
... | miss ne nh = subst-R (sym (sc-miss π x z ne nh)) (st z)
  where subst-R : ∀ {a b c} → a ≡ b → R c a → R c b
        subst-R refl r = r

iter-reach : (f π : Fin n → Fin n) → (∀ z → Reach π z (f z)) → ∀ k z → Reach π z (iter k f z)
iter-reach f π st zero z = reach-refl z
iter-reach f π st (suc k) z = reach-trans (iter-reach f π st k z) (st (iter k f z))

-- Every σ'-orbit lies in one ρ-cycle.
contract-reach : (σ : Fin n → Fin n) (d e : Fin n) →
                 ∀ x y → Reach (sc (sc (λ w → σ (tr d e w)) d) e) x y → Reach (λ w → σ (tr d e w)) x y
contract-reach {n} σ d e x y (k , refl) = iter-reach σ' ρ st2 k x
  where
    ρ : Fin n → Fin n
    ρ w = σ (tr d e w)
    σ' : Fin n → Fin n
    σ' = sc (sc ρ d) e
    R = Reach ρ
    st1 : ∀ z → R z (sc ρ d z)
    st1 = sc-rel R reach-refl reach-trans ρ d (reach-1 ρ)
    st2 : ∀ z → R z (σ' z)
    st2 = sc-rel R reach-refl reach-trans (sc ρ d) e st1
