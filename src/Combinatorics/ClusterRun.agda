{-# OPTIONS --safe --without-K #-}
-- Every initial state has a run: stages that obey the joining rule exist one after another.
open import Data.Nat.Base using (ℕ)

module Combinatorics.ClusterRun (nN : ℕ) where

open import Data.Nat.Base using (zero; suc)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂; ∃-syntax)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; cong₂; sym; subst)
open import Combinatorics.ClusterMerge using (module Stage)
open Stage nN
open import Combinatorics.ClusterNext nN using (module Build)
open import Combinatorics.ClusterDecay nN using (Run)
open import Combinatorics.FinSum

-- Run of a state: each stage takes the rule given by `exists-rule` at the current state.
module _ (G : ℕ) (vc0 : N → ℕ) (e0 : Mat) where
  nx : ℕ → ((N → ℕ) × Mat) → N → N
  nx s p = proj₁ (Build.exists-rule G (proj₁ p) (proj₂ p) s)

  st : ℕ → (N → ℕ) × Mat
  st zero = vc0 , e0
  st (suc s) = pushV (nx s (st s)) (proj₁ (st s)) , push (nx s (st s)) (proj₂ (st s))

  run : Run
  run = record { vc0 = vc0 ; e0 = e0 ; nxt = λ s → nx s (st s) }

  agree : ∀ s → (Run.vc run s , Run.e run s) ≡ st s
  agree zero = refl
  agree (suc s) = cong₂ _,_ (cong (pushV (nx s (st s))) (cong proj₁ (agree s))) (cong (push (nx s (st s))) (cong proj₂ (agree s)))

  run-rule : ∀ s → Rule G (Run.vc run s) (Run.e run s) s (Run.nxt run s)
  run-rule s = subst (λ p → Rule G (proj₁ p) (proj₂ p) s (nx s (st s))) (sym (agree s))
                     (proj₂ (Build.exists-rule G (proj₁ (st s)) (proj₂ (st s)) s))
