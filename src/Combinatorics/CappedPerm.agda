{-# OPTIONS --safe --without-K #-}
-- The vertex permutation of a multi-vertex system: a product of commuting rotations.
--
-- `σS Ls` (`Combinatorics.CappedSystem`) is the product of the successor maps `nxt L`, L ∈ Ls.  For words with
-- pairwise distinct letters the factors have disjoint supports, so
--   * `σS-miss`: darts outside every word are fixed,
--   * `σS-inj`: σS is injective,
--   * `σS-comm`: σS commutes with the rotation of a word disjoint from all of Ls,
--   * `σS-↭`: σS does not depend on the order of the words.
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)

module Combinatorics.CappedPerm {N : ℕ} where

open import Data.Fin.Properties using (_≟_)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List.Base using (List; []; _∷_; _++_; concat)
open import Data.List.Properties using (++-assoc)
open import Data.List.Membership.Propositional using (_∈_; _∉_)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ˡ; ∈-++⁺ʳ)
open import Data.List.Membership.DecPropositional (_≟_ {N}) using (_∈?_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.List.Relation.Unary.Unique.Propositional using (Unique)
open import Data.List.Relation.Binary.Permutation.Propositional using (_↭_; refl; prep; swap; trans; ↭-reflexive)
open import Data.List.Relation.Binary.Permutation.Propositional.Properties using (++⁺ˡ; ++⁺ʳ; ++-comm)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Function.Definitions using (Injective)
open import Relation.Binary.PropositionalEquality using (refl; sym; cong) renaming (trans to ≡-trans)
open import Relation.Nullary using (yes; no)
open import Combinatorics.WordRotation {Fin N} _≟_ using (nxt; nxt-miss; nxt-inj; nxt-∈′)
open import Combinatorics.WordKit {N} using (Disj; uniq-++; uniq-↭)

Sys : Set
Sys = List (List (Fin N))

σS : Sys → Fin N → Fin N
σS [] z = z
σS (L ∷ Ls) z = nxt L (σS Ls z)

-- rotations of disjoint words commute
nxt-comm : ∀ L M → Unique L → Unique M → Disj L M → ∀ z → nxt L (nxt M z) ≡ nxt M (nxt L z)
nxt-comm L M uL uM dj z with z ∈? L | z ∈? M
... | yes hL | yes hM = ⊥-elim (dj hL hM)
... | yes hL | no nM = ≡-trans (cong (nxt L) (nxt-miss M z nM))
                         (sym (nxt-miss M (nxt L z) (λ h → dj (nxt-∈′ L z uL hL) h)))
... | no nL | yes hM = ≡-trans (nxt-miss L (nxt M z) (λ h → dj h (nxt-∈′ M z uM hM)))
                         (sym (cong (nxt M) (nxt-miss L z nL)))
... | no nL | no nM = ≡-trans (cong (nxt L) (nxt-miss M z nM))
                       (≡-trans (nxt-miss L z nL) (sym (≡-trans (cong (nxt M) (nxt-miss L z nL)) (nxt-miss M z nM))))

σS-miss : ∀ Ls z → z ∉ concat Ls → σS Ls z ≡ z
σS-miss [] z _ = refl
σS-miss (L ∷ Ls) z n = ≡-trans (cong (nxt L) (σS-miss Ls z (λ h → n (∈-++⁺ʳ L h))))
                         (nxt-miss L z (λ h → n (∈-++⁺ˡ h)))

-- the darts of the first word are in no later word, and each word is duplicate-free
σS-inj : ∀ Ls → Unique (concat Ls) → Injective _≡_ _≡_ (σS Ls)
σS-inj [] u e = e
σS-inj (L ∷ Ls) u {a} {b} e with uniq-++ L (concat Ls) u
... | uL , uR , _ = σS-inj Ls uR (nxt-inj L uL e)

σS-comm : ∀ Ls L → Unique (concat Ls) → Unique L → Disj L (concat Ls) → ∀ z → σS Ls (nxt L z) ≡ nxt L (σS Ls z)
σS-comm [] L uR uL dj z = refl
σS-comm (M ∷ Ms) L uR uL dj z with uniq-++ M (concat Ms) uR
... | uM , uMs , djM =
  ≡-trans (cong (nxt M) (σS-comm Ms L uMs uL (λ hL hMs → dj hL (∈-++⁺ʳ M hMs)) z))
    (nxt-comm M L uM uL (λ hM hL → dj hL (∈-++⁺ˡ hM)) _)

concat-↭ : ∀ {Ls Ms : Sys} → Ls ↭ Ms → concat Ls ↭ concat Ms
concat-↭ refl = refl
concat-↭ (prep L p) = ++⁺ˡ L (concat-↭ p)
concat-↭ (swap {xs = Ls} {ys = Ms} L M p) =
  trans (↭-reflexive (sym (++-assoc L M (concat Ls)))) (trans (++⁺ʳ (concat Ls) (++-comm L M))
    (trans (↭-reflexive (++-assoc M L (concat Ls))) (++⁺ˡ M (++⁺ˡ L (concat-↭ p)))))
concat-↭ (trans p q) = trans (concat-↭ p) (concat-↭ q)

-- the order of the words is irrelevant
σS-↭ : ∀ {Ls Ms : Sys} → Ls ↭ Ms → Unique (concat Ls) → ∀ z → σS Ls z ≡ σS Ms z
σS-↭ refl u z = refl
σS-↭ (prep L p) u z with uniq-++ L _ u
... | uL , uR , dj = cong (nxt L) (σS-↭ p uR z)
σS-↭ (swap {xs = Ls} {ys = Ms} L M p) u z with uniq-++ L _ u
... | uL , uR , dj with uniq-++ M _ uR
...   | uM , uMs , dj′ =
  ≡-trans (cong (nxt L) (cong (nxt M) (σS-↭ p uMs z)))
    (nxt-comm L M uL uM (λ hL hM → dj hL (∈-++⁺ˡ hM)) _)
σS-↭ (trans p q) u z = ≡-trans (σS-↭ p u z) (σS-↭ q (uniq-↭ (concat-↭ p) u) z)
