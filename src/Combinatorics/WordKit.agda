{-# OPTIONS --safe --without-K #-}
-- Small facts about duplicate-free words over Fin N used to compute `Combinatorics.WordRotation.nxt`.
--
-- * `nxt-uq`: the successor of z in a word W = L ++ z ∷ R with distinct letters is the first letter of R ++ L.
-- * `hd-ins`: only the first letter of the part before a marker matters.
-- * `nxt-rot`: rotating a duplicate-free word does not change `nxt`.
-- * `uniq-↭`: duplicate-freeness is invariant under reordering, with the permutation proved by the commutative-monoid solver.
open import Data.Nat.Base using (ℕ)
module Combinatorics.WordKit {N : ℕ} where

open import Data.Fin.Base using (Fin)
open import Data.Fin.Properties using (_≟_)
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.List.Membership.Propositional using (_∈_; _∉_)
open import Data.List.Relation.Unary.Unique.Propositional using (Unique)
open import Data.List.Relation.Unary.AllPairs using (_∷_; [])
import Data.List.Relation.Unary.All.Properties as AllP
open import Data.List.Relation.Unary.Any using (here; there)
import Data.List.Relation.Unary.All as All
open import Data.List.Relation.Binary.Permutation.Propositional using (_↭_; ↭-refl)
open import Data.List.Relation.Binary.Permutation.Propositional.Properties using (++-commutativeMonoid)
import Data.List.Relation.Binary.Permutation.Setoid.Properties as PSP
open import Data.List.Relation.Binary.Permutation.Propositional using (↭⇒↭ₛ′)
open import Data.Product.Base using (_×_; _,_)
open import Data.Empty using (⊥)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; setoid; isEquivalence)
open import Combinatorics.WordRotation {Fin N} _≟_

hd-ins : ∀ (a b : Fin N) L T → hd a (L ++ b ∷ T) ≡ hd b L
hd-ins a b []      T = refl
hd-ins a b (c ∷ L) T = refl

nxt-uq : ∀ (W L R : List (Fin N)) z → W ≡ L ++ z ∷ R → Unique W → nxt W z ≡ hd z (R ++ L)
nxt-uq .(L ++ z ∷ R) L R z refl u = nxt-split L z R (uniq-∉pre L z R u)

uniq-↭ : ∀ {W W′ : List (Fin N)} → W ↭ W′ → Unique W → Unique W′
uniq-↭ p = PSP.Unique-resp-↭ (setoid (Fin N)) (↭⇒↭ₛ′ isEquivalence p)

-- Disjoint lists.
Disj : List (Fin N) → List (Fin N) → Set
Disj U V = ∀ {z} → z ∈ U → z ∈ V → ⊥

uniq-++ : ∀ (U V : List (Fin N)) → Unique (U ++ V) → Unique U × Unique V × Disj U V
uniq-++ []      V u       = [] , u , λ ()
uniq-++ (a ∷ U) V (p ∷ u) with uniq-++ U V u
... | uU , uV , dj = AllP.++⁻ˡ U p ∷ uU , uV ,
  λ { (here refl) zV → All.lookup (AllP.++⁻ʳ U p) zV refl ; (there zU) zV → dj zU zV }

-- Rotation invariance: cutting a word and swapping the pieces does not change the successor map.
open import Data.List.Membership.Propositional.Properties using (∈-∃++; ∈-++⁻; ∈-++⁺ˡ; ∈-++⁺ʳ)
open import Data.List.Membership.DecPropositional (_≟_ {N}) using (_∈?_)
open import Relation.Nullary using (Dec; yes; no)
open import Data.Sum.Base using ([_,_]′)
open import Data.List.Properties using (++-assoc)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (cong; sym; trans)
open import Data.List.Relation.Binary.Permutation.Propositional using (↭-sym)
open import Data.List.Relation.Binary.Permutation.Propositional.Properties using (++-comm)

private
  ∉-swap : ∀ (P Z : List (Fin N)) {y} → y ∉ P ++ Z → y ∉ Z ++ P
  ∉-swap P Z n m with ∈-++⁻ Z m
  ... | inj₁ h = n (∈-++⁺ʳ P h)
  ... | inj₂ h = n (∈-++⁺ˡ h)

  go : ∀ (P Z : List (Fin N)) → Unique (P ++ Z) → ∀ y → Dec (y ∈ P) → Dec (y ∈ Z) → nxt (P ++ Z) y ≡ nxt (Z ++ P) y
  go P Z u y (yes yP) _ with ∈-∃++ yP
  ... | P1 , P2 , refl =
      trans (nxt-uq _ P1 (P2 ++ Z) y (++-assoc P1 (y ∷ P2) Z) u)
        (trans (cong (hd y) (++-assoc P2 Z P1))
           (sym (nxt-uq _ (Z ++ P1) P2 y (sym (++-assoc Z P1 (y ∷ P2))) (uniq-↭ (++-comm (P1 ++ y ∷ P2) Z) u))))
  go P Z u y (no _) (yes yZ) with ∈-∃++ yZ
  ... | Z1 , Z2 , refl =
      trans (nxt-uq _ (P ++ Z1) Z2 y (sym (++-assoc P Z1 (y ∷ Z2))) u)
        (trans (cong (hd y) (sym (++-assoc Z2 P Z1)))
           (sym (nxt-uq _ Z1 (Z2 ++ P) y (++-assoc Z1 (y ∷ Z2) P) (uniq-↭ (++-comm (P) (Z1 ++ y ∷ Z2)) u))))
  go P Z u y (no nP) (no nZ) =
    trans (nxt-miss _ y (λ m → [ nP , nZ ]′ (∈-++⁻ P m)))
          (sym (nxt-miss _ y (λ m → [ nZ , nP ]′ (∈-++⁻ Z m))))

nxt-rot : ∀ (P Z : List (Fin N)) → Unique (P ++ Z) → ∀ y → nxt (P ++ Z) y ≡ nxt (Z ++ P) y
nxt-rot P Z u y = go P Z u y (y ∈? P) (y ∈? Z)
