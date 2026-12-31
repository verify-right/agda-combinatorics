{-# OPTIONS --safe --without-K #-}

-- Contract a fixed dart network over any commutative semiring.
-- A vertex weight may read exactly its incident labels. For each
-- patch, multiply its vertex weights and sum its private labels.
-- The resulting weight reads only the ordered ports, and the sum of
-- products on the remaining labels equals the original partition sum.
-- Fixed-incidence form of PlaneNet.exists_partitionFunction_patchModel_eq:
-- https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/AbcAndZeta/NonTreeFunctional/VertexReduction/Patches.lean

open import Algebra.Bundles using (CommutativeSemiring)
open import Data.Nat.Base using (ℕ)
open import Relation.Binary using (DecidableEquality)
module Combinatorics.NetworkContraction {c ℓ} (S : CommutativeSemiring c ℓ)
  (nN : ℕ) {E : Set} (_≟E_ : DecidableEquality E) (q : ℕ) where

open import Data.Bool.Base using (Bool; true; false)
open import Data.Empty using (⊥-elim)
open import Data.Fin.Base using (Fin)
open import Data.Fin.Properties using (_≟_; any?)
open import Data.List.Base using (List)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Unique.Propositional using (Unique)
open import Data.Maybe.Base using (Maybe; nothing; just)
open import Data.Product.Base using (_×_; _,_; ∃-syntax; proj₁)
open import Data.Sum.Base using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality as Eq using (_≡_; _≢_; subst)
open import Relation.Nullary using (yes; no; Dec)
open import Relation.Nullary.Decidable using (_×?_)
open CommutativeSemiring S renaming (Carrier to A)
import Algebra.Properties.CommutativeMonoid.Sum *-commutativeMonoid as Prod
open import Algebra.FinSumSupport *-monoid using (sum-single)

open import Combinatorics.ClusterStage nN using (N)
open import Combinatorics.CardLe nN _≟E_ using (Genus; Dart; fl; _≟D_)
open import Combinatorics.ClusterSplice nN _≟E_ using (Splice; Rows)
open import Combinatorics.ClusterPorts nN _≟E_ using (module Patch)
open import Combinatorics.NetworkElimination S _≟E_ q
open import Data.List.Membership.DecPropositional _≟D_ using (_∈?_)

-- Each original factor appears once, at its final name.
piece : (N → N) → (N → A) → N → N → A
piece f v k i with f i ≟ k
... | yes _ = v i
... | no _ = 1#

group : ∀ f v → Prod.sum v ≈ Prod.sum (λ k → Prod.sum (piece f v k))
group f v = trans (Prod.sum-cong-≋ λ i → sym (once i))
                  (Prod.∑-comm (λ i k → piece f v k i))
  where
  once : ∀ i → Prod.sum (λ k → piece f v k i) ≈ v i
  once i = trans (sum-single (λ k → piece f v k i) (f i) other) self
    where
    other : ∀ k → k ≢ f i → piece f v k i ≈ 1#
    other k ne with f i ≟ k
    ... | yes eq = ⊥-elim (ne (Eq.sym eq))
    ... | no _ = refl
    self : piece f v (f i) i ≈ v i
    self with f i ≟ f i
    ... | yes _ = refl
    ... | no ne = ⊥-elim (ne Eq.refl)

Reads : List Dart → Weight → Set ℓ
Reads l w = ∀ a b → (∀ d → d ∈ l → a (proj₁ d) ≡ b (proj₁ d)) → w a ≈ w b

module Partition {M R : Rows} {f boundary γ}
  (t : Splice M R f) (u : ∀ i → Unique (R i)) (g : Genus R boundary γ)
  (w : N → Weight) (uses : ∀ i → Reads (M i) (w i)) where
  private
    module P (k : N) = Patch t u g k

    Both : E → N → Set
    Both x k = (x , false) ∈ R k × (x , true) ∈ R k

    find : ∀ x → Dec (∃[ k ] Both x k)
    find x = any? λ k → ((x , false) ∈? R k) ×? ((x , true) ∈? R k)

  owner : E → Maybe N
  owner x with find x
  ... | yes (k , _) = just k
  ... | no _ = nothing

  private
    found : ∀ {x k} → owner x ≡ just k → Both x k
    found {x} eq with find x
    ... | yes (k , pair) with eq
    ...   | Eq.refl = pair
    found {x} () | no _

    owns : ∀ x k → Both x k → owner x ≡ just k
    owns x k (a , b) with find x
    ... | yes (i , c , _) = Eq.cong just (Genus.uniq g c a)
    ... | no absent = ⊥-elim (absent (k , a , b))

    side : ∀ {x k} → Both x k → ∀ b → (x , b) ∈ R k
    side (a , _) false = a
    side (_ , b) true = b

    near : ∀ x k → Set
    near x k = ∃[ b ] (x , b) ∈ R k

    factor : N → Weight
    factor k a = Prod.sum (piece f (λ i → w i a) k)

    support : ∀ k a b → (∀ x → near x k → a x ≡ b x) → factor k a ≈ factor k b
    support k a b same = Prod.sum-cong-≋ same-piece
      where
      same-piece : ∀ i → piece f (λ j → w j a) k i ≈ piece f (λ j → w j b) k i
      same-piece i with f i ≟ k
      ... | no _ = refl
      ... | yes eq = uses i a b λ { (x , s) m → same x (s , P.present k (i , m , eq)) }

    respects : ∀ k → Respects (factor k)
    respects k a b eq = support k a b λ x _ → eq x

    other : ∀ x i → owner x ≡ just i → ∀ k → k ≢ i → ∀ a d →
            factor k (update x d a) ≈ factor k a
    other x i eq k ne a d = support k (update x d a) a same
      where
      same : ∀ y → near y k → update x d a y ≡ a y
      same y (s , m) with y ≟E x
      ... | no _ = Eq.refl
      ... | yes Eq.refl = ⊥-elim (ne (Genus.uniq g m (side (found eq) s)))

    module Split = Eliminate owner factor respects other

  open Split public using (entry; shared; grouped; local)

  partition : ∀ xs a → eval (λ _ → true) xs (λ b → Prod.sum (λ i → w i b)) a ≈
                       eval shared xs (grouped xs) a
  partition xs a = trans (eval-cong (λ _ → true) xs (λ b → group f (λ i → w i b)) a)
    (Split.eliminate xs a)

  -- Boundary labels are supplied by the initial assignment. Every
  -- internal edge must be among the variables being summed.
  Covers : List E → Set
  Covers xs = ∀ k d → d ∈ R k → fl d ∈ R k → proj₁ d ∈ xs

  private
    pair : ∀ x k b → (x , b) ∈ R k → fl (x , b) ∈ R k → Both x k
    pair x k false m h = m , h
    pair x k true m h = h , m

    included : ∀ x k b → (x , b) ∈ R k → fl (x , b) ∈ R k → local k x ≡ true
    included x k b m h rewrite owns x k (pair x k b m h) with k ≟ k
    ... | yes _ = Eq.refl
    ... | no ne = ⊥-elim (ne Eq.refl)

  ports-only : ∀ xs → Covers xs → ∀ k → Reads (P.ordered k) (entry xs k)
  ports-only xs covers k a b agree = Depends.remaining (λ x → near x k) (factor k) (support k)
    (local k) xs a b check
    where
    open import Data.Sum.Base using (_⊎_)
    check : ∀ x → near x k → a x ≡ b x ⊎ (x ∈ xs × local k x ≡ true)
    check x (s , m) with fl (x , s) ∈? R k
    ... | yes h = inj₂ (covers k (x , s) m h , included x k s m h)
    ... | no ne = inj₁ (agree (x , s) (P.port-out k (Splice.source t m) (λ z → ne (P.present k z))))
