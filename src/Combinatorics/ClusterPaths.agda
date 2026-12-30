{-# OPTIONS --safe --without-K #-}

-- Each fibre of a separator stage is connected by original edges
-- internal to that fibre. The proof produces paths, not only a
-- proposition about components. Constructive form of
-- PlaneNet.factorsThrough_cluster and PlaneNet.isConnected_cluster.
-- https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ForMathlib/Combinatorics/SurfaceMap/Division.lean

open import Data.Nat.Base using (ℕ)
module Combinatorics.ClusterPaths (nN : ℕ) where

open import Data.Nat.Base using (zero; suc; _*_; _<_; s≤s; z≤n)
open import Data.Nat.Properties using (*-zeroʳ)
open import Data.Fin.Base as F using (Fin)
open import Data.Fin.Properties using (_≟_)
open import Data.Product.Base using (_×_; _,_; ∃-syntax; proj₁; proj₂)
open import Function.Base using (_∘_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; subst; sym; trans)
open import Relation.Binary.Construct.Closure.ReflexiveTransitive using (Star; ε; _◅_; _◅◅_)
open import Relation.Nullary using (yes; no)
open import Combinatorics.ClusterMerge using (module Stage)
open Stage nN using (N; Mat; Rule; moves-stay; push)
open import Combinatorics.ClusterDecay nN using (Run)
open import Combinatorics.ClusterPartition nN using (module Fibres)
open import Combinatorics.FinSum using (Σ; δ; δ-≢)

private
  positive : ∀ {k} (p : Fin k → ℕ) → 0 < Σ k p → ∃[ i ] 0 < p i
  positive {suc k} p h with p F.zero in eq
  ... | suc _ = F.zero , subst (0 <_) (sym eq) (s≤s z≤n)
  ... | zero with positive (p ∘ F.suc) h
  ...   | i , pos = F.suc i , pos

  right : ∀ {a b k} → k < a * b → 0 < b
  right {a} {zero} {k} h with subst (k <_) (*-zeroʳ a) h
  ... | ()
  right {b = suc _} _ = s≤s z≤n

  endpoint : ∀ {x y : N} {b} → 0 < δ x y * b → x ≡ y
  endpoint {x} {y} h with x ≟ y
  ... | yes eq = eq
  ... | no ne rewrite δ-≢ ne with h
  ... | ()

edge : ∀ f e m n → 0 < push f e m n →
       ∃[ i ] ∃[ j ] f i ≡ m × f j ≡ n × 0 < e i j
edge f e m n h with positive _ h
... | i , hi with positive _ (right {a = δ (f i) m} hi)
... | j , hj = i , j , endpoint hi , endpoint hj , right {a = δ (f j) n} hj

module Connected (r : Run) (G : ℕ)
  (rule : ∀ s → Rule G (Run.vc r s) (Run.e r s) s (Run.nxt r s))
  (esym : ∀ i j → Run.e0 r i j ≡ Run.e0 r j i) where
  open Run r
  open Fibres r

  -- A property propagated across each internal edge is constant
  -- on each fibre. At a join, first transport to the old target
  -- fibre, then use the induction hypothesis there.
  through : ∀ s (P : N → Set) →
    (∀ i j → 0 < e0 i j → name s i ≡ name s j → P i → P j) →
    ∀ x y → name s x ≡ name s y → P x → P y
  through zero P across x y eq = subst P eq
  through (suc s) P across x y eq px = back (old u v same (forth px))
    where
    old = through s P (λ i j pos eij → across i j pos (cong (nxt s) eij))

    move : ∀ z → ∃[ w ] (name s w ≡ name (suc s) z) × (P z → P w) × (P w → P z)
    move z with nxt s (name s z) ≟ name s z
    ... | yes stays = z , sym stays , (λ h → h) , (λ h → h)
    ... | no ne with moves-stay (rule s) (name s z) ne
    ... | fixed , heavy with edge (name s) e0 (name s z) (name (suc s) z)
      (subst (0 <_) (darts s (name s z) (name (suc s) z)) (right {a = 48 * G} heavy))
    ... | i , j , near , far , pos = j , far ,
      (across i j pos inside ∘ old z i (sym near)) ,
      (old i z near ∘ across j i (subst (0 <_) (esym i j) pos) (sym inside))
      where
      inside : name (suc s) i ≡ name (suc s) j
      inside = trans (cong (nxt s) near) (sym (trans (cong (nxt s) far) fixed))

    u = proj₁ (move x)
    v = proj₁ (move y)
    forth = proj₁ (proj₂ (proj₂ (move x)))
    back = proj₂ (proj₂ (proj₂ (move y)))
    same = trans (proj₁ (proj₂ (move x))) (trans eq (sym (proj₁ (proj₂ (move y)))))

  Internal : ℕ → N → N → Set
  Internal s i j = (0 < e0 i j) × (name s i ≡ name s j)

  path : ∀ s i j → name s i ≡ name s j → Star (Internal s) i j
  path s i j eq = through s (Star (Internal s) i)
    (λ _ _ h same p → p ◅◅ ((h , same) ◅ ε)) i j eq ε
