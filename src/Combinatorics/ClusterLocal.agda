{-# OPTIONS --safe --without-K #-}

-- Verify one stage using selected rows and their neighbours' names.
-- Only names strictly later than the current one need a correct next
-- label. This breaks the apparent circularity of the local test.
-- PlaneNet.IsNextName.congr, IsNextName.unique, mergeCondition_iff:
-- https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ForMathlib/Combinatorics/SurfaceMap/Division.lean

open import Data.Nat.Base using (ℕ)
module Combinatorics.ClusterLocal (nN : ℕ) where

open import Data.Nat.Base using (zero; suc; _*_; _+_; _<_; z≤n; s≤s)
open import Data.Nat.Properties using (*-zeroʳ)
open import Data.Bool.Base using (Bool; true; if_then_else_)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Product.Base using (_×_; _,_; ∃-syntax)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Function.Base using (_∘_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; cong₂; sym; trans; subst; subst₂)
open import Combinatorics.ClusterMerge using (module Stage)
open Stage nN using (N; Mat; Prec; Rule; Heavy; ΣN; push; pushV; mass; neb; b2n; eq-dec)
open import Combinatorics.ClusterNext nN using (module Order)
open import Combinatorics.ClusterDecay nN using (Run)
open import Combinatorics.ClusterPartition nN using (module Fibres)
open import Combinatorics.ClusterPaths nN using (edge)
open import Combinatorics.FinSum using (Σ-cong; δ; δ-≢)

-- The order is strict and total. Keeping the order test in membership
-- lets the verifier ignore candidates that precede the current name.
module Choice (s : ℕ) (x : N) where
  open Order s using (total; trans'; irrefl)

  Eligible : (N → Set) → N → Set
  Eligible Q y = y ≡ x ⊎ (Prec s x y × Q y)

  Last : (N → Set) → N → Set
  Last Q y = Eligible Q y × (∀ z → Eligible Q z → Prec s y z → ⊥)

  transfer : ∀ {Q P y} → (∀ z → Prec s x z → Q z → P z) →
             (∀ z → Prec s x z → P z → Q z) → Last Q y → Last P y
  transfer f g (ok , top) = lift f ok , λ z h → top z (lift g h)
    where
    lift : ∀ {Q P y} → (∀ z → Prec s x z → Q z → P z) → Eligible Q y → Eligible P y
    lift h (inj₁ eq) = inj₁ eq
    lift h (inj₂ (p , q)) = inj₂ (p , h _ p q)

  unique : ∀ {Q y z} → Last Q y → Last Q z → y ≡ z
  unique {y = y} {z} (a , h) (b , k) with eq-dec y z
  ... | inj₁ eq = eq
  ... | inj₂ ne with total ne
  ...   | inj₁ p = ⊥-elim (h z b p)
  ...   | inj₂ p = ⊥-elim (k y a p)

  canonical : ∀ {G vc e f} → Rule G vc e s f →
              Last (λ y → f y ≡ y × Heavy G vc e x y) (f x)
  canonical {G} {vc} {e} {f} r = member , last
    where
    member : Eligible (λ y → f y ≡ y × Heavy G vc e x y) (f x)
    member with eq-dec (f x) x
    ... | inj₁ eq = inj₁ eq
    ... | inj₂ ne with total ne
    ...   | inj₁ p = ⊥-elim (Rule.last r x x (inj₁ refl) p)
    ...   | inj₂ p with Rule.mem r x
    ...     | inj₁ eq = ⊥-elim (ne eq)
    ...     | inj₂ ok = inj₂ (p , ok)

    last : ∀ z → Eligible (λ y → f y ≡ y × Heavy G vc e x y) z → Prec s (f x) z → ⊥
    last z (inj₁ eq) = Rule.last r x z (inj₁ eq)
    last z (inj₂ (_ , h)) = Rule.last r x z (inj₂ h)

-- The mask applies only at the near end. A neighbour need not belong
-- to the patch and contributes its observed labels even when outside.
module Local (G : ℕ) (v : N → ℕ) (e : Mat) (S : N → Bool) (a b : N → N) where
  size : N → ℕ
  size = pushV a (λ i → if S i then v i else 0)

  counts : Mat
  counts x y = ΣN λ i → δ (a i) x * (if S i then (ΣN λ j → δ (a j) y * e i j) else 0)

  candidate : N → N → Set
  candidate x y = Heavy G size counts x y ×
    (∃[ i ] ∃[ j ] S i ≡ true × a i ≡ x × a j ≡ y × 0 < e i j × b j ≡ y)

module Compare (r : Run) (G s : ℕ) (S : N → Bool) (a b : N → N)
  (labels : ∀ i → a i ≡ Fibres.name r s i)
  (x : N) (whole : ∀ i → a i ≡ x → S i ≡ true) where
  open Run r
  open Fibres r
  open Local G vc0 e0 S a b

  private
    mask : ∀ i z → δ (a i) x * (if S i then z else 0) ≡ δ (name s i) x * z
    mask i z with eq-dec (a i) x
    ... | inj₁ eq rewrite whole i eq = cong (λ n → δ n x * z) (labels i)
    ... | inj₂ ne rewrite δ-≢ ne | δ-≢ {x = name s i} {y = x} (λ e → ne (trans (labels i) e)) = refl

    size-eq : size x ≡ vc s x
    size-eq = trans (Σ-cong λ i → mask i (vc0 i)) (sym (vertices s x))

    count-eq : ∀ y → counts x y ≡ e s x y
    count-eq y = trans (Σ-cong λ i → trans (mask i (ΣN λ j → δ (a j) y * e0 i j))
      (cong (δ (name s i) x *_) (Σ-cong λ j → cong (λ n → δ n y * e0 i j) (labels j))))
      (sym (darts s x y))

    mass-eq : mass G size counts x ≡ mass G (vc s) (e s) x
    mass-eq = cong₂ _+_ (cong (4 *_) size-eq)
      (cong (G *_) (Σ-cong λ n → cong (b2n (neb x n) *_) (count-eq n)))

    positive : ∀ {m k c} → m < k * c → 0 < c
    positive {m} {k} {zero} h with subst (m <_) (*-zeroʳ k) h
    ... | ()
    positive {c = suc _} _ = s≤s z≤n

  global : N → Set
  global y = nxt s y ≡ y × Heavy G (vc s) (e s) x y

  forward : ∀ y → (∀ j → a j ≡ y → b j ≡ nxt s y) → candidate x y → global y
  forward y later (h , i , j , _ , _ , far , _ , stays) =
    trans (sym (later j far)) stays , subst₂ _<_ mass-eq (cong (48 * G *_) (count-eq y)) h

  backward : ∀ y → (∀ j → a j ≡ y → b j ≡ nxt s y) → global y → candidate x y
  backward y later (stays , h) with edge (name s) e0 x y
    (subst (0 <_) (darts s x y) (positive {k = 48 * G} h))
  ... | i , j , near , far , pos = subst₂ _<_ (sym mass-eq) (cong (48 * G *_) (sym (count-eq y))) h ,
    i , j , whole i ax , ax , ay , pos , trans (later j ay) stays
    where
    ax = trans (labels i) near
    ay = trans (labels j) far
