{-# OPTIONS --safe --without-K #-}

-- Contract an actual fibre to an ordered word of its exposed darts.
-- For any test valuation, change only edges internal to this fibre.
-- All absorbed rows then evaluate to the unit, and the surviving row
-- is conjugate to the ordered port value. This gives explicit factors
-- in place of a product of conjugacy classes.
-- Related to PlaneNet.ContractsTo and PlaneNet.exists_contractsTo:
-- https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ForMathlib/Combinatorics/SurfaceMap/Contraction.lean

open import Data.Nat.Base using (ℕ)
open import Relation.Binary using (DecidableEquality)
module Combinatorics.ClusterPorts (nN : ℕ) {E : Set} (_≟E_ : DecidableEquality E) where

open import Algebra using (Group)
open import Data.Bool.Base using (Bool; true; false; not; _∧_; if_then_else_)
open import Data.Bool.Properties using (∧-comm)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List.Base using (List; []; _∷_)
open import Data.List.Membership.Propositional using (_∈_; _∉_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.List.Relation.Unary.Unique.Propositional using (Unique)
open import Data.Product.Base using (_×_; _,_; ∃-syntax)
open import Level using (0ℓ)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; subst)
open import Relation.Nullary using (yes; no; does)
open import Combinatorics.ClusterStage nN using (N)
open import Combinatorics.ClusterDecay nN using (∧-split; ∧-join)
open import Combinatorics.CardLe nN _≟E_ using (Genus; Dart; fl; fl-fl; wordG; filt; _≟D_; reflect; filt-mem⁺; filt-mem⁻)
open import Combinatorics.CardLeSym nN _≟E_ using (filt-unique)
open import Combinatorics.ClusterSplice nN _≟E_ using (Rows; Splice; External; module Value)
open import Combinatorics.Quasimorphism using (conj)
open import Combinatorics.CappedAssembly using (conj-cong; conj-ε)
open import Data.List.Membership.DecPropositional _≟D_ using (_∈?_)

module Patch {M R : Rows} {f boundary γ} (t : Splice M R f)
  (unique : ∀ i → Unique (R i)) (gen : Genus R boundary γ) (k : N) where
  open Splice t using (send; source; root; pull)

  member : Dart → Bool
  member d = does (d ∈? R k)

  internal : Dart → Bool
  internal d = member d ∧ member (fl d)

  ordered : List Dart
  ordered = filt (λ d → not (internal d)) (R k)

  distinct : Unique ordered
  distinct = filt-unique (λ d → not (internal d)) (unique k)

  Occurs : Dart → Set
  Occurs d = ∃[ i ] (d ∈ M i × f i ≡ k)

  present : ∀ {d} → Occurs d → d ∈ R k
  present {d} (i , a , eq) = subst (λ j → d ∈ R j) eq (send a)

  mem : ∀ {d} → d ∈ R k → member d ≡ true
  mem {d} m with d ∈? R k
  ... | yes _ = refl
  ... | no h = ⊥-elim (h m)

  absent : ∀ {d} → d ∉ R k → internal d ≡ false
  absent {d} h with d ∈? R k
  ... | yes m = ⊥-elim (h m)
  ... | no _ = refl

  outside : ∀ {d} → d ∈ R k → internal d ≡ false → External R d
  outside m eq j a b with Genus.uniq gen m a
  ... | refl with trans (sym eq) (∧-join (mem m) (mem b))
  ... | ()

  port-in : ∀ {d} → d ∈ ordered → Occurs d × (Occurs (fl d) → ⊥)
  port-in {d} h with filt-mem⁻ (λ z → not (internal z)) (R k) h
  ... | m , eq = source m , λ p → impossible (trans
    (sym (cong not (∧-join (mem m) (mem (present p))))) eq)
    where impossible : false ≡ true → ⊥
          impossible ()

  port-out : ∀ {d} → Occurs d → (Occurs (fl d) → ⊥) → d ∈ ordered
  port-out {d} a b = filt-mem⁺ (λ z → not (internal z)) (R k) (present a) ok
    where
    ok : not (internal d) ≡ true
    ok with internal d in eq
    ... | false = refl
    ... | true with ∧-split eq
    ... | _ , q = ⊥-elim (b (source (reflect (fl d ∈? R k) q)))

  module Contract (G : Group 0ℓ 0ℓ) (ψ : Dart → Group.Carrier G) (law : Value.Flip G ψ) where
    open Group G renaming (Carrier to A; refl to ≈refl; sym to ≈sym; trans to ≈trans; reflexive to ≈eq)
    open import Algebra.Properties.Group G using (ε⁻¹≈ε)

    private
      -- Masking both orientations together preserves the flip law.
      mask : (Dart → A) → Dart → A
      mask h d = if internal d then h d else ψ d

      flip-mask : ∀ h → Value.Flip G h → Value.Flip G (mask h)
      flip-mask h hh d rewrite fl-fl d | ∧-comm (member (fl d)) (member d)
        with internal d
      ... | true = hh d
      ... | false = law d

      erase : Dart → A
      erase = mask (λ _ → ε)

      erase-law : Value.Flip G erase
      erase-law = flip-mask _ (λ _ → ≈sym ε⁻¹≈ε)

      erase-word : ∀ l → wordG G erase l ≈ wordG G ψ (filt (λ d → not (internal d)) l)
      erase-word [] = ≈refl
      erase-word (d ∷ l) with internal d
      ... | true = ≈trans (identityˡ _) (erase-word l)
      ... | false = ∙-congˡ (erase-word l)

      module Restrict (h : Dart → A) (hh : Value.Flip G h)
        (stay : ∀ d → External R d → h d ≡ erase d)
        (factors : ∀ i → ∃[ a ] (wordG G h (M i) ≈ conj G a (wordG G erase (R i)))) where

        θ : Dart → A
        θ = mask h

        flip : Value.Flip G θ
        flip = flip-mask h hh

        unchanged : ∀ d → (Occurs d → ⊥) → θ d ≡ ψ d
        unchanged d absent-h rewrite absent (λ m → absent-h (source m)) = refl

        inside : ∀ d → d ∈ R k → θ d ≡ h d
        inside d m with internal d in eq
        ... | true = refl
        ... | false = trans (sym (drop eq)) (sym (stay d (outside m eq)))
          where
          drop : internal d ≡ false → erase d ≡ ψ d
          drop e rewrite e = refl

        inside-word : ∀ l → (∀ {d} → d ∈ l → d ∈ R k) → wordG G θ l ≈ wordG G h l
        inside-word [] _ = ≈refl
        inside-word (d ∷ l) sub = ∙-cong (≈eq (inside d (sub (here refl))))
          (inside-word l (λ m → sub (there m)))

        row : ∀ i → f i ≡ k → ∃[ a ] (wordG G θ (M i) ≈ conj G a (wordG G erase (R i)))
        row i eq with factors i
        ... | a , fac = a , ≈trans (inside-word (M i) (λ m → present (i , m , eq))) fac

        unit : ∀ i → f i ≡ k → i ≢ k → wordG G θ (M i) ≈ ε
        unit i eq ne with row i eq
        ... | a , val = ≈trans val (≈trans (conj-cong G ≈refl empty) (conj-ε G a))
          where
          nil : ∀ l → (∀ {d} → d ∈ l → ⊥) → wordG G erase l ≈ ε
          nil [] _ = ≈refl
          nil (d ∷ l) no-d = ⊥-elim (no-d (here refl))
          empty : wordG G erase (R i) ≈ ε
          empty = nil (R i) λ m → let fix , _ = root m in ne (trans (sym fix) eq)

        survivor : f k ≡ k → ∃[ a ] (wordG G θ (M k) ≈ conj G a (wordG G ψ ordered))
        survivor eq with row k eq
        ... | a , val = a , ≈trans val (conj-cong G ≈refl (erase-word (R k)))

      pulled = pull G erase erase-law
      open import Data.Product.Base using (proj₁; proj₂)
      module C = Restrict (proj₁ pulled) (proj₁ (proj₂ pulled))
        (proj₁ (proj₂ (proj₂ pulled))) (proj₂ (proj₂ (proj₂ pulled)))

    open C public using (θ; flip; unchanged; unit; survivor)
