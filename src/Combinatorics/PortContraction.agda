{-# OPTIONS --safe --without-K #-}

-- Contract all patches simultaneously. Test the final retained rows
-- after assigning the unit to every internal edge. Pull back this
-- single valuation through the entire splice, so no equality test on
-- group elements or choice of a changed edge is required.
-- Constructive forms of PlaneNet.exists_prod_le_of_contractsTo and
-- PlaneNet.GenusLE.contract for a retained-pair partition.
-- https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ForMathlib/Combinatorics/SurfaceMap/Contraction.lean

open import Data.Nat.Base using (ℕ)
open import Relation.Binary using (DecidableEquality)
module Combinatorics.PortContraction (nN : ℕ) {E : Set} (_≟E_ : DecidableEquality E) where

open import Algebra using (Group)
open import Data.Bool.Base using (true; false; not)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Fin.Properties using (any?)
open import Data.List.Base using (List; []; _∷_; allFin)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.List.Relation.Unary.Unique.Propositional using (Unique)
open import Data.Product.Base using (_×_; _,_; ∃-syntax; proj₁; proj₂)
open import Level using (0ℓ)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; subst)
open import Relation.Nullary using (Dec; yes; no; ¬_)
open import Relation.Nullary.Decidable using (_×?_)
open import Combinatorics.ClusterStage nN using (N)
open import Combinatorics.ClusterDecay nN using (∧-split)
open import Combinatorics.CardLe nN _≟E_ using (Genus; Dart; fl; fl-fl; wordG; filt; _≟D_; reflect)
open import Combinatorics.ClusterSplice nN _≟E_ using (Rows; Splice; External; module Value)
open import Combinatorics.ClusterPorts nN _≟E_ using (module Patch)
open import Combinatorics.Quasimorphism using (conj; Decomposes; module Decomposes)
open import Combinatorics.CappedAssembly using (conj-cong; Decomposes-cong)
open import Data.List.Membership.DecPropositional _≟D_ using (_∈?_)

module Contract {M R : Rows} {f boundary γ}
  (t : Splice M R f) (u : ∀ i → Unique (R i)) (g : Genus R boundary γ) where
  private
    module P (k : N) = Patch t u g k

    Loop : Dart → Set
    Loop d = ∃[ k ] (d ∈ R k × fl d ∈ R k)

    loop? : ∀ d → Dec (Loop d)
    loop? d = any? λ k → (d ∈? R k) ×? (fl d ∈? R k)

    turn : ∀ d → Loop d → Loop (fl d)
    turn d (k , x , y) = k , y , subst (_∈ R k) (sym (fl-fl d)) x

    no-loop : ∀ d → ¬ Loop d → External R d
    no-loop d h k a b = h (k , a , b)

  ordered : Rows
  ordered = P.ordered

  distinct : ∀ k → Unique (ordered k)
  distinct = P.distinct

  include-port : ∀ {d k} → d ∈ ordered k → d ∈ R k
  include-port {k = k} m = P.present k (proj₁ (P.port-in k m))

  module Lift (G : Group 0ℓ 0ℓ) (ψ : Dart → Group.Carrier G) (law : Value.Flip G ψ) where
    open Group G renaming (Carrier to A; refl to ≈refl; sym to ≈sym; trans to ≈trans; reflexive to ≈eq)
    open import Algebra.Properties.Group G using (ε⁻¹≈ε)

    private
      erase : Dart → A
      erase d with loop? d
      ... | yes _ = ε
      ... | no _ = ψ d

      erase-law : Value.Flip G erase
      erase-law d with loop? (fl d) | loop? d
      ... | yes _ | yes _ = ≈sym ε⁻¹≈ε
      ... | no _ | no _ = law d
      ... | no h | yes a = ⊥-elim (h (turn d a))
      ... | yes a | no h = ⊥-elim (h (subst Loop (fl-fl d) (turn (fl d) a)))

      external : ∀ d → External R d → erase d ≡ ψ d
      external d ext with loop? d
      ... | yes (k , x , y) = ⊥-elim (ext k x y)
      ... | no _ = refl

      boundary-word : ∀ l → (∀ {d} → d ∈ l → d ∈ boundary) → wordG G erase l ≈ wordG G ψ l
      boundary-word [] _ = ≈refl
      boundary-word (d ∷ l) h = ∙-cong (≈eq (external d (λ k _ → Genus.leg g (h (here refl)))))
        (boundary-word l (λ m → h (there m)))

      row : ∀ k l → (∀ {d} → d ∈ l → d ∈ R k) →
        wordG G erase l ≈ wordG G ψ (filt (λ d → not (P.internal k d)) l)
      row k [] _ = ≈refl
      row k (d ∷ l) h with loop? d | P.internal k d in eq
      ... | yes _ | true = ≈trans (identityˡ _) (row k l (λ m → h (there m)))
      ... | no _ | false = ∙-congˡ (row k l (λ m → h (there m)))
      ... | yes (i , a , b) | false = ⊥-elim (P.outside k (h (here refl)) eq i a b)
      ... | no ne | true = ⊥-elim (ne (k , h (here refl) ,
        reflect (fl d ∈? R k) (proj₂ (∧-split eq))))

      old new : N → A
      old i = wordG G erase (R i)
      new i = wordG G ψ (ordered i)

      change : ∀ {s z} → Decomposes G old γ s z → Decomposes G new γ s z
      change (Decomposes.base h p) = Decomposes.base h p
      change (Decomposes.cons {i = i} a yr rest p) =
        Decomposes.cons a (≈trans yr (row i (R i) (λ m → m))) (change rest) p

      pulled = Splice.pull t G erase erase-law

    decomposition : Decomposes G new γ (allFin nN) (wordG G ψ boundary)
    decomposition = Decomposes-cong G (boundary-word boundary (λ m → m))
      (change (Genus.genus g G erase erase-law))

    θ : Dart → A
    θ = proj₁ pulled

    flip : Value.Flip G θ
    flip = proj₁ (proj₂ pulled)

    unchanged : ∀ d → External R d → θ d ≡ ψ d
    unchanged d ext = trans (proj₁ (proj₂ (proj₂ pulled)) d ext) (external d ext)

    factor : ∀ i → ∃[ a ] (wordG G θ (M i) ≈ conj G a (wordG G ψ (ordered i)))
    factor i with proj₂ (proj₂ (proj₂ pulled)) i
    ... | a , val = a , ≈trans val (conj-cong G ≈refl (row i (R i) (λ m → m)))

  contracted : Genus ordered boundary γ
  contracted = record
    { uniq = λ m n → Genus.uniq g (include-port m) (include-port n)
    ; leg = λ m n → Genus.leg g m (include-port n)
    ; genus = Lift.decomposition }
