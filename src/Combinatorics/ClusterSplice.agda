{-# OPTIONS --safe --without-K #-}

-- Retained pairs preserve a stronger invariant than weighted counts.
-- For arbitrary final valuations, a pullback changes only edges whose
-- two ends are internal to a final row. At each original index the
-- old word is conjugate to the final one (empty at absorbed indices).
-- This invariant composes by multiplying conjugators in reverse
-- evaluation order. Related to PlaneNet.MergesTo.cons and ContractsTo:
-- https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ForMathlib/Combinatorics/SurfaceMap/Contraction.lean

open import Data.Nat.Base using (ℕ)
open import Relation.Binary using (DecidableEquality)
module Combinatorics.ClusterSplice (nN : ℕ) {E : Set} (_≟E_ : DecidableEquality E) where

open import Data.Bool.Base using (Bool)
open import Algebra using (Group)
open import Data.Sum.Base using (inj₁; inj₂)
open import Combinatorics.ClusterMerge using (module Stage)
open Stage nN using (eq-dec)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List.Base using (List; length; []; _∷_; _++_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ˡ; ∈-++⁺ʳ)
open import Data.List.Relation.Binary.Permutation.Propositional.Properties using (∈-resp-↭)
open import Data.List.Relation.Unary.Unique.Propositional using (Unique)
open import Data.Product.Base using (_×_; _,_; ∃-syntax)
open import Function.Base using (id; _∘_)
open import Level using (0ℓ)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; subst; cong)
open import Combinatorics.ClusterStage nN using (N; pushV)
open import Combinatorics.ClusterPartition nN using (pushV-comp)
open import Combinatorics.FinSum using (Σ-cong; Σ-δ; δ)
open import Data.Nat.Base using (_*_)
open import Combinatorics.CardLe nN _≟E_ using (Genus; Dart; fl; fl-fl; wordG; filt)
open import Combinatorics.RetainedPair nN _≟E_ using (module One)
open import Combinatorics.Quasimorphism using (conj)
open import Combinatorics.CappedAssembly using (conj-cong; conj-conj; conj-ε-left)

Rows = N → List Dart

External : Rows → Dart → Set
External R d = ∀ k → d ∈ R k → fl d ∈ R k → ⊥

module Value (G : Group 0ℓ 0ℓ) where
  open Group G renaming (Carrier to A; refl to ≈refl; sym to ≈sym; trans to ≈trans)

  Flip : (Dart → A) → Set
  Flip f = ∀ d → f (fl d) ≈ (f d) ⁻¹

  Pull : Rows → Rows → Set
  Pull M R = ∀ f → Flip f → ∃[ h ] Flip h ×
    (∀ d → External R d → h d ≡ f d) ×
    (∀ i → ∃[ a ] (wordG G h (M i) ≈ conj G a (wordG G f (R i))))

  unit : ∀ M → Pull M M
  unit M f hf = f , hf , (λ _ _ → refl) , λ _ → ε , ≈sym (conj-ε-left G _)

  join : ∀ {M R T} → (∀ d → External T d → External R d) →
         Pull M R → Pull R T → Pull M T
  join {M} {R} {T} keep u v f hf with v f hf
  ... | g , hg , s , p with u g hg
  ... | h , hh , t , q = h , hh , (λ d e → trans (t d (keep d e)) (s d e)) , both
    where
    both : ∀ i → ∃[ a ] (wordG G h (M i) ≈ conj G a (wordG G f (T i)))
    both i with q i | p i
    ... | a , old | b , new = (a ∙ b) ,
      ≈trans old (≈trans (conj-cong G ≈refl new) (conj-conj G a b _))

count : (Dart → Bool) → Rows → N → ℕ
count p M i = length (filt p (M i))

record Splice (M R : Rows) (f : N → N) : Set₁ where
  field
    send : ∀ {d i} → d ∈ M i → d ∈ R (f i)
    source : ∀ {d k} → d ∈ R k → ∃[ i ] (d ∈ M i × f i ≡ k)
    root : ∀ {d k} → d ∈ R k → f k ≡ k × (∃[ x ] x ∈ M k)
    sizes : ∀ p k → count p R k ≡ pushV f (count p M) k
    pull : ∀ G → Value.Pull G M R

identity : ∀ M → Splice M M id
identity M = record
  { send = id
  ; source = λ {d} {k} m → k , m , refl
  ; root = λ {d} m → refl , d , m
  ; sizes = λ p k → sym (Σ-δ (count p M) k)
  ; pull = λ G → Value.unit G M }

compose : ∀ {M R T f g} → Splice M R f → Splice R T g → Splice M T (g ∘ f)
compose {M} {R} {T} {f} {g} p q = record
  { send = λ m → B.send (A.send m)
  ; source = src
  ; root = rt
  ; sizes = λ b k → trans (B.sizes b k)
      (trans (Σ-cong λ i → cong (δ (g i) k *_) (A.sizes b i)) (pushV-comp g f (count b M) k))
  ; pull = λ G → Value.join G {M} {R} {T} keep (A.pull G) (B.pull G) }
  where
  module A = Splice p
  module B = Splice q
  src : ∀ {d k} → d ∈ T k → ∃[ i ] (d ∈ M i × g (f i) ≡ k)
  src m with B.source m
  ... | j , a , eq with A.source a
  ... | i , b , refl = i , b , eq
  rt : ∀ {d k} → d ∈ T k → g (f k) ≡ k × (∃[ x ] x ∈ M k)
  rt m with B.root m
  ... | eq , x , a with A.root a
  ... | fk , b = trans (cong g fk) eq , b
  keep : ∀ d → External T d → External R d
  keep d h k a b = h (g k) (B.send a) (B.send b)

rename : ∀ {M R f g} → (∀ i → f i ≡ g i) → Splice M R f → Splice M R g
rename {M} {R} fg p = record
  { send = λ {d} {i} m → subst (λ n → d ∈ R n) (fg i) (send m)
  ; source = λ m → let i , a , eq = source m in i , a , trans (sym (fg i)) eq
  ; root = λ {d} {k} m → let fix , a = root m in trans (sym (fg k)) fix , a
  ; sizes = λ b k → trans (sizes b k)
      (Σ-cong λ i → cong (λ j → δ j k * count b M i) (fg i))
  ; pull = pull }
  where open Splice p

module Single (M : Rows) (out : List Dart) (γ : ℕ) (u : ∀ i → Unique (M i))
  (gen : Genus M out γ) (i j : N) (ne : i ≢ j) (x : Dart) (P Z Q W : List Dart)
  (ei : M i ≡ P ++ x ∷ Z) (ej : M j ≡ Q ++ fl x ∷ W) where
  private
    open One M out γ u gen i j ne x P Z Q W ei ej

    send : ∀ {d k} → d ∈ M k → d ∈ M′ (fN k)
    send {d} {k} m with eq-dec k i
    ... | inj₁ refl = subst (λ n → d ∈ M′ n) (sym fN-i) (∈-resp-↭ merge-↭ (∈-++⁺ˡ m))
    ... | inj₂ ki with eq-dec k j
    ...   | inj₁ refl = subst (λ n → d ∈ M′ n) (sym fN-j) (∈-resp-↭ merge-↭ (∈-++⁺ʳ (M i) m))
    ...   | inj₂ kj = subst (λ n → d ∈ M′ n) (sym (fN-stay ki))
      (subst (d ∈_) (sym (rows-stay ki kj)) m)

    root : ∀ {d k} → d ∈ M′ k → fN k ≡ k × (∃[ z ] z ∈ M k)
    root {d} {k} m with eq-dec k i
    ... | inj₁ refl = ⊥-elim (empty (subst (d ∈_) M′i m))
      where empty : d ∈ [] → ⊥
            empty ()
    ... | inj₂ ki with eq-dec k j
    ...   | inj₁ refl = fN-j , y , y∈j
    ...   | inj₂ kj = fN-stay ki , d , subst (d ∈_) (rows-stay ki kj) m

    both : ∀ d → External M′ d → d ≢ x × d ≢ y
    both d ext = (λ { refl → ext j xj yj }) ,
      λ { refl → ext j yj (subst (_∈ M′ j) (sym (fl-fl x)) xj) }
      where
      xj = subst (λ n → x ∈ M′ n) fN-i (send x∈i)
      yj = subst (λ n → y ∈ M′ n) fN-j (send y∈j)

    pull : ∀ G → Value.Pull G M M′
    pull G f hf = f′ , hf′ , stay , factor
      where
      open Pull G f hf
      stay : ∀ d → External M′ d → f′ d ≡ f d
      stay d ext with both d ext
      ... | nx , ny = f′-else nx ny

  single : Splice M M′ fN
  single = record { send = send ; source = origin ; root = root ; sizes = count-push ; pull = pull }
