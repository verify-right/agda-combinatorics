{-# OPTIONS --safe --without-K #-}

-- Count the actual ordered words of ClusterPorts. The total is the
-- original exposed-dart count. Each word has length at most the sum
-- of the degrees of the vertices of its fibre.

open import Data.Nat.Base using (ℕ)
open import Relation.Binary using (DecidableEquality)
module Combinatorics.ClusterPortCount (nN : ℕ) {E : Set} (_≟E_ : DecidableEquality E) where

open import Data.Nat.Base using (_*_; _≤_; suc; z≤n; s≤s)
open import Data.Nat.Properties using (≤-trans; ≤-reflexive; n≤1+n; *-monoʳ-≤; *-comm; *-identityʳ)
open import Data.Bool.Base using (Bool; true; false; not)
open import Data.List.Base using (List; length; []; _∷_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.List.Relation.Unary.Unique.Propositional using (Unique)
open import Data.Maybe.Base using (nothing; just)
open import Data.Product.Base using (_,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; sym; trans; subst)
open import Relation.Nullary using (yes; no)
open import Combinatorics.ClusterMerge using (module Stage)
open Stage nN using (N; ΣN; Σ-*ᴺ; pushV; eqb-≡; eqb-≢)
open import Combinatorics.FinSum using (Σ-fiber; Σ-cong; Σ-mono; δ)
open import Combinatorics.CardLe nN _≟E_ using (Genus; Dart; fl; _≟D_; filt; keep; module Bound)
open import Combinatorics.DartCounts nN _≟E_ using (module Count)
open import Combinatorics.ClusterSplice nN _≟E_ using (Splice; Rows; count)
open import Combinatorics.ClusterPorts nN _≟E_ using (module Patch)
open import Data.List.Membership.DecPropositional _≟D_ using (_∈?_)

module Words {M R : Rows} {f boundary γ}
  (t : Splice M R f) (u : ∀ i → Unique (R i))
  (old : Genus M boundary γ) (new : Genus R boundary γ) where
  open Splice t using (send; source; sizes)
  open Bound old (λ _ → true) using (colour; colour-in; colour-out)
  open Count old using (exposed; ports)
  private
    module P (k : N) = Patch t u new k

    test : N → Dart → Bool
    test k d = not (P.internal k d)

    hit : ∀ i d → d ∈ M i → test (f i) d ≡ exposed f i d
    hit i d m rewrite P.mem (f i) (send m) with colour (fl d) in eq
    ... | nothing with fl d ∈? R (f i)
    ...   | no _ = refl
    ...   | yes md with source md
    ...     | j , a , _ with trans (sym eq) (colour-in a)
    ...       | ()
    hit i d m | just j with fl d ∈? R (f i)
    ... | yes md = cong not (sym (eqb-≡ (Genus.uniq new md (send (colour-out eq)))))
    ... | no ne = cong not (sym (eqb-≢ λ p → ne
      (subst (λ z → fl d ∈ R z) (sym p) (send (colour-out eq)))))

    filter-eq : ∀ i l → (∀ {d} → d ∈ l → d ∈ M i) →
                filt (test (f i)) l ≡ filt (exposed f i) l
    filter-eq i [] _ = refl
    filter-eq i (d ∷ l) sub rewrite hit i d (sub (here refl)) =
      cong (keep (exposed f i d) d) (filter-eq i l (λ m → sub (there m)))

    short : ∀ p l → length (filt p l) ≤ length l
    short p [] = z≤n
    short p (d ∷ l) with p d
    ... | true = s≤s (short p l)
    ... | false = ≤-trans (short p l) (n≤1+n _)

  ordered : N → List Dart
  ordered = P.ordered

  total : ΣN (λ k → length (ordered k)) ≡ ports f
  total = trans (Σ-cong λ k → sizes (test k) k)
    (trans (Σ-fiber f (λ k → count (test k) M))
      (Σ-cong λ i → cong length (filter-eq i (M i) (λ m → m))))

  local-le : ∀ B → (∀ i → length (M i) ≤ B) → ∀ k →
             length (ordered k) ≤ B * pushV f (λ _ → 1) k
  local-le B deg k = ≤-trans (≤-reflexive (sizes (test k) k))
    (≤-trans (Σ-mono λ i → ≤-trans
      (*-monoʳ-≤ (δ (f i) k) (≤-trans (short (test k) (M i)) (deg i)))
      (≤-reflexive (trans (*-comm (δ (f i) k) B)
        (cong (B *_) (sym (*-identityʳ (δ (f i) k)))))))
      (≤-reflexive (Σ-*ᴺ B (λ i → δ (f i) k * 1))))
