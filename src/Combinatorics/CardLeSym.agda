{-# OPTIONS --safe --without-K #-}

-- The dart count between clusters is symmetric when no vertex lists a dart twice,
-- and the genus condition on a map yields the admissibility hypothesis
-- of the cluster-merging pipeline.
--
-- `ecount M m n` is the number of darts at `m` whose partner lies at `n`.
-- Flipping darts is a bijection between these darts and the darts at `n` whose
-- partner lies at `m`; two duplicate-free lists with the same members have the same length.
--
-- `adm-of-genus`: the word-form genus condition `Genus M out γ`
-- (`Combinatorics.CardLe`) implies `Adm γ (ecount M)`, the input of
-- `Combinatorics.ClusterDecay.Stages` (abc-lean `IsMapOfGenus.sum_min_le`
-- combined with `card_le`).  The word-form condition is the hypothesis; it is
-- not derived here from an Euler-genus rotation system.

open import Data.Nat.Base using (ℕ)
open import Relation.Binary using (DecidableEquality)

module Combinatorics.CardLeSym (nN : ℕ) {E : Set} (_≟E_ : DecidableEquality E) where

open import Data.Nat.Base as ℕ using (zero; suc; _≤_; z≤n; s≤s)
open import Data.Nat.Properties using (≤-antisym; +-suc; ≤-trans)
open import Data.Bool.Base using (Bool; true; false; not)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using (List; []; _∷_; _++_; length; map)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-map⁺; ∈-map⁻; ∈-∃++)
open import Data.List.Properties using (length-map; length-++)
open import Data.List.Relation.Unary.All using (All)
import Data.List.Relation.Unary.All as All
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.List.Relation.Unary.AllPairs using (_∷_; [])
open import Data.List.Relation.Unary.Unique.Propositional using (Unique)
open import Data.List.Relation.Unary.Unique.Propositional.Properties using (map⁺)
open import Data.List.Relation.Unary.Any.Properties using (++⁻; ++⁺ˡ; ++⁺ʳ)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Product.Base using (_×_; _,_; ∃₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)
open import Relation.Nullary using (Dec; yes; no; does)
open import Function.Base using (_∘_)

open import Combinatorics.CardLe nN _≟E_
open import Combinatorics.ClusterMerge using (module Stage)
open Stage nN using (N; Mat)
open import Combinatorics.ClusterPairs nN using (adm-of-pairs)
open import Combinatorics.ClusterDecay nN using (Adm)
import Data.List.Membership.DecPropositional _≟D_ as Mem

------------------------------------------------------------------------
-- A duplicate-free list is no longer than a list containing its members

length-≤ : ∀ {A : Set} {xs ys : List A} → Unique xs → (∀ {x} → x ∈ xs → x ∈ ys) →
           length xs ≤ length ys
length-≤ {xs = []} u h = z≤n
length-≤ {xs = x ∷ xs} {ys} (px ∷ u) h with ∈-∃++ (h (here refl))
... | a , b , eq = subst (λ l → length (x ∷ xs) ≤ length l) (sym eq) (step a b eq)
  where
  step : ∀ a b → ys ≡ a ++ x ∷ b → length (x ∷ xs) ≤ length (a ++ x ∷ b)
  step a b eq = subst (length (x ∷ xs) ≤_)
    (sym (trans (length-++ a {x ∷ b}) (trans (+-suc (length a) (length b)) (cong suc (sym (length-++ a {b}))))))
    (s≤s (length-≤ u inside))
    where
    inside : ∀ {y} → y ∈ xs → y ∈ a ++ b
    inside {y} y∈ with ++⁻ a (subst (y ∈_) eq (h (there y∈)))
    ... | inj₁ ya = ++⁺ˡ ya
    ... | inj₂ (here refl) = ⊥-elim (All.lookup px y∈ refl)
    ... | inj₂ (there yb) = ++⁺ʳ a yb

length-unique : ∀ {A : Set} {xs ys : List A} → Unique xs → Unique ys →
                (∀ {x} → x ∈ xs → x ∈ ys) → (∀ {x} → x ∈ ys → x ∈ xs) →
                length xs ≡ length ys
length-unique ux uy f g = ≤-antisym (length-≤ ux f) (length-≤ uy g)

------------------------------------------------------------------------
-- Filtering keeps duplicate-freeness

filt-unique : ∀ q {l} → Unique l → Unique (filt q l)
filt-unique q {[]} u = []
filt-unique q {x ∷ l} (px ∷ u) = go (q x) refl
  where
  go : ∀ b → q x ≡ b → Unique (keep b x (filt q l))
  go true e = All.tabulate (λ m → λ { refl → All.lookup px (proj₁′ (filt-mem⁻ q l m)) refl }) ∷ filt-unique q u
    where proj₁′ = λ (p : _ × _) → Data.Product.Base.proj₁ p
  go false e = filt-unique q u

------------------------------------------------------------------------
-- Symmetry of the dart count

does-true : ∀ {A : Set} (q : Dec A) → A → does q ≡ true
does-true (yes _) _ = refl
does-true (no ¬p) p = ⊥-elim (¬p p)

fl-inj : ∀ {a b} → fl a ≡ fl b → a ≡ b
fl-inj {a} {b} p = trans (sym (fl-fl a)) (trans (cong fl p) (fl-fl b))

-- the darts at m with partner at n, flipped, are the darts at n with partner at m
ecount-sym : ∀ {M : N → List Dart} → (∀ v → Unique (M v)) → ∀ m n → ecount M m n ≡ ecount M n m
ecount-sym {M} U m n = trans (sym (length-map fl A)) (length-unique (map⁺ fl-inj (filt-unique _ (U m))) (filt-unique _ (U n)) fwd bwd)
  where
  A = filt (λ d → does (fl d Mem.∈? M n)) (M m)
  B = filt (λ d → does (fl d Mem.∈? M m)) (M n)
  fwd : ∀ {x} → x ∈ map fl A → x ∈ B
  fwd {x} m' with ∈-map⁻ fl m'
  ... | d , dA , refl with filt-mem⁻ _ (M m) dA
  ... | dm , qd = filt-mem⁺ _ (M n) (reflect (fl d Mem.∈? M n) qd) (does-true (fl (fl d) Mem.∈? M m) (subst (_∈ M m) (sym (fl-fl d)) dm))
  bwd : ∀ {x} → x ∈ B → x ∈ map fl A
  bwd {x} xB with filt-mem⁻ _ (M n) xB
  ... | xn , qx = subst (_∈ map fl A) (fl-fl x) (∈-map⁺ fl (filt-mem⁺ _ (M m) (reflect (fl x Mem.∈? M m) qx) (does-true (fl (fl x) Mem.∈? M n) (subst (_∈ M n) (sym (fl-fl x)) xn))))

------------------------------------------------------------------------
-- The admissibility input of the cluster pipeline

adm-of-genus : ∀ {M out γ} → (∀ v → Unique (M v)) → Genus M out γ → Adm γ (ecount M)
adm-of-genus {M} {out} {γ} U A = adm-of-pairs γ (ecount M) (ecount-sym U) (pair-bound A)
