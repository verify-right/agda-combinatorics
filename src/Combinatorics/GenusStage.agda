{-# OPTIONS --safe --without-K #-}

-- Realise a simultaneous merge on genus maps. Every source either
-- stays or has a dart to its fixed target. Process the sources in any
-- order, allowing repetitions. The endpoints of each pending edge are
-- still fixed by the partial merge, so its count cannot have decreased.
-- Related to PlaneNet.isConnected_cluster and card_cut_add_two_le in
-- https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ForMathlib/Combinatorics/SurfaceMap/Division.lean

open import Data.Nat.Base using (ℕ)
open import Relation.Binary using (DecidableEquality)
module Combinatorics.GenusStage (nN : ℕ) {E : Set} (_≟E_ : DecidableEquality E) where

open import Data.Nat.Base using (_<_; _≤_; _+_; _*_; _<ᵇ_; zero; suc; z≤n; s≤s)
open import Data.Nat.Properties using (<-≤-trans; *-zeroʳ)
open import Data.Bool.Base using (true; _∧_)
open import Data.Empty using (⊥-elim)
open import Data.Fin.Properties using (_≟_)
open import Data.List.Base using (List; []; _∷_; _++_; allFin)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-∃++; ∈-allFin)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.List.Relation.Unary.Unique.Propositional using (Unique)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Function.Base using (id; _∘_)
open import Relation.Nullary using (yes; no; does)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; cong; sym; trans; subst)

open import Combinatorics.ClusterMerge using (module Stage)
open Stage nN hiding (out; module Merge)
open import Combinatorics.ClusterDecay nN using (push-≥; Adm; Run)
open import Combinatorics.ClusterPush nN
open import Combinatorics.ClusterSplice nN _≟E_ using (Rows; Splice; identity; compose; rename; module Single)
open import Combinatorics.ClusterPartition nN using (module Fibres)
open import Combinatorics.CardLe nN _≟E_ using (Genus; Dart; _≟D_; fl; ecount; pos-filter; reflect)
open import Combinatorics.CardLeSym nN _≟E_ using (adm-of-genus)
open import Combinatorics.RetainedPair nN _≟E_ using (module One)
open import Combinatorics.FinSum using (Σ-cong)
open import Data.List.Membership.DecPropositional _≟D_ using (_∈?_)

record Realises (out : List Dart) (γ : ℕ) (e : Mat) : Set₁ where
  constructor realise
  field
    rows : N → List Dart
    unique : ∀ i → Unique (rows i)
    genus : Genus rows out γ
    exact : ∀ m n → ecount rows m n ≡ e m n

transport : ∀ {out γ e d} → Realises out γ e → (∀ m n → e m n ≡ d m n) → Realises out γ d
transport (realise M U g eq) p = realise M U g (λ m n → trans (eq m n) (p m n))

module Merge {out : List Dart} {γ : ℕ} (e : Mat) (f : N → N)
  (step : ∀ i → f i ≡ i ⊎ (f (f i) ≡ f i × 0 < e i (f i))) where

  private
    fixed : ∀ i → f (f i) ≡ f i
    fixed i with step i
    ... | inj₁ p = cong f p
    ... | inj₂ (p , _) = p

    record Partial (M : Rows) (xs : List N) : Set₁ where
      constructor partial
      field
        h : N → N
        valid : ∀ k → h k ≡ k ⊎ h k ≡ f k
        done : ∀ k → k ∈ xs → h k ≡ f k
        rep : Realises out γ (push h e)
        trace : Splice M (Realises.rows rep) h

    module Advance {M xs} (p : Partial M xs) (i : N) where
      open Partial p
      open Realises rep
      j = f i

      target : h j ≡ j
      target with valid j
      ... | inj₁ eq = eq
      ... | inj₂ eq = trans eq (fixed i)

      skip : h i ≡ j → Partial M (i ∷ xs)
      skip eq = partial h valid covered rep trace
        where
        covered : ∀ k → k ∈ (i ∷ xs) → h k ≡ f k
        covered _ (here refl) = eq
        covered k (there m) = done k m

      join : h i ≡ i → i ≢ j → ∀ x P Z Q W →
             rows i ≡ P ++ x ∷ Z → rows j ≡ Q ++ fl x ∷ W → Partial M (i ∷ xs)
      join hi ne x P Z Q W ei ej = partial (fN ∘ h) ok covered
        (realise M′ unique′ genus-retain counts)
        (compose trace (Single.single rows out γ unique genus i j ne x P Z Q W ei ej))
        where
        open One rows out γ unique genus i j ne x P Z Q W ei ej

        untouched : ∀ k → fN (f k) ≡ f k
        untouched k = fN-stay λ eq → ne (trans (sym eq) (trans (sym (fixed k)) (cong f eq)))

        processed : ∀ k → h k ≡ f k → fN (h k) ≡ f k
        processed k eq = trans (cong fN eq) (untouched k)

        moved : fN (h i) ≡ j
        moved = trans (cong fN hi) fN-i

        ok : ∀ k → fN (h k) ≡ k ⊎ fN (h k) ≡ f k
        ok k with valid k
        ... | inj₂ eq = inj₂ (processed k eq)
        ... | inj₁ eq with k ≟ i
        ...   | yes refl = inj₂ moved
        ...   | no ki = inj₁ (trans (cong fN eq) (fN-stay ki))

        covered : ∀ k → k ∈ (i ∷ xs) → fN (h k) ≡ f k
        covered _ (here refl) = moved
        covered k (there m) = processed k (done k m)

        counts : ∀ m n → ecount M′ m n ≡ push (fN ∘ h) e m n
        counts m n = trans (ecount-push m n)
          (trans (push-cong {f = fN} {g = fN} (λ _ → refl) exact m n) (push-comp fN h e m n))

      positive : ∀ {k} → 0 < k → (0 <ᵇ k) ≡ true
      positive {suc k} _ = refl

      witness : h i ≡ i → i ≢ j → 0 < ecount rows i j → Partial M (i ∷ xs)
      witness hi ne pos with pos-filter (λ d → does (fl d ∈? rows j)) (rows i) (positive pos)
      ... | x , m , q with ∈-∃++ m | ∈-∃++ (reflect (fl x ∈? rows j) q)
      ... | P , Z , ei | Q , W , ej = join hi ne x P Z Q W ei ej

      advance : Partial M (i ∷ xs)
      advance with valid i | step i
      ... | inj₂ done-i | _ = skip done-i
      ... | inj₁ hi | inj₁ ji = skip (trans hi (sym ji))
      ... | inj₁ hi | inj₂ (_ , pos) with i ≟ j
      ...   | yes eq = skip (trans hi eq)
      ...   | no ne = witness hi ne (subst (0 <_) (sym (exact i j))
        (<-≤-trans pos (push-≥ h e hi target)))

    process : (r : Realises out γ e) → ∀ xs → Partial (Realises.rows r) xs
    process r [] = partial id (λ _ → inj₁ refl) (λ _ ()) (transport r (λ m n → sym (push-id e m n)))
      (identity (Realises.rows r))
    process r (i ∷ xs) = Advance.advance (process r xs) i

    finish : ∀ {M} → Partial M (allFin nN) → Realises out γ (push f e)
    finish p = transport rep (push-cong {f = h} {g = f} {e = e} {d = e}
      (λ k → done k (∈-allFin k)) (λ _ _ → refl))
      where open Partial p

    finished : ∀ {M} (p : Partial M (allFin nN)) → Splice M (Realises.rows (finish p)) f
    finished p = rename (λ k → done k (∈-allFin k)) trace
      where open Partial p

  merge : Realises out γ e → Realises out γ (push f e)
  merge r = finish (process r (allFin nN))

  splice : ∀ r → Splice (Realises.rows r) (Realises.rows (merge r)) f
  splice r = finished (process r (allFin nN))

-- Transport along entrywise equality. No function extensionality is
-- needed for either the weighted hypotheses or the counted conclusion.
admissible : ∀ {out γ e} → Realises out γ e → Adm γ e
Adm.mul-le (admissible {γ = γ} {e = e} (realise M U g eq)) P w B r bound light =
  subst (λ c → r * c ≤ 12 * (ΣN w + γ * B)) counts
    (Adm.mul-le (adm-of-genus U g) P w B r bound λ m n ne pm pn →
      subst (λ c → r * c ≤ w m) (sym (eq m n)) (light m n ne pm pn))
  where
  R : Rel
  R m n = neb m n ∧ P m ∧ P n
  counts : cnt (ecount M) R ≡ cnt e R
  counts = Σ-cong λ m → Σ-cong λ n → cong (b2n (R m n) *_) (eq m n)

module Iterate (r : Run) (G : ℕ)
  (rule : ∀ s → Rule G (Run.vc r s) (Run.e r s) s (Run.nxt r s))
  {out γ} (initial : Realises out γ (Run.e0 r)) where
  open Run r

  private
    nonzero : ∀ {m k c} → m < k * c → 0 < c
    nonzero {m} {k} {zero} p with subst (m <_) (*-zeroʳ k) p
    ... | ()
    nonzero {c = suc _} _ = s≤s z≤n

    step : ∀ s i → nxt s i ≡ i ⊎ (nxt s (nxt s i) ≡ nxt s i × 0 < e s i (nxt s i))
    step s i with nxt s i ≟ i
    ... | yes eq = inj₁ eq
    ... | no ne = inj₂ (proj₁ h , nonzero {k = 48 * G} (proj₂ h))
      where h = moves-stay (rule s) i ne

  stage : ∀ s → Realises out γ (e s)
  stage zero = initial
  stage (suc s) = Merge.merge (e s) (nxt s) (step s) (stage s)

  stages-adm : ∀ s → Adm γ (e s)
  stages-adm s = admissible (stage s)

  -- One simultaneous pullback for the full history, including
  -- the original positions of the surviving nonempty rows.
  splice : ∀ s → Splice (Realises.rows initial) (Realises.rows (stage s)) (Fibres.name r s)
  splice zero = identity (Realises.rows initial)
  splice (suc s) = compose (splice s) (Merge.splice (e s) (nxt s) (step s) (stage s))
