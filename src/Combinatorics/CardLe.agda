{-# OPTIONS --safe --without-K #-}

-- Few pairs of neighbours in a map of small genus (Brooks' route).
--
-- A map on the vertices `Fin nN` is given by a list of darts at each vertex and a
-- list `out` of legs.  A dart is an edge `e` with an end `b : Bool`; its partner
-- flips the end.  `Genus M out γ` says that, for every group and every assignment
-- of group elements to darts with inverse values on partners, the word of `out`
-- is a product of conjugates of the words at the vertices, each taken once, and of
-- `γ` commutators (abc-lean `GenusLE`).  It also records that a dart lies at one
-- vertex only and that the partner of a leg lies at no vertex.
--
-- `pair-bound`: among the vertices with a property P there are at most
-- 12 (#P + γ) ordered pairs of different vertices joined by an edge
-- (abc-lean `IsMapOfGenus.card_le`).  The proof keeps the darts between two
-- different vertices with P, works in the free group on the darts and applies
-- the counting quasimorphism (`Combinatorics.CountingQuasimorphism`) to the words
-- at the vertices (`Combinatorics.Quasimorphism.sum-le`).
--
-- References: R. Brooks, Some remarks on bounded cohomology (1981);
-- Esperet, Lévêque, Combinatorics of graphs on surfaces (2021), §3.

open import Data.Nat.Base using (ℕ)
open import Relation.Binary using (DecidableEquality)

module Combinatorics.CardLe (nN : ℕ) {E : Set} (_≟E_ : DecidableEquality E) where

open import Data.Bool.Base using (Bool; true; false; not; _∧_)
open import Data.Bool.Properties using (not-involutive) renaming (_≟_ to _≟B_)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Fin.Properties using () renaming (_≟_ to _≟N_)
open import Data.Integer as ℤ using (ℤ; _+_; _-_; -_; +_; _*_)
open import Data.Integer.Properties as ℤₚ using ()
open import Data.List using (List; []; _∷_; _++_; length; map; reverse; allFin; tabulate)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-map⁺; ∈-map⁻; ∈-allFin)
open import Data.List.Properties using (length-map)
open import Data.List.Relation.Unary.All using (All) renaming (_∷_ to _∷ᵃ_; [] to []ᵃ)
open import Data.List.Relation.Unary.Any using (here; there)
import Data.List.Relation.Unary.Any.Properties as AnyP
import Data.List.Relation.Unary.All as All
import Data.List.Relation.Unary.All.Properties as AllP
open import Data.List.Relation.Unary.Unique.Propositional.Properties using (map⁺)
open import Data.Maybe.Base using (Maybe; just; nothing)
import Data.Maybe.Properties as MaybeP
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _≤_; _<ᵇ_)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂; ∃; Σ)
open import Relation.Binary.PropositionalEquality using (subst₂)
import Data.Product.Properties as ΣP
open import Function.Base using (_∘_; id)
open import Level using (0ℓ)
open import Algebra.Bundles using (Group)
open import Relation.Nullary using (Dec; yes; no; does)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; subst; cong₂)

open import Combinatorics.ClusterMerge using (module Stage)
open Stage nN using (N; Mat; ΣN; b2n; neb; eqb-true; eqb-≢; eqb-false)
open import Combinatorics.FinSum using (Σ-cong; Σ-0) renaming (Σ to Σ′)
open import Combinatorics.FinSelect
open import Combinatorics.Quasimorphism
  renaming (cnt to flagged)
open import Combinatorics.ClusterPairs nN using (Adjacent; PairBound)

------------------------------------------------------------------------
-- Darts and the free group on them

Dart : Set
Dart = E × Bool

fl : Dart → Dart
fl (e , b) = e , not b

fl-fl : ∀ d → fl (fl d) ≡ d
fl-fl (e , b) = cong (e ,_) (not-involutive b)

_≟D_ : DecidableEquality Dart
_≟D_ = ΣP.≡-dec _≟E_ _≟B_

_≟C_ : DecidableEquality (Maybe N)
_≟C_ = MaybeP.≡-dec _≟N_

import Combinatorics.FreeWord as FW
open import Data.List.Membership.DecPropositional _≟D_ using (_∈?_)
import Combinatorics.CountingQuasimorphism as CQ
open FW.Words _≟D_ fl fl-fl

-- the product of the values f d over a list of darts
wordG : (G : Group 0ℓ 0ℓ) → (Dart → Group.Carrier G) → List Dart → Group.Carrier G
wordG G f [] = Group.ε G
wordG G f (d ∷ l) = Group._∙_ G (f d) (wordG G f l)

record Genus (M : N → List Dart) (out : List Dart) (γ : ℕ) : Set₁ where
  field
    uniq  : ∀ {d u v} → d ∈ M u → d ∈ M v → u ≡ v
    leg   : ∀ {d v} → d ∈ out → fl d ∈ M v → ⊥
    genus : ∀ (G : Group 0ℓ 0ℓ) (f : Dart → Group.Carrier G) →
            (∀ d → Group._≈_ G (f (fl d)) (Group._⁻¹ G (f d))) →
            Decomposes G {N} (λ v → wordG G f (M v)) γ (allFin nN) (wordG G f out)

-- the darts of a list satisfying q
keep : Bool → Dart → List Dart → List Dart
keep true d r = d ∷ r
keep false d r = r

filt : (Dart → Bool) → List Dart → List Dart
filt q [] = []
filt q (d ∷ l) = keep (q d) d (filt q l)

-- the number of darts at m whose partner lies at n
ecount : (N → List Dart) → Mat
ecount M m n = length (filt (λ d → does (fl d ∈? M n)) (M m))

------------------------------------------------------------------------
-- small facts

reflect : ∀ {A : Set} (q : Dec A) → does q ≡ true → A
reflect (yes p) _ = p
reflect (no _) ()

neb-ne : ∀ {m n} → neb m n ≡ true → m ≡ n → ⊥
neb-ne {m} {n} h p = eqb-false (not-true h) p
  where not-true : ∀ {b} → not b ≡ true → b ≡ false
        not-true {false} _ = refl
        not-true {true} ()

ne-neb : ∀ {m n} → (m ≡ n → ⊥) → neb m n ≡ true
ne-neb ne = cong not (eqb-≢ ne)

b2n-bit : ∀ b → b2n b ≡ bit b
b2n-bit true = refl
b2n-bit false = refl

-- a property holding for the elements of a list, as a universal statement
all-of : ∀ {A : Set} {P : A → Set} {l : List A} → (∀ {x} → x ∈ l → P x) → All P l
all-of = All.tabulate

filt-mem⁻ : ∀ q l {d} → d ∈ filt q l → d ∈ l × q d ≡ true
filt-mem⁻ q [] ()
filt-mem⁻ q (x ∷ l) {d} m = go (q x) refl m
  where
  go : ∀ b → q x ≡ b → d ∈ keep b x (filt q l) → d ∈ x ∷ l × q d ≡ true
  go true e (here refl) = here refl , e
  go true e (there m') = let h , qd = filt-mem⁻ q l m' in there h , qd
  go false e m' = let h , qd = filt-mem⁻ q l m' in there h , qd

filt-mem⁺ : ∀ q l {d} → d ∈ l → q d ≡ true → d ∈ filt q l
filt-mem⁺ q (x ∷ l) {d} m qd = go (q x) refl m
  where
  go : ∀ b → q x ≡ b → d ∈ x ∷ l → d ∈ keep b x (filt q l)
  go true e (here refl) = here refl
  go true e (there m') = there (filt-mem⁺ q l m' qd)
  go false e (here refl) = ⊥-elim (bad (trans (sym e) qd))
    where bad : false ≡ true → ⊥
          bad ()
  go false e (there m') = filt-mem⁺ q l m' qd

filt-nil : ∀ q l → (∀ {d} → d ∈ l → q d ≡ false) → filt q l ≡ []
filt-nil q [] h = refl
filt-nil q (x ∷ l) h = go (q x) refl
  where
  go : ∀ b → q x ≡ b → keep b x (filt q l) ≡ []
  go true e = ⊥-elim (bad (trans (sym e) (h (here refl))))
    where bad : true ≡ false → ⊥
          bad ()
  go false e = filt-nil q l (λ m → h (there m))

pos-filter : ∀ (q : Dart → Bool) l → (0 <ᵇ length (filt q l)) ≡ true →
             ∃ λ d → d ∈ l × q d ≡ true
pos-filter q l h with pos-aux l h
  where
  pos-aux : ∀ l → (0 <ᵇ length (filt q l)) ≡ true → ∃ λ d → d ∈ filt q l
  pos-aux [] ()
  pos-aux (x ∷ l) h' = go (q x) refl h'
    where
    go : ∀ b → q x ≡ b → (0 <ᵇ length (keep b x (filt q l))) ≡ true → ∃ λ d → d ∈ keep b x (filt q l)
    go true e _ = x , here refl
    go false e h'' = pos-aux l h''
... | d , m = d , filt-mem⁻ q l m

------------------------------------------------------------------------
-- The proof for a fixed map and a fixed set P of vertices

module Bound {M : N → List Dart} {out : List Dart} {γ : ℕ} (A : Genus M out γ) (P : N → Bool) where
  open Genus A

  -- colour a dart by the vertex it lies at
  pickc : Bool → N → Maybe N → Maybe N
  pickc true v r = just v
  pickc false v r = r

  find : List N → Dart → Maybe N
  find [] d = nothing
  find (v ∷ vs) d = pickc (does (d ∈? M v)) v (find vs d)

  colour : Dart → Maybe N
  colour = find (allFin nN)

  find-complete : ∀ vs d v → v ∈ vs → d ∈ M v → find vs d ≡ just v
  find-complete [] d v () dv
  find-complete (w ∷ vs) d v v∈ dv = step (d ∈? M w) v∈
    where
    step : (q : Dec (d ∈ M w)) → v ∈ w ∷ vs → pickc (does q) w (find vs d) ≡ just v
    step (yes dw) _ = cong just (uniq dw dv)
    step (no ¬dw) (here refl) = ⊥-elim (¬dw dv)
    step (no ¬dw) (there r) = find-complete vs d v r dv

  find-sound : ∀ vs d v → find vs d ≡ just v → d ∈ M v
  find-sound [] d v ()
  find-sound (w ∷ vs) d v h = step (d ∈? M w) h
    where
    step : (q : Dec (d ∈ M w)) → pickc (does q) w (find vs d) ≡ just v → d ∈ M v
    step (yes dw) e = subst (λ t → d ∈ M t) (just-inj e) dw
      where just-inj : ∀ {x y : N} → just x ≡ just y → x ≡ y
            just-inj refl = refl
    step (no _) e = find-sound vs d v e

  colour-in : ∀ {d v} → d ∈ M v → colour d ≡ just v
  colour-in {d} {v} dv = find-complete (allFin nN) d v (∈-allFin v) dv

  colour-out : ∀ {d v} → colour d ≡ just v → d ∈ M v
  colour-out {d} {v} = find-sound (allFin nN) d v

  -- the darts kept: partners at two different vertices with P
  Kc : Maybe N → Maybe N → Bool
  Kc (just v) (just u) = P v ∧ (P u ∧ neb v u)
  Kc _ _ = false

  K : Dart → Bool
  K d = Kc (colour d) (colour (fl d))

  ∧-split : ∀ {a b} → a ∧ b ≡ true → a ≡ true × b ≡ true
  ∧-split {true} {true} _ = refl , refl

  false-or-true : ∀ b → (b ≡ true → ⊥) → b ≡ false
  false-or-true true h = ⊥-elim (h refl)
  false-or-true false h = refl

  K-intro : ∀ {d v u} → d ∈ M v → fl d ∈ M u → P v ≡ true → P u ≡ true → neb v u ≡ true → K d ≡ true
  K-intro dv du pv pu nb =
    trans (cong₂ Kc (colour-in dv) (colour-in du)) (cong₂ _∧_ pv (cong₂ _∧_ pu nb))


  K-elim : ∀ {d} → K d ≡ true →
           Σ N λ v → Σ N λ u → d ∈ M v × fl d ∈ M u × P v ≡ true × P u ≡ true × neb v u ≡ true
  K-elim {d} h = go (colour d) (colour (fl d)) refl refl h
    where
    go : ∀ a b → colour d ≡ a → colour (fl d) ≡ b → Kc a b ≡ true →
         Σ N λ v → Σ N λ u → d ∈ M v × fl d ∈ M u × P v ≡ true × P u ≡ true × neb v u ≡ true
    go (just v) (just u) ev eu k =
      let pv , r = ∧-split k ; pu , nb = ∧-split r
      in v , u , colour-out ev , colour-out eu , pv , pu , nb
    go (just _) nothing _ _ ()
    go nothing _ _ _ ()

  K-flip⁺ : ∀ {d} → K d ≡ true → K (fl d) ≡ true
  K-flip⁺ {d} h with K-elim h
  ... | v , u , dv , du , pv , pu , nb =
    K-intro du (subst (λ t → t ∈ M v) (sym (fl-fl d)) dv) pu pv
      (ne-neb {u} {v} (λ p → neb-ne {v} {u} nb (sym p)))

  K-flip : ∀ d → K (fl d) ≡ K d
  K-flip d = both (K (fl d)) (K d) (λ h → subst (λ t → K t ≡ true) (fl-fl d) (K-flip⁺ h)) K-flip⁺
    where
    both : ∀ a b → (a ≡ true → b ≡ true) → (b ≡ true → a ≡ true) → a ≡ b
    both true true _ _ = refl
    both true false h _ = sym (h refl)
    both false true _ h = h refl
    both false false _ _ = refl

  -- the free group on the darts, with the letter map: a dart is kept or dropped
  fsel : Bool → Dart → Σ (List Dart) Red
  fsel true d = d ∷ [] , sing
  fsel false d = [] , nil

  f : Dart → Σ (List Dart) Red
  f d = fsel (K d) d

  f-true : ∀ {d} → K d ≡ true → proj₁ (f d) ≡ d ∷ []
  f-true {d} e = subst (λ b → proj₁ (fsel b d) ≡ d ∷ []) (sym e) refl

  f-false : ∀ {d} → K d ≡ false → proj₁ (f d) ≡ []
  f-false {d} e = subst (λ b → proj₁ (fsel b d) ≡ []) (sym e) refl

  semi : ∀ d → proj₁ (f (fl d)) ≡ invL (proj₁ (f d))
  semi d = trans (cong (λ b → proj₁ (fsel b (fl d))) (K-flip d)) (go (K d))
    where go : ∀ b → proj₁ (fsel b (fl d)) ≡ invL (proj₁ (fsel b d))
          go true = refl
          go false = refl

  wordF : List Dart → Σ (List Dart) Red
  wordF = wordG FreeGroup f

  word-nil : ∀ l → (∀ {d} → d ∈ l → K d ≡ false) → proj₁ (wordF l) ≡ []
  word-nil [] h = refl
  word-nil (d ∷ l) h =
    trans (cong (λ t → mulL t (proj₁ (wordF l))) (f-false (h (here refl))))
          (word-nil l (λ m → h (there m)))

  Loopless : List Dart → Set
  Loopless ps = ∀ {d} → d ∈ ps → fl d ∈ ps → ⊥

  red-cons : ∀ {d} ps → Red ps → (∀ b ps' → ps ≡ b ∷ ps' → b ≡ fl d → ⊥) → Red (d ∷ ps)
  red-cons [] _ _ = sing
  red-cons (b ∷ ps') r h = cons (h b ps' refl) r

  word-filt : ∀ l → Loopless (filt K l) → proj₁ (wordF l) ≡ filt K l
  word-filt [] _ = refl
  word-filt (d ∷ l) lp = go (K d) refl lp
    where
    go : ∀ b → K d ≡ b → Loopless (keep b d (filt K l)) →
         proj₁ (wordF (d ∷ l)) ≡ keep b d (filt K l)
    go true e lp0 =
      trans (cong₂ mulL (f-true e) ih) (push-cons rd)
      where
      ih = word-filt l (λ m m' → lp0 (there m) (there m'))
      rd : Red (d ∷ filt K l)
      rd = red-cons (filt K l) (subst Red ih (proj₂ (wordF l)))
             (λ b ps' eq bb → lp0 (here refl)
               (there (subst (λ t → t ∈ filt K l) bb (subst (b ∈_) (sym eq) (here refl)))))
    go false e lp0 = trans (cong₂ mulL (f-false e) (word-filt l lp0)) refl

  loopless : ∀ v → Loopless (filt K (M v))
  loopless v {d} m m' with filt-mem⁻ K (M v) m | filt-mem⁻ K (M v) m'
  ... | dv , kd | fdv , _ with K-elim kd
  ... | v₁ , u₁ , dv₁ , fdu₁ , _ , _ , nb =
    neb-ne nb (trans (uniq dv₁ dv) (sym (uniq fdu₁ fdv)))

  drop-P : ∀ {d v} → d ∈ M v → P v ≡ false → K d ≡ false
  drop-P {d} {v} dv pf = false-or-true _ λ h → case h
    where
    case : K d ≡ true → ⊥
    case h with K-elim h
    ... | v₁ , _ , dv₁ , _ , pv₁ , _ =
      bad (trans (sym pf) (subst (λ t → P t ≡ true) (uniq dv₁ dv) pv₁))
      where bad : false ≡ true → ⊥
            bad ()

  out-drop : ∀ {d} → d ∈ out → K d ≡ false
  out-drop {d} m = false-or-true _ λ h → case (K-elim h)
    where case : Σ N (λ v → Σ N λ u → d ∈ M v × fl d ∈ M u × P v ≡ true × P u ≡ true × neb v u ≡ true) → ⊥
          case (_ , u , _ , du , _) = leg m du

  open CQ.Counting _≟D_ _≟C_ fl fl-fl colour using (ψ; countingQuasimorphism; card-colours-le)

  r : N → Σ (List Dart) Red
  r v = wordF (M v)

  r-filt : ∀ v → proj₁ (r v) ≡ filt K (M v)
  r-filt v = word-filt (M v) (loopless v)

  e : Mat
  e = ecount M

  adj-unpack : ∀ {v n} → Adjacent e P v n ≡ true →
               neb v n ≡ true × P v ≡ true × P n ≡ true × (0 <ᵇ e v n) ≡ true
  adj-unpack {v} {n} h =
    let nb , r1 = ∧-split {neb v n} {P v ∧ (P n ∧ (0 <ᵇ e v n))} h
        pv , r2 = ∧-split {P v} {P n ∧ (0 <ᵇ e v n)} r1
        pn , pos = ∧-split {P n} {0 <ᵇ e v n} r2
    in nb , pv , pn , pos

  -- the number of neighbours of v among the vertices with P is at most ψ of the word at v, plus one
  few : ∀ v → + ΣN (λ n → b2n (Adjacent e P v n)) ℤ.≤ ψ (filt K (M v)) + + b2n (P v)
  few v = go (P v) refl
    where
    pred : N → Bool
    pred = Adjacent e P v

    just-inj : ∀ {x y : N} → just x ≡ just y → x ≡ y
    just-inj refl = refl

    go : ∀ b → P v ≡ b → + ΣN (λ n → b2n (pred n)) ℤ.≤ ψ (filt K (M v)) + + b2n b
    go false pf = subst₂′
      where
      z : ΣN (λ n → b2n (pred n)) ≡ 0
      z = trans (Σ-cong {nN} (λ n → cong b2n (trans (cong (λ t → neb v n ∧ (t ∧ (P n ∧ (0 <ᵇ e v n)))) pf) (∧-zeroʳ′ (neb v n))))) (Σ-0 {nN})
        where ∧-zeroʳ′ : ∀ b → b ∧ false ≡ false
              ∧-zeroʳ′ true = refl
              ∧-zeroʳ′ false = refl
      subst₂′ : + ΣN (λ n → b2n (pred n)) ℤ.≤ ψ (filt K (M v)) + + 0
      subst₂′ = subst (λ t → + ΣN (λ n → b2n (pred n)) ℤ.≤ ψ t + + 0)
                  (sym (filt-nil K (M v) (λ m → drop-P m pf)))
                  (subst (λ t → + t ℤ.≤ + 0) (sym z) (ℤ.+≤+ ℕ.z≤n))
    go true pt = subst (λ t → + t ℤ.≤ ψ (filt K (M v)) + + 1) (sym hΣ) main
      where
      u0 = sel pred
      u = map just u0
      hΣ : ΣN (λ n → b2n (pred n)) ≡ length u
      hΣ = sym (trans (length-map just u0) (trans (sel-length pred) (Σ-cong {nN} (λ n → sym (b2n-bit (pred n))))))
      uq = map⁺ just-inj (sel-unique pred)
      l = filt K (M v)
      same : All (λ d → colour d ≡ just v) l
      same = all-of (λ {d} m → colour-in (proj₁ (filt-mem⁻ K (M v) m)))
      sub : ∀ {y} → y ∈ u → y ∈ map colour (invL l)
      sub {y} m with ∈-map⁻ just m
      ... | n , n∈ , refl with adj-unpack (sel-mem⁻ pred n∈)
      ... | nb , _ , pn , pos with pos-filter (λ d → does (fl d ∈? M n)) (M v) pos
      ... | d , dv , q =
        let fd = reflect (fl d ∈? M n) q
            dl = filt-mem⁺ K (M v) dv (K-intro dv fd pt pn nb)
        in subst (λ t → t ∈ map colour (invL l)) (colour-in fd)
             (∈-map⁺ colour (AnyP.reverse⁺ (∈-map⁺ fl dl)))
      main : + length u ℤ.≤ ψ l + + 1
      main = card-colours-le l same uq sub

  open import Data.Integer.Solver using (module +-*-Solver)
  open +-*-Solver using (solve; _:+_; _:*_; _:=_; _:-_; con)

  Q = countingQuasimorphism

  sumφ-tab : ∀ {m} (g : Fin m → N) →
             sum-φ FreeGroup Q r (tabulate g) ≡ Σℤ m (λ i → ψ (filt K (M (g i))))
  sumφ-tab {zero} g = refl
  sumφ-tab {suc m} g = cong₂ _+_ (cong ψ (r-filt (g zero))) (sumφ-tab (g ∘ suc))

  allP : All (λ v → P v ≡ false → proj₁ (r v) ≡ []) (allFin nN)
  allP = all-of (λ {v} _ pf → word-nil (M v) (λ m → drop-P m pf))

  c : ℕ
  c = ΣN (λ m → b2n (P m))

  c-cnt : flagged P (allFin nN) ≡ c
  c-cnt = trans (cnt-tab P id) (Σ-cong {nN} (λ m → sym (b2n-bit (P m))))

  arith : ∀ (c γ : ℕ) → (+ 0 + ((+ 3 * + c) + (+ 4 * + γ)) * + 3) + + c ℤ.≤ + 12 * (+ c + + γ)
  arith c γ = ℤₚ.0≤i-j⇒j≤i {i = + 12 * (+ c + + γ)} {j = (+ 0 + ((+ 3 * + c) + (+ 4 * + γ)) * + 3) + + c} (subst (+ 0 ℤ.≤_) (sym eq) n0)
    where
    n0 : + 0 ℤ.≤ + c + + c
    n0 = ℤₚ.+-mono-≤ (ℤ.+≤+ (ℕ.z≤n {c})) (ℤ.+≤+ (ℕ.z≤n {c}))
    eq : (+ 12 * (+ c + + γ)) - ((+ 0 + ((+ 3 * + c) + (+ 4 * + γ)) * + 3) + + c) ≡ + c + + c
    eq = solve 2 (λ c γ → (con (+ 12) :* (c :+ γ)) :- ((con (+ 0) :+ ((con (+ 3) :* c) :+ (con (+ 4) :* γ)) :* con (+ 3)) :+ c) := c :+ c) refl (+ c) (+ γ)

  -- ordered pairs of different adjacent vertices with P: at most 12 (#P + γ)
  pair-count : ΣN (λ m → ΣN λ n → b2n (Adjacent e P m n)) ≤ 12 ℕ.* (c ℕ.+ γ)
  pair-count = ℤ.drop‿+≤+ (subst (λ t → + X ℤ.≤ t) (sym cast) total)
    where
    X = ΣN (λ m → ΣN λ n → b2n (Adjacent e P m n))
    dec = genus FreeGroup f semi
    sl : sum-φ FreeGroup Q r (allFin nN) ℤ.≤ ψ (proj₁ (wordF out)) + ((+ 3 * + flagged P (allFin nN)) + (+ 4 * + γ)) * + 3
    sl = sum-le FreeGroup Q {T = P} allP dec
    wout : proj₁ (wordF out) ≡ []
    wout = word-nil out out-drop
    sl′ : sum-φ FreeGroup Q r (allFin nN) ℤ.≤ + 0 + ((+ 3 * + c) + (+ 4 * + γ)) * + 3
    sl′ = subst₂ (λ (a : List Dart) (b : ℕ) → sum-φ FreeGroup Q r (allFin nN) ℤ.≤ ψ a + ((+ 3 * + b) + (+ 4 * + γ)) * + 3) wout c-cnt sl
    stepB : + X ℤ.≤ sum-φ FreeGroup Q r (allFin nN) + + c
    stepB = subst₂ (λ (a b : ℤ) → a ℤ.≤ b)
              (sym (Σℤ-+ℕ (λ m → ΣN λ n → b2n (Adjacent e P m n))))
              (trans (Σℤ-+ (λ m → ψ (filt K (M m))) (λ m → + b2n (P m))) (cong₂ _+_ (sym (sumφ-tab id)) (sym (Σℤ-+ℕ (λ m → b2n (P m))))))
              (Σℤ-mono few)
    stepC : sum-φ FreeGroup Q r (allFin nN) + + c ℤ.≤ (+ 0 + ((+ 3 * + c) + (+ 4 * + γ)) * + 3) + + c
    stepC = ℤₚ.+-monoˡ-≤ (+ c) sl′
    total : + X ℤ.≤ + 12 * (+ c + + γ)
    total = ℤₚ.≤-trans stepB (ℤₚ.≤-trans stepC (arith c γ))
    cast : + (12 ℕ.* (c ℕ.+ γ)) ≡ + 12 * (+ c + + γ)
    cast = trans (ℤₚ.pos-* 12 (c ℕ.+ γ)) (cong (+ 12 *_) (ℤₚ.pos-+ c γ))

-- The pair bound for the matrix of dart counts.
pair-bound : ∀ {M out γ} → Genus M out γ → PairBound γ (ecount M)
pair-bound A = record { pairs-le = λ P → Bound.pair-count A P }
