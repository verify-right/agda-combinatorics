{-# OPTIONS --safe --without-K #-}
-- One merging stage of the planar separator argument, on the multigraph of clusters.
--
-- Source: Czygrinow–Hańćkowiak–Wawrzyniak, Fast distributed approximations in planar graphs (2008), as told in
-- Chang, Efficient distributed decomposition and routing algorithms in minor-free networks (2023), Lemma 4.2;
-- the Lean counterpart is `PlaneNet.card_cut_next_le`, `clusterMass_next_le` (abc-lean, SurfaceMap/Division.lean).
-- The states are clusters with a vertex count and a symmetric matrix of edge counts (`Combinatorics.ClusterStage`).
module Combinatorics.ClusterMerge where

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _≤_; _<_; z≤n; s≤s)
open import Data.Nat.Properties as ℕP using (*-comm; *-assoc; *-distribˡ-+; +-mono-≤; *-monoʳ-≤; *-monoˡ-≤; ≤-refl; ≤-trans; <⇒≤; <-irrefl; m≤m+n; m≤n+m; <-cmp; ≤-<-connex; <-≤-trans; n≤1+n)
open import Data.Nat.Solver using (module +-*-Solver)
open import Data.Fin.Base using (Fin; toℕ)
open import Data.Fin.Properties using (_≟_; toℕ-injective)
open import Data.Bool.Base using (Bool; true; false; _∧_; _∨_; not)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Nullary.Decidable using (does; yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; cong₂; sym; trans; subst; subst₂)
open import Relation.Binary.Definitions using (tri<; tri≈; tri>)
open import Function.Base using (_∘_)
open import Combinatorics.FinSum
open +-*-Solver

module Stage (nN : ℕ) where
  open import Combinatorics.ClusterStage nN public

  eqb : N → N → Bool
  eqb m n = does (m ≟ n)

  neb : N → N → Bool
  neb m n = not (eqb m n)

  eqb-true : ∀ {m n} → eqb m n ≡ true → m ≡ n
  eqb-true {m} {n} h with m ≟ n
  ... | yes p = p

  eqb-false : ∀ {m n} → eqb m n ≡ false → m ≡ n → ⊥
  eqb-false {m} {n} h p with m ≟ n
  ... | no np = np p

  eqb-refl : ∀ m → eqb m m ≡ true
  eqb-refl m with m ≟ m
  ... | yes _ = refl
  ... | no np = ⊥-elim (np refl)

  eqb-≡ : ∀ {m n} → m ≡ n → eqb m n ≡ true
  eqb-≡ {m} refl = eqb-refl m

  eqb-≢ : ∀ {m n} → (m ≡ n → ⊥) → eqb m n ≡ false
  eqb-≢ {m} {n} ne with m ≟ n
  ... | yes p = ⊥-elim (ne p)
  ... | no _ = refl

  -- Darts leaving a cluster, and the cut.
  out : Mat → N → ℕ
  out e m = ΣN λ n → b2n (neb m n) * e m n

  cut : Mat → ℕ
  cut e = cnt e neb

  cut-out : (e : Mat) → cut e ≡ ΣN (out e)
  cut-out e = refl

  mass : ℕ → (N → ℕ) → Mat → N → ℕ
  mass G vc e m = 4 * vc m + G * out e m

  -- The order of names at stage s: increasing at even stages, decreasing at odd stages.
  even? : ℕ → Bool
  even? zero = true
  even? (suc k) = not (even? k)

  Prec : ℕ → N → N → Set
  Prec s x y = (even? s ≡ true × toℕ x < toℕ y) ⊎ (even? s ≡ false × toℕ y < toℕ x)

  even-cases : ∀ s → even? s ≡ true ⊎ even? s ≡ false
  even-cases zero = inj₁ refl
  even-cases (suc k) with even-cases k
  ... | inj₁ h = inj₂ (cong not h)
  ... | inj₂ h = inj₁ (cong not h)

  -- Of two different names, one is ahead of the other at stage s or at stage s + 1.
  prec-one : (s : ℕ) {m n : N} → (m ≡ n → ⊥) → Prec s m n ⊎ Prec (suc s) m n
  prec-one s {m} {n} ne with <-cmp (toℕ m) (toℕ n) | even-cases s
  ... | tri< lt _ _ | inj₁ h = inj₁ (inj₁ (h , lt))
  ... | tri< lt _ _ | inj₂ h = inj₂ (inj₁ (cong not h , lt))
  ... | tri≈ _ e _ | _ = ⊥-elim (ne (toℕ-injective e))
  ... | tri> _ _ gt | inj₁ h = inj₂ (inj₂ (cong not h , gt))
  ... | tri> _ _ gt | inj₂ h = inj₁ (inj₂ (h , gt))

  Heavy : ℕ → (N → ℕ) → Mat → N → N → Set
  Heavy G vc e m n = mass G vc e m < 48 * G * e m n

  -- The joining rule of a stage: every cluster picks the last name, in the order of the stage, among its own
  -- and those of the heavy neighbours that stay.
  record Rule (G : ℕ) (vc : N → ℕ) (e : Mat) (s : ℕ) (next : N → N) : Set where
    field
      mem  : ∀ n → next n ≡ n ⊎ (next (next n) ≡ next n × Heavy G vc e n (next n))
      last : ∀ n m → (m ≡ n ⊎ (next m ≡ m × Heavy G vc e n m)) → Prec s (next n) m → ⊥

  module _ {G : ℕ} {vc : N → ℕ} {e : Mat} {s : ℕ} {next : N → N} (R : Rule G vc e s next) where
    open Rule R

    -- A cluster that moves joins a heavy neighbour that stays.
    moves-stay : ∀ n → (next n ≡ n → ⊥) → next (next n) ≡ next n × Heavy G vc e n (next n)
    moves-stay n mv with mem n
    ... | inj₁ p = ⊥-elim (mv p)
    ... | inj₂ q = q

    -- If m and n stay and n comes later, then 48 G e m n ≤ mass m.
    stay-light : ∀ {m n} → Prec s m n → next m ≡ m → next n ≡ n → 48 * G * e m n ≤ mass G vc e m
    stay-light {m} {n} p sm sn with ≤-<-connex (48 * G * e m n) (mass G vc e m)
    ... | inj₁ le = le
    ... | inj₂ lt = ⊥-elim (last m n (inj₂ (sn , lt)) (subst (λ x → Prec s x n) (sym sm) p))

  eq-dec : (m n : N) → (m ≡ n) ⊎ (m ≡ n → ⊥)
  eq-dec m n with m ≟ n
  ... | yes p = inj₁ p
  ... | no np = inj₂ np

  eqb-sym : ∀ m n → eqb m n ≡ eqb n m
  eqb-sym m n with m ≟ n | n ≟ m
  ... | yes _ | yes _ = refl
  ... | no _ | no _ = refl
  ... | yes p | no np = ⊥-elim (np (sym p))
  ... | no np | yes p = ⊥-elim (np (sym p))

  neb-sym : ∀ m n → neb m n ≡ neb n m
  neb-sym m n = cong not (eqb-sym m n)

  -- Sums with an indicator 0/1 weight: monotone in the weight.
  b2n-le : ∀ (b b' : Bool) (x : ℕ) → (b ≡ true → b' ≡ true) → b2n b * x ≤ b2n b' * x
  b2n-le true true x h = ≤-refl
  b2n-le true false x h with h refl
  ... | ()
  b2n-le false b' x h = z≤n

  module Merge {G : ℕ} {vc : N → ℕ} {e : Mat} (esym : ∀ m n → e m n ≡ e n m)
               {s : ℕ} {next : N → N} (R : Rule G vc e s next) where
    open Rule R

    e' : Mat
    e' = push next e

    vc' : N → ℕ
    vc' = pushV next vc

    -- Darts leaving the merged cluster n come from darts leaving a cluster m with next m = n.
    X : N → N → ℕ
    X n m = ΣN λ k → b2n (neb n (next k)) * e m k

    out-push : ∀ n → out e' n ≡ ΣN λ m → δ (next m) n * X n m
    out-push n = push-row next e neb n

    mass-push : ∀ n → mass G vc' e' n ≡ ΣN λ m → δ (next m) n * (4 * vc m + G * X n m)
    mass-push n = trans (cong₂ _+_ (sym (Σ-*ᴺ 4 (λ m → δ (next m) n * vc m))) (trans (cong (G *_) (out-push n)) (sym (Σ-*ᴺ G (λ m → δ (next m) n * X n m)))))
                        (trans (sym (Σ-+ (λ m → 4 * (δ (next m) n * vc m)) (λ m → G * (δ (next m) n * X n m)))) (Σ-cong λ m → eq3 (δ (next m) n) (vc m) (X n m)))
      where
        eq3 : ∀ d v x → 4 * (d * v) + G * (d * x) ≡ d * (4 * v + G * x)
        eq3 d v x = solve 4 (λ d v x g → con 4 :* (d :* v) :+ g :* (d :* x) := d :* (con 4 :* v :+ g :* x)) refl d v x G

    -- If next m = n, the darts leaving n after the merger that come from m leave m already.
    X-le : ∀ {m n} → next m ≡ n → X n m ≤ out e m
    X-le {m} {n} h = Σ-mono λ k → b2n-le (neb n (next k)) (neb m k) (e m k) (λ nb → back k nb)
      where
        back : ∀ k → neb n (next k) ≡ true → neb m k ≡ true
        back k nb with eqb m k in eq1
        ... | false = refl
        ... | true = ⊥-elim (⊥-case (subst (λ x → not x ≡ true) (eqb-≡ (sym nk)) nb))
          where nk : next k ≡ n
                nk = trans (cong next (sym (eqb-true eq1))) h
                ⊥-case : false ≡ true → ⊥
                ⊥-case ()

    mass-X : ∀ {m n} → next m ≡ n → 4 * vc m + G * X n m ≤ mass G vc e m
    mass-X nm = +-mono-≤ (≤-refl {4 * vc _}) (*-monoʳ-≤ G (X-le nm))

    private
      Term : N → N → ℕ
      Term n m = δ (next m) n * (4 * vc m + G * X n m)
      Bound : N → N → ℕ
      Bound n m = δ m n * mass G vc e n + 48 * G * (b2n (neb m n) * e m n)

      id1 : ∀ x → 1 * x ≡ x
      id1 = ℕP.*-identityˡ

      term-no : ∀ {n m} → (next m ≡ n → ⊥) → Term n m ≤ Bound n m
      term-no {n} {m} ne rewrite δ-≢ ne = z≤n

      term-same : ∀ {n m} → next m ≡ n → m ≡ n → Term n m ≤ Bound n m
      term-same {n} {m} nm refl rewrite δ-≡ nm | δ-≡ (refl {x = m}) | eqb-refl m =
        ≤-trans (ℕP.≤-reflexive (id1 _)) (≤-trans (mass-X nm) (≤-trans (ℕP.≤-reflexive (sym (id1 _))) (m≤m+n _ _)))

      term-other : ∀ {n m} → next m ≡ n → (m ≡ n → ⊥) → Term n m ≤ Bound n m
      term-other {n} {m} nm ne rewrite δ-≡ nm | δ-≢ ne | eqb-≢ ne = ≤-trans (ℕP.≤-reflexive (id1 _)) (≤-trans (mass-X nm) (≤-trans (<⇒≤ hv) fin))
        where
          mv : next m ≡ m → ⊥
          mv p = ne (trans (sym p) nm)
          hv : mass G vc e m < 48 * G * e m (next m)
          hv = proj₂ (moves-stay R m mv)
          fin : 48 * G * e m (next m) ≤ 0 * mass G vc e n + 48 * G * (1 * e m n)
          fin rewrite nm | id1 (e m n) = ≤-refl

    term-le : ∀ n m → Term n m ≤ Bound n m
    term-le n m with eq-dec (next m) n
    ... | inj₂ ne = term-no ne
    ... | inj₁ nm with eq-dec m n
    ...   | inj₁ mn = term-same nm mn
    ...   | inj₂ ne = term-other nm ne

    bound-sum : ∀ n → ΣN (Bound n) ≡ mass G vc e n + 48 * G * out e n
    bound-sum n = trans (Σ-+ (λ m → δ m n * mass G vc e n) (λ m → 48 * G * (b2n (neb m n) * e m n)))
      (cong₂ _+_ (Σ-δ (λ _ → mass G vc e n) n)
        (trans (Σ-*ᴺ (48 * G) (λ m → b2n (neb m n) * e m n))
               (cong (48 * G *_) (Σ-cong λ m → cong₂ _*_ (cong b2n (neb-sym m n)) (esym m n)))))

    -- In one stage the mass of a cluster grows by a factor of at most 49 = 1 + 48.
    mass-next-le : ∀ n → mass G vc' e' n ≤ 49 * mass G vc e n
    mass-next-le n = ≤-trans (ℕP.≤-reflexive (mass-push n))
      (≤-trans (Σ-mono (term-le n)) (≤-trans (ℕP.≤-reflexive (bound-sum n)) fin))
      where
        M = mass G vc e n
        GO≤ : G * out e n ≤ M
        GO≤ = m≤n+m _ _
        fin : M + 48 * G * out e n ≤ 49 * M
        fin = ≤-trans (+-mono-≤ (≤-refl {M}) (≤-trans (ℕP.≤-reflexive (ℕP.*-assoc 48 G (out e n))) (*-monoʳ-≤ 48 GO≤))) (ℕP.≤-reflexive (solve 1 (λ x → x :+ con 48 :* x := con 49 :* x) refl M))

  -- Pointwise facts about a merging of names `next` in which every cluster that moves joins one that stays.
  module Pointwise {next : N → N} (st : ∀ m → (next m ≡ m → ⊥) → next (next m) ≡ next m) where
    mv : N → Bool
    mv m = not (eqb (next m) m)

    b2n-≤1 : ∀ b → b2n b ≤ 1
    b2n-≤1 true = ≤-refl
    b2n-≤1 false = z≤n

    -- A cluster that moves is joined along one pair; the pair is cut before and, unless it joins, after.
    pw2 : ∀ m n → b2n (not (eqb (next m) (next n))) + b2n (mv m ∧ eqb n (next m)) + b2n (mv n ∧ eqb m (next n))
                  ≤ b2n (not (eqb m n))
    pw2 m n with eq-dec (next m) m | eq-dec (next n) n
    ... | inj₁ sm | inj₁ sn rewrite sm | sn | eqb-refl m | eqb-refl n =
          ℕP.≤-reflexive (trans (ℕP.+-identityʳ _) (ℕP.+-identityʳ _))
    ... | inj₂ nsm | inj₁ sn rewrite sn | eqb-refl n | eqb-≢ nsm with eq-dec n (next m)
    ...   | inj₁ p rewrite p | eqb-refl (next m) | eqb-≢ (λ q → nsm (sym q)) = ≤-refl
    ...   | inj₂ ne with eq-dec m n
    ...     | inj₁ refl = ⊥-elim (nsm sn)
    ...     | inj₂ mn rewrite eqb-≢ ne | eqb-≢ (λ q → ne (sym q)) | eqb-≢ mn = ≤-refl
    pw2 m n | inj₁ sm | inj₂ nsn rewrite sm | eqb-refl m | eqb-≢ nsn with eq-dec m (next n)
    ... | inj₁ p rewrite eqb-≡ p | eqb-≢ (λ q → nsn (trans (sym p) q)) = ≤-refl
    ... | inj₂ ne with eq-dec m n
    ...   | inj₁ q = ⊥-elim (nsn (trans (cong next (sym q)) (trans sm q)))
    ...   | inj₂ mn rewrite eqb-≢ ne | eqb-≢ mn = ≤-refl
    pw2 m n | inj₂ nsm | inj₂ nsn
      rewrite eqb-≢ nsm | eqb-≢ nsn
            | eqb-≢ {n} {next m} (λ p → nsn (trans (cong next p) (trans (st m nsm) (sym p))))
            | eqb-≢ {m} {next n} (λ p → nsm (trans (cong next p) (trans (st n nsn) (sym p)))) with eq-dec m n
    ... | inj₁ refl rewrite eqb-refl (next n) | eqb-refl n = ≤-refl
    ... | inj₂ mn rewrite eqb-≢ mn = ≤-trans (ℕP.≤-reflexive (trans (ℕP.+-identityʳ _) (ℕP.+-identityʳ _))) (b2n-≤1 _)

    bool3 : ∀ a b c → b2n (c ∧ (a ∨ b)) ≤ b2n (a ∧ c) + b2n (b ∧ c)
    bool3 true true true = s≤s z≤n
    bool3 true true false = z≤n
    bool3 true false true = ≤-refl
    bool3 true false false = z≤n
    bool3 false true true = ≤-refl
    bool3 false true false = z≤n
    bool3 false false true = z≤n
    bool3 false false false = z≤n

    pw1 : ∀ m n → b2n (not (eqb m n) ∧ (mv m ∨ mv n)) ≤ b2n (mv m ∧ not (eqb m n)) + b2n (mv n ∧ not (eqb n m))
    pw1 m n rewrite eqb-sym n m = bool3 (mv m) (mv n) (not (eqb m n))

  b2n-∧ : ∀ a b → b2n (a ∧ b) ≡ b2n a * b2n b
  b2n-∧ true b = sym (ℕP.*-identityˡ _)
  b2n-∧ false b = refl

  b2n-eqb : ∀ m n → b2n (eqb m n) ≡ δ m n
  b2n-eqb m n with eq-dec m n
  ... | inj₁ p rewrite eqb-≡ p = sym (δ-≡ p)
  ... | inj₂ np rewrite eqb-≢ np = sym (δ-≢ np)

  ΣΣ : (N → N → ℕ) → ℕ
  ΣΣ f = ΣN λ m → ΣN λ n → f m n

  ΣΣ-mono : {f g : N → N → ℕ} → (∀ m n → f m n ≤ g m n) → ΣΣ f ≤ ΣΣ g
  ΣΣ-mono h = Σ-mono λ m → Σ-mono λ n → h m n

  ΣΣ-cong : {f g : N → N → ℕ} → (∀ m n → f m n ≡ g m n) → ΣΣ f ≡ ΣΣ g
  ΣΣ-cong h = Σ-cong λ m → Σ-cong λ n → h m n

  ΣΣ-+ : (f g : N → N → ℕ) → ΣΣ (λ m n → f m n + g m n) ≡ ΣΣ f + ΣΣ g
  ΣΣ-+ f g = trans (Σ-cong λ m → Σ-+ (f m) (g m)) (Σ-+ (λ m → ΣN (f m)) (λ m → ΣN (g m)))

  ΣΣ-swap : (f : N → N → ℕ) → ΣΣ f ≡ ΣΣ (λ m n → f n m)
  ΣΣ-swap f = Σ-swap f

  -- Sums along one selected neighbour.
  sel-row : (b : Bool) (K : N → ℕ) (j : N) → ΣN (λ n → b2n b * (δ n j * K n)) ≡ b2n b * K j
  sel-row b K j = trans (Σ-*ᴺ (b2n b) (λ n → δ n j * K n)) (cong (b2n b *_) (Σ-δ K j))

  module CutNext {G : ℕ} {vc : N → ℕ} {e : Mat} (esym : ∀ m n → e m n ≡ e n m)
                 {s : ℕ} {next : N → N} (R : Rule G vc e s next) where
    st : ∀ m → (next m ≡ m → ⊥) → next (next m) ≡ next m
    st m mv = proj₁ (moves-stay R m mv)
    open Pointwise st

    SJ SMv : ℕ
    SJ = ΣN λ m → b2n (mv m) * e m (next m)
    SMv = ΣN λ m → b2n (mv m) * out e m

    -- Darts along which clusters move.
    J-sum : ΣΣ (λ m n → b2n (mv m ∧ eqb n (next m)) * e m n) ≡ SJ
    J-sum = Σ-cong λ m → trans (Σ-cong λ n → trans
        (cong (_* e m n) (trans (b2n-∧ (mv m) (eqb n (next m))) (cong (b2n (mv m) *_) (b2n-eqb n (next m)))))
        (ℕP.*-assoc (b2n (mv m)) (δ n (next m)) (e m n)))
      (sel-row (mv m) (λ n → e m n) (next m))

    J'-sum : ΣΣ (λ m n → b2n (mv n ∧ eqb m (next n)) * e m n) ≡ SJ
    J'-sum = trans (ΣΣ-swap _) (trans (ΣΣ-cong λ m n → cong (b2n (mv m ∧ eqb n (next m)) *_) (esym n m)) J-sum)

    Mv-sum : ΣΣ (λ m n → b2n (mv m ∧ not (eqb m n)) * e m n) ≡ SMv
    Mv-sum = Σ-cong λ m → trans (Σ-cong λ n → trans (cong (_* e m n) (b2n-∧ (mv m) (not (eqb m n)))) (ℕP.*-assoc (b2n (mv m)) _ _))
      (Σ-*ᴺ (b2n (mv m)) (λ n → b2n (neb m n) * e m n))

    Mv'-sum : ΣΣ (λ m n → b2n (mv n ∧ not (eqb n m)) * e m n) ≡ SMv
    Mv'-sum = trans (ΣΣ-swap _) (trans (ΣΣ-cong λ m n → cong (b2n (mv m ∧ not (eqb m n)) *_) (esym n m)) Mv-sum)

    moved : ℕ
    moved = cnt e (λ m n → not (eqb m n) ∧ (mv m ∨ mv n))

    -- At most two darts leave a cluster that moves for each dart that it moves along.
    moved-le : moved ≤ SMv + SMv
    moved-le = ≤-trans (ΣΣ-mono λ m n → *-monoˡ-≤ (e m n) (pw1 m n))
      (ℕP.≤-reflexive (trans (ΣΣ-cong λ m n → ℕP.*-distribʳ-+ (e m n) (b2n (mv m ∧ not (eqb m n))) (b2n (mv n ∧ not (eqb n m))))
         (trans (ΣΣ-+ (λ m n → b2n (mv m ∧ not (eqb m n)) * e m n) (λ m n → b2n (mv n ∧ not (eqb n m)) * e m n))
           (cong₂ _+_ Mv-sum Mv'-sum))))

    -- The pairs that become uncut or move along: cut after + 2 SJ ≤ cut before.
    joined-le : cut (push next e) + (SJ + SJ) ≤ cut e
    joined-le = ≤-trans (ℕP.≤-reflexive eq) (ΣΣ-mono λ m n → *-monoˡ-≤ (e m n) (pw2 m n))
      where
        A J J' : N → N → ℕ
        A m n = b2n (not (eqb (next m) (next n)))
        J m n = b2n (mv m ∧ eqb n (next m))
        J' m n = b2n (mv n ∧ eqb m (next n))
        eq : cut (push next e) + (SJ + SJ) ≡ ΣΣ (λ m n → (A m n + J m n + J' m n) * e m n)
        eq = trans (cong₂ _+_ (push-cnt next e neb) (cong₂ _+_ (sym J-sum) (sym J'-sum)))
             (trans (sym (ℕP.+-assoc (ΣΣ (λ m n → A m n * e m n)) (ΣΣ (λ m n → J m n * e m n)) (ΣΣ (λ m n → J' m n * e m n))))
             (trans (cong (_+ ΣΣ (λ m n → J' m n * e m n)) (sym (ΣΣ-+ (λ m n → A m n * e m n) (λ m n → J m n * e m n))))
             (trans (sym (ΣΣ-+ (λ m n → A m n * e m n + J m n * e m n) (λ m n → J' m n * e m n)))
               (ΣΣ-cong λ m n → sym (trans (ℕP.*-distribʳ-+ (e m n) (A m n + J m n) (J' m n)) (cong (_+ J' m n * e m n) (ℕP.*-distribʳ-+ (e m n) (A m n) (J m n))))))))

    -- A cluster that moves has fewer than 48 e m (next m) darts leaving it, as it is lighter than 48 G e m (next m).
    out-heavy : ∀ m → (next m ≡ m → ⊥) → out e m < 48 * e m (next m)
    out-heavy m nsm = ℕP.*-cancelˡ-< G (out e m) (48 * e m (next m))
      (ℕP.≤-<-trans (m≤n+m _ _) (subst (mass G vc e m <_) (solve 2 (λ g y → con 48 :* g :* y := g :* (con 48 :* y)) refl G (e m (next m))) hv))
      where hv = proj₂ (moves-stay R m nsm)

    moves-le : SMv ≤ 48 * SJ
    moves-le = ≤-trans (Σ-mono λ m → row m) (ℕP.≤-reflexive (Σ-*ᴺ 48 (λ m → b2n (mv m) * e m (next m))))
      where
        row : ∀ m → b2n (mv m) * out e m ≤ 48 * (b2n (mv m) * e m (next m))
        row m with eq-dec (next m) m
        ... | inj₁ sm rewrite sm | eqb-refl m = z≤n
        ... | inj₂ nsm rewrite eqb-≢ nsm = one {out e m} {e m (next m)} (out-heavy m nsm)
          where
            one : ∀ {a b} → a < 48 * b → 1 * a ≤ 48 * (1 * b)
            one {a} {b} h = subst₂ _≤_ (sym (ℕP.*-identityˡ a)) (cong (48 *_) (sym (ℕP.*-identityˡ b))) (<⇒≤ h)

    -- One stage removes at least 1/48 of the darts between two different clusters of which at least one moves.
    cut-next : 48 * cut (push next e) + moved ≤ 48 * cut e
    cut-next = ≤-trans (+-mono-≤ (≤-refl {48 * cut (push next e)}) (≤-trans moved-le (+-mono-≤ moves-le moves-le)))
      (≤-trans (ℕP.≤-reflexive (solve 2 (λ c j → con 48 :* c :+ (con 48 :* j :+ con 48 :* j) := con 48 :* (c :+ (j :+ j))) refl (cut (push next e)) SJ))
        (*-monoʳ-≤ 48 joined-le))
