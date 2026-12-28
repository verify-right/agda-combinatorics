{-# OPTIONS --safe --without-K #-}
-- Two merging stages shrink the cut: 96·G·cut(s+2) ≤ 95·G·cut(s) + 4V + γB.
--
-- Source: Czygrinow–Hańćkowiak–Wawrzyniak, Fast distributed approximations in planar graphs (2008), as told in
-- Chang, Efficient distributed decomposition and routing algorithms in minor-free networks (2023), Lemma 4.2;
-- the Lean counterparts are `PlaneNet.card_cut_add_two_le`, `clusterMass_le`, `card_cut_le`
-- (abc-lean, SurfaceMap/Division.lean).
--
-- The geometry enters through one interface, `Adm`: the weighted pair bound `mul_dartCount_le`. A run is a
-- sequence of stages on an initial cluster matrix, each stage obeying the joining rule of `ClusterMerge`.
open import Data.Nat.Base using (ℕ)

module Combinatorics.ClusterDecay (nN : ℕ) where

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _^_; _≤_; _<_; z≤n; s≤s)
open import Data.Nat.Properties as ℕP using (*-monoʳ-≤; *-monoˡ-≤; +-mono-≤; ≤-refl; ≤-trans; m≤m+n; m≤n+m; n≤1+n)
open import Data.Nat.Solver using (module +-*-Solver)
open import Data.Bool.Base using (Bool; true; false; _∧_; _∨_; not)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; cong₂; sym; trans; subst)
open import Combinatorics.FinSum
open import Combinatorics.GeometricDecay using (decay-final-upto)
open import Combinatorics.ClusterMerge using (module Stage)
open Stage nN
open +-*-Solver
open ℕP.≤-Reasoning

-- The weighted pair bound for a cluster matrix of genus at most γ: if r times the number of edges between two
-- different clusters with the property P is at most the weight of the first, then r times the number of darts
-- between such clusters is at most 12 (Σ w + γ B). (Lean `IsMapOfGenus.mul_dartCount_le`.)
record Adm (γ : ℕ) (e : Mat) : Set where
  field
    mul-le : ∀ (P : N → Bool) (w : N → ℕ) (B r : ℕ) → (∀ n → w n ≤ B) →
             (∀ m n → (m ≡ n → ⊥) → P m ≡ true → P n ≡ true → r * e m n ≤ w m) →
             r * cnt e (λ m n → neb m n ∧ P m ∧ P n) ≤ 12 * (ΣN w + γ * B)

-- The pushforward of a symmetric matrix is symmetric.
module PushSym (f : N → N) (e : Mat) (esym : ∀ m n → e m n ≡ e n m) where
  Dbl : N → N → ℕ
  Dbl m' n' = ΣN λ m → ΣN λ n → δ (f m) m' * (δ (f n) n' * e m n)

  push-Dbl : ∀ m' n' → push f e m' n' ≡ Dbl m' n'
  push-Dbl m' n' = Σ-cong λ m → sym (Σ-*ᴺ (δ (f m) m') (λ n → δ (f n) n' * e m n))

  swap3 : ∀ a b c → a * (b * c) ≡ b * (a * c)
  swap3 = solve 3 (λ a b c → a :* (b :* c) := b :* (a :* c)) refl

  Dbl-sym : ∀ m' n' → Dbl m' n' ≡ Dbl n' m'
  Dbl-sym m' n' = trans (Σ-swap (λ m n → δ (f m) m' * (δ (f n) n' * e m n)))
    (Σ-cong λ n → Σ-cong λ m → trans (swap3 (δ (f m) m') (δ (f n) n') (e m n)) (cong (δ (f n) n' *_) (cong (δ (f m) m' *_) (esym m n))))

  push-sym : ∀ m n → push f e m n ≡ push f e n m
  push-sym m n = trans (push-Dbl m n) (trans (Dbl-sym m n) (sym (push-Dbl n m)))

open PushSym using (push-sym)

-- A run: an initial state and the joining map of every stage; the state after s stages is derived.
record Run : Set where
  field
    vc0 : N → ℕ
    e0  : Mat
    nxt : ℕ → N → N

  vc : ℕ → N → ℕ
  vc zero = vc0
  vc (suc s) = pushV (nxt s) (vc s)

  e : ℕ → Mat
  e zero = e0
  e (suc s) = push (nxt s) (e s)

  V : ℕ
  V = ΣN vc0

  vc-total : ∀ s → ΣN (vc s) ≡ V
  vc-total zero = refl
  vc-total (suc s) = trans (pushV-total (nxt s) (vc s)) (vc-total s)

∧-split : ∀ {a b : Bool} → a ∧ b ≡ true → a ≡ true × b ≡ true
∧-split {true} {true} h = refl , refl

∧-join : ∀ {a b : Bool} → a ≡ true → b ≡ true → a ∧ b ≡ true
∧-join refl refl = refl

-- The total mass of the clusters is 4 V + G cut.
total-mass : (G : ℕ) (vc : N → ℕ) (e : Mat) → ΣN (mass G vc e) ≡ 4 * ΣN vc + G * cut e
total-mass G vc e = trans (Σ-+ (λ m → 4 * vc m) (λ m → G * out e m))
  (cong₂ _+_ (Σ-*ᴺ 4 vc) (Σ-*ᴺ G (out e)))

-- The pushforward does not lose darts between clusters that stay.
push-≥ : (f : N → N) (e : Mat) {m n : N} → f m ≡ m → f n ≡ n → e m n ≤ push f e m n
push-≥ f e {m} {n} fm fn = begin
  e m n                      ≡⟨ sym (ℕP.*-identityˡ _) ⟩
  1 * e m n                  ≡⟨ cong (_* e m n) (sym (δ-≡ fn)) ⟩
  δ (f n) n * e m n          ≤⟨ Σ-≥ (λ n' → δ (f n') n * e m n') n ⟩
  S                          ≡⟨ sym (ℕP.*-identityˡ _) ⟩
  1 * S                      ≡⟨ cong (_* S) (sym (δ-≡ fm)) ⟩
  δ (f m) m * S              ≤⟨ Σ-≥ (λ m' → δ (f m') m * ΣN λ n' → δ (f n') n * e m' n') m ⟩
  push f e m n               ∎
  where S = ΣN λ n' → δ (f n') n * e m n'

-- The arithmetic of two stages, with the counts as variables.
-- c0, c1, c2: cuts; m0, m1: darts that move at the first and at the second stage; k: darts between
-- clusters that stay; W: the total weight.
two-stage-arith : (G V γ B c0 c1 c2 m0 m1 k W : ℕ) →
  48 * c1 + m0 ≤ 48 * c0 → 48 * c2 + m1 ≤ 48 * c1 → c0 ≤ m0 + m1 + k →
  48 * G * k ≤ 12 * (W + γ * (B + B)) → W ≤ 2 * (4 * V + G * c0) →
  96 * (G * c2) ≤ 95 * (G * c0) + (4 * V + γ * B)
two-stage-arith G V γ B c0 c1 c2 m0 m1 k W s1 s2 cov sp wt = ℕP.+-cancelʳ-≤ (2 * (G * c0)) _ _ final
  where
    a : 48 * c2 + c0 ≤ 48 * c0 + k
    a = begin
      48 * c2 + c0               ≤⟨ +-mono-≤ (≤-refl {48 * c2}) cov ⟩
      48 * c2 + (m0 + m1 + k)    ≡⟨ solve 5 (λ x y z u v → x :+ (y :+ z :+ u) := (x :+ z) :+ y :+ u) refl (48 * c2) m0 m1 k 0 ⟩
      (48 * c2 + m1) + m0 + k    ≤⟨ +-mono-≤ (+-mono-≤ s2 (≤-refl {m0})) (≤-refl {k}) ⟩
      48 * c1 + m0 + k           ≤⟨ +-mono-≤ s1 (≤-refl {k}) ⟩
      48 * c0 + k                ∎
    b : 24 * (2 * (G * k)) ≤ 24 * (4 * V + G * c0 + γ * B)
    b = begin
      24 * (2 * (G * k))                      ≡⟨ solve 3 (λ g k' _ → con 24 :* (con 2 :* (g :* k')) := con 48 :* g :* k') refl G k 0 ⟩
      48 * G * k                              ≤⟨ sp ⟩
      12 * (W + γ * (B + B))                  ≤⟨ *-monoʳ-≤ 12 (+-mono-≤ wt (≤-refl {γ * (B + B)})) ⟩
      12 * (2 * (4 * V + G * c0) + γ * (B + B)) ≡⟨ solve 5 (λ v g c γ' b → con 12 :* (con 2 :* (con 4 :* v :+ g :* c) :+ γ' :* (b :+ b)) := con 24 :* (con 4 :* v :+ g :* c :+ γ' :* b)) refl V G c0 γ B ⟩
      24 * (4 * V + G * c0 + γ * B)           ∎
    b' : 2 * (G * k) ≤ 4 * V + G * c0 + γ * B
    b' = ℕP.*-cancelˡ-≤ 24 b
    c : 2 * G * (48 * c2 + c0) ≤ 2 * G * (48 * c0 + k)
    c = *-monoʳ-≤ (2 * G) a
    final : 96 * (G * c2) + 2 * (G * c0) ≤ 95 * (G * c0) + (4 * V + γ * B) + 2 * (G * c0)
    final = begin
      96 * (G * c2) + 2 * (G * c0)   ≡⟨ solve 3 (λ g x y → con 96 :* (g :* x) :+ con 2 :* (g :* y) := con 2 :* g :* (con 48 :* x :+ y)) refl G c2 c0 ⟩
      2 * G * (48 * c2 + c0)         ≤⟨ c ⟩
      2 * G * (48 * c0 + k)          ≡⟨ solve 3 (λ g x y → con 2 :* g :* (con 48 :* x :+ y) := con 96 :* (g :* x) :+ con 2 :* (g :* y)) refl G c0 k ⟩
      96 * (G * c0) + 2 * (G * k)    ≤⟨ +-mono-≤ (≤-refl {96 * (G * c0)}) b' ⟩
      96 * (G * c0) + (4 * V + G * c0 + γ * B) ≡⟨ solve 4 (λ g c v x → con 96 :* (g :* c) :+ (con 4 :* v :+ g :* c :+ x) := con 95 :* (g :* c) :+ (con 4 :* v :+ x) :+ con 2 :* (g :* c)) refl G c0 V (γ * B) ⟩
      95 * (G * c0) + (4 * V + γ * B) + 2 * (G * c0) ∎

-- Counting is subadditive in the relation.
cnt-cover : (e : Mat) (R R1 R2 R3 : Rel) →
            (∀ m n → b2n (R m n) ≤ b2n (R1 m n) + b2n (R2 m n) + b2n (R3 m n)) →
            cnt e R ≤ cnt e R1 + cnt e R2 + cnt e R3
cnt-cover e R R1 R2 R3 h = begin
  cnt e R                                                  ≤⟨ ΣΣ-mono (λ m n → *-monoˡ-≤ (e m n) (h m n)) ⟩
  ΣΣ (λ m n → (b2n (R1 m n) + b2n (R2 m n) + b2n (R3 m n)) * e m n)
     ≡⟨ ΣΣ-cong (λ m n → trans (ℕP.*-distribʳ-+ (e m n) (b2n (R1 m n) + b2n (R2 m n)) (b2n (R3 m n)))
                         (cong (_+ b2n (R3 m n) * e m n) (ℕP.*-distribʳ-+ (e m n) (b2n (R1 m n)) (b2n (R2 m n))))) ⟩
  ΣΣ (λ m n → b2n (R1 m n) * e m n + b2n (R2 m n) * e m n + b2n (R3 m n) * e m n)
     ≡⟨ trans (ΣΣ-+ (λ m n → b2n (R1 m n) * e m n + b2n (R2 m n) * e m n) (λ m n → b2n (R3 m n) * e m n))
              (cong (_+ cnt e R3) (ΣΣ-+ (λ m n → b2n (R1 m n) * e m n) (λ m n → b2n (R2 m n) * e m n))) ⟩
  cnt e R1 + cnt e R2 + cnt e R3 ∎

module Stages (r : Run) (G γ : ℕ)
              (rule : ∀ s → Rule G (Run.vc r s) (Run.e r s) s (Run.nxt r s))
              (esym0 : ∀ m n → Run.e0 r m n ≡ Run.e0 r n m)
              (adm : ∀ s → Adm γ (Run.e r s)) where
  open Run r

  esym : ∀ s m n → e s m n ≡ e s n m
  esym zero = esym0
  esym (suc s) = push-sym (nxt s) (e s) (esym s)

  cutS : ℕ → ℕ
  cutS s = cut (e s)

  massS : ℕ → N → ℕ
  massS s = mass G (vc s) (e s)

  total : ∀ s → ΣN (massS s) ≡ 4 * V + G * cutS s
  total s = trans (total-mass G (vc s) (e s)) (cong (λ x → 4 * x + G * cut (e s)) (vc-total s))

  -- Darts between different clusters of which at least one moves at the stage s.
  mov : ℕ → Rel
  mov s m n = neb m n ∧ (not (eqb (nxt s m) m) ∨ not (eqb (nxt s n) n))

  shrinks : ∀ s → 48 * cutS (suc s) + cnt (e s) (mov s) ≤ 48 * cutS s
  shrinks s = CutNext.cut-next (esym s) (rule s)

  smaller : ∀ s → cutS (suc s) ≤ cutS s
  smaller s = ℕP.*-cancelˡ-≤ 48 (≤-trans (m≤m+n _ _) (shrinks s))

  -- A cluster stays at the stages s and s + 1.
  Stays : ℕ → N → Bool
  Stays s n = eqb (nxt s n) n ∧ eqb (nxt (suc s) n) n

  Kept : ℕ → Rel
  Kept s m n = neb m n ∧ Stays s m ∧ Stays s n

  -- Every cut dart moves at the first stage, moves at the second, or lies between clusters that stay.
  pc : ∀ s m n → b2n (neb m n) ≤ b2n (mov s m n) + b2n (mov (suc s) (nxt s m) (nxt s n)) + b2n (Kept s m n)
  pc s m n with eq-dec m n
  ... | inj₁ refl rewrite eqb-refl m = z≤n
  ... | inj₂ ne with eq-dec (nxt s m) m
  ...   | inj₂ nm rewrite eqb-≢ nm | eqb-≢ ne = s≤s z≤n
  ...   | inj₁ nm with eq-dec (nxt s n) n
  ...     | inj₂ nn rewrite eqb-≡ nm | eqb-≢ nn | eqb-≢ ne = s≤s z≤n
  ...     | inj₁ nn rewrite nm | nn | eqb-refl m | eqb-refl n | eqb-≢ ne with eq-dec (nxt (suc s) m) m
  ...       | inj₂ nz rewrite eqb-≢ nz = s≤s z≤n
  ...       | inj₁ z with eq-dec (nxt (suc s) n) n
  ...         | inj₂ nw rewrite eqb-≡ z | eqb-≢ nw = s≤s z≤n
  ...         | inj₁ w rewrite eqb-≡ z | eqb-≡ w = s≤s z≤n

  cover : ∀ s → cutS s ≤ cnt (e s) (mov s) + cnt (e (suc s)) (mov (suc s)) + cnt (e s) (Kept s)
  cover s = subst (λ x → cutS s ≤ cnt (e s) (mov s) + x + cnt (e s) (Kept s)) (sym (push-cnt (nxt s) (e s) (mov (suc s))))
    (cnt-cover (e s) neb (mov s) (λ m n → mov (suc s) (nxt s m) (nxt s n)) (Kept s) (pc s))

  -- Of two different clusters that stay, the later one is not joined by the earlier.
  light : ∀ s m n → (m ≡ n → ⊥) → Stays s m ≡ true → Stays s n ≡ true →
          48 * G * e s m n ≤ massS s m + massS (suc s) m
  light s m n ne hm hn with prec-one s ne
  ... | inj₁ p = ≤-trans (stay-light (rule s) p (eqb-true (proj₁ (∧-split hm))) (eqb-true (proj₁ (∧-split hn)))) (m≤m+n (massS s m) (massS (suc s) m))
  ... | inj₂ p = ≤-trans (*-monoʳ-≤ (48 * G) (push-≥ (nxt s) (e s) sm sn))
                   (≤-trans (stay-light (rule (suc s)) p (eqb-true (proj₂ (∧-split hm))) (eqb-true (proj₂ (∧-split hn))))
                            (m≤n+m (massS (suc s) m) (massS s m)))
    where sm = eqb-true (proj₁ (∧-split hm))
          sn = eqb-true (proj₁ (∧-split hn))

  -- Two stages shrink the cut: 96 G cut(s+2) ≤ 95 G cut(s) + 4 V + γ B, if the masses at the stages s and s+1
  -- are at most B.
  card-cut-add-two : ∀ s (B : ℕ) → (∀ n → massS s n ≤ B) → (∀ n → massS (suc s) n ≤ B) →
                     96 * (G * cutS (suc (suc s))) ≤ 95 * (G * cutS s) + (4 * V + γ * B)
  card-cut-add-two s B hB0 hB1 =
    two-stage-arith G V γ B (cutS s) (cutS (suc s)) (cutS (suc (suc s))) (cnt (e s) (mov s)) (cnt (e (suc s)) (mov (suc s)))
      (cnt (e s) (Kept s)) (ΣN w)
      (shrinks s) (shrinks (suc s))
      (cover s) sparse masses
    where
      w : N → ℕ
      w n = massS s n + massS (suc s) n

      sparse : 48 * G * cnt (e s) (Kept s) ≤ 12 * (ΣN w + γ * (B + B))
      sparse = Adm.mul-le (adm s) (Stays s) w (B + B) (48 * G) (λ n → +-mono-≤ (hB0 n) (hB1 n)) (light s)

      masses : ΣN w ≤ 2 * (4 * V + G * cutS s)
      masses = begin
        ΣN w                                   ≡⟨ Σ-+ (massS s) (massS (suc s)) ⟩
        ΣN (massS s) + ΣN (massS (suc s))      ≡⟨ cong₂ _+_ (total s) (total (suc s)) ⟩
        (4 * V + G * cutS s) + (4 * V + G * cutS (suc s)) ≤⟨ +-mono-≤ (≤-refl {4 * V + G * cutS s}) (+-mono-≤ (≤-refl {4 * V}) (*-monoʳ-≤ G (smaller s))) ⟩
        (4 * V + G * cutS s) + (4 * V + G * cutS s)       ≡⟨ solve 1 (λ x → x :+ x := con 2 :* x) refl (4 * V + G * cutS s) ⟩
        2 * (4 * V + G * cutS s) ∎

  -- The mass of a cluster grows by at most 49 per stage.
  clusterMass-le : (∀ n → massS 0 n ≤ 4 * (G + 1)) → ∀ s n → massS s n ≤ 4 * (G + 1) * 49 ^ s
  clusterMass-le h0 zero n = ≤-trans (h0 n) (ℕP.≤-reflexive (sym (ℕP.*-identityʳ _)))
  clusterMass-le h0 (suc s) n = ≤-trans (Merge.mass-next-le (esym s) (rule s) n)
    (≤-trans (*-monoʳ-≤ 49 (clusterMass-le h0 s n))
             (ℕP.≤-reflexive (solve 2 (λ x p → con 49 :* (x :* p) := x :* (con 49 :* p)) refl (4 * (G + 1)) (49 ^ s))))

  -- Few darts leave the lastc clusters: with G = 2^g, after 192 g stages
  -- G · cut ≤ 8 V + γ B, where B = 4 (G + 1) 49^(192 g) bounds the masses.
  card-cut-le : (∀ n → massS 0 n ≤ 4 * (G + 1)) → cutS 0 ≤ 4 * V → ∀ g → G ≡ 2 ^ g →
                G * cutS (192 * g) ≤ 8 * V + γ * (4 * (G + 1) * 49 ^ (192 * g))
  card-cut-le h0 cut0 g hG = subst (λ x → G * cutS x ≤ 8 * V + γ * (4 * (G + 1) * 49 ^ (192 * g))) idx fin
    where
      B = 4 * (G + 1) * 49 ^ (192 * g)
      c : ℕ → ℕ
      c i = G * cutS (2 * i)
      D = 4 * V + γ * B

      idx : 2 * (96 * g) ≡ 192 * g
      idx = solve 1 (λ g' → con 2 :* (con 96 :* g') := con 192 :* g') refl g

      idx2 : ∀ i → 2 * suc i ≡ suc (suc (2 * i))
      idx2 = solve 1 (λ i → con 2 :* (con 1 :+ i) := con 2 :+ con 2 :* i) refl

      mass-B : ∀ t → t ≤ 192 * g → ∀ n → massS t n ≤ B
      mass-B t le n = ≤-trans (clusterMass-le h0 t n) (*-monoʳ-≤ (4 * (G + 1)) (ℕP.^-monoʳ-≤ 49 le))

      step : ∀ i → i < 96 * g → 96 * c (suc i) ≤ 95 * c i + D
      step i lt = subst (λ x → 96 * (G * cutS x) ≤ 95 * c i + D) (sym (idx2 i))
        (card-cut-add-two (2 * i) B (mass-B (2 * i) le0) (mass-B (suc (2 * i)) le1))
        where
          le2 : suc (suc (2 * i)) ≤ 192 * g
          le2 = ≤-trans (ℕP.≤-reflexive (sym (idx2 i))) (≤-trans (*-monoʳ-≤ 2 lt) (ℕP.≤-reflexive idx))
          le1 : suc (2 * i) ≤ 192 * g
          le1 = ≤-trans (n≤1+n _) le2
          le0 : 2 * i ≤ 192 * g
          le0 = ≤-trans (n≤1+n _) le1

      start0 : c 0 ≤ 2 ^ g * (4 * V)
      start0 = subst (λ x → G * cutS 0 ≤ x * (4 * V)) hG (*-monoʳ-≤ G cut0)

      lastc : G * cutS (2 * (96 * g)) ≤ 4 * V + D
      lastc = decay-final-upto c D (4 * V) g step start0

      fin : G * cutS (2 * (96 * g)) ≤ 8 * V + γ * B
      fin = begin
        G * cutS (2 * (96 * g))   ≤⟨ lastc ⟩
        4 * V + D                 ≡⟨ solve 3 (λ v γ' b → con 4 :* v :+ (con 4 :* v :+ γ' :* b) := con 8 :* v :+ γ' :* b) refl V γ B ⟩
        8 * V + γ * B             ∎
