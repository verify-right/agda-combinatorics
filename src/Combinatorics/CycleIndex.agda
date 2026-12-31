{-# OPTIONS --safe --without-K #-}
-- Periods, cycle types and cycle-index identities for an injective self-map φ of Fin N.
--
-- `period x` is the least k ≥ 1 with φᵏ x = x. Let `exact d` be the number of points of period d and
-- `cyclesOfLength d` the number of cycles of length d, each counted by its least point.
--   * `returns⇒∣`, `∣⇒returns`: φᵐ x = x if and only if period x divides m;
--   * `fixed-divisors`: |Fix φᵐ| ≡ Σ_{d ∣ m} exact d, for m ≥ 1;
--   * `exact-cycles`: exact d ≡ d * cyclesOfLength d;
--   * `cycle-type-sum`: Σ_{d ≤ N} d * cyclesOfLength d ≡ N;
--   * `fixed-cycle-type`: |Fix φᵐ| ≡ Σ_{d ∣ m} d * cyclesOfLength d;
--   * `cycleCount-cycles`: the number of cycles is `Combinatorics.OrbitCount.Count.cycles`;
--   * `invariant-colourings`: k ^ (number of cycles) colourings c satisfy c ∘ φ = c;
--   * `cycle-index-monomial`: in a commutative monoid, Σ over cycles of x (length) ≡ Σ_d cyclesOfLength d × x d.
--     Written multiplicatively this is the cycle-index monomial Π_d x_d ^ cyclesOfLength d.
-- References: Stanley, Enumerative Combinatorics vol. 1, §1.3 (cycle type); vol. 2, §7.24 (cycle index).
module Combinatorics.CycleIndex where

open import Data.Bool.Base using (Bool; true; false; _∧_)
open import Data.Empty using (⊥-elim)
open import Data.Fin.Base using (Fin; zero; suc; toℕ; fromℕ<; finToFun)
open import Data.Sum.Base using (inj₁; inj₂)
import Algebra.Bundles
import Data.Fin.Properties as FP
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _+_; _*_; _^_; _<_; _≤_; z≤n; s≤s; NonZero)
import Data.Nat.Properties as ℕP
open import Data.Nat.DivMod using (_%_; _/_; m≡m%n+[m/n]*n; m%n<n)
open import Data.Nat.Divisibility using (_∣_; divides; _∣?_; ∣⇒≤; ∣-antisym)
open import Data.Product.Base using (Σ-syntax; _,_; proj₁; proj₂)
open import Function.Base using (_∘_)
open import Function.Definitions using (Injective)
open import Relation.Nullary.Decidable using (does; dec-true)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; sym; trans; cong; cong₂; subst; module ≡-Reasoning)
open import Combinatorics.Orbit
open import Combinatorics.OrbitCount using (leastB; leastB-sound; leastB-complete; module Count)
import Combinatorics.OrbitCount as OC
open import Combinatorics.FinSum using (Σ; Σ-cong; Σ-swap; Σ-*; δ)
open import Combinatorics.Quasimorphism using (bit)
open import Combinatorics.GroupActionCount

module Permutation {N : ℕ} (φ : Fin N → Fin N) (φ-inj : Injective _≡_ _≡_ φ) where

  -- Opaque, so that proofs do not unfold the search.
  opaque
    first : (x : Fin N) → Minimum (does ∘ λ k → iter (suc k) φ x FP.≟ x)
    first x with periodic φ-inj x
    ... | d , _ , e = search _ d (dec-true (iter (suc d) φ x FP.≟ x) e)

  period : Fin N → ℕ
  period x = suc (Minimum.value (first x))

  instance
    period≢0 : ∀ {x} → NonZero (period x)
    period≢0 = _

  period-returns : ∀ x → iter (period x) φ x ≡ x
  period-returns x = does⁻ (iter (period x) φ x FP.≟ x) (Minimum.holds (first x))

  period-least : ∀ x k → iter (suc k) φ x ≡ x → period x ≤ suc k
  period-least x k e = s≤s (Minimum.least (first x) k (dec-true (iter (suc k) φ x FP.≟ x) e))

  period≤N : ∀ x → period x ≤ N
  period≤N x with periodic φ-inj x
  ... | d , le , e = ℕP.≤-trans (period-least x d e) le

  ∣⇒returns : ∀ x {m} → period x ∣ m → iter m φ x ≡ x
  ∣⇒returns x (divides q refl) = iter-mult {π = φ} {x} {period x} (period-returns x) q

  private
    small : ∀ x r → r < period x → iter r φ x ≡ x → r ≡ 0
    small x zero    _ _ = refl
    small x (suc r) lt e = ⊥-elim (ℕP.<⇒≱ lt (period-least x r e))

    reduce : ∀ x m → iter m φ x ≡ iter (m % period x) φ x
    reduce x m = trans (cong (λ t → iter t φ x) (m≡m%n+[m/n]*n m (period x)))
      (trans (iter-+ (m % period x) (m / period x * period x) φ x)
        (cong (iter (m % period x) φ) (iter-mult {π = φ} {x} {period x} (period-returns x) (m / period x))))

  returns⇒∣ : ∀ x m → iter m φ x ≡ x → period x ∣ m
  returns⇒∣ x m e = divides (m / period x)
    (trans (m≡m%n+[m/n]*n m (period x))
      (cong (_+ m / period x * period x)
        (small x (m % period x) (m%n<n m (period x)) (trans (sym (reduce x m)) e))))

  fixedPow : ℕ → ℕ
  fixedPow m = count (λ x → does (iter m φ x FP.≟ x))

  exact : ℕ → ℕ
  exact d = count (λ x → does (period x ℕP.≟ d))

  -- Splitting a subset of bounded period by the period.
  private
    by-period : ∀ B (p : Fin N → Bool) (q : ℕ → Bool) → (∀ x → p x ≡ true → period x < B) →
                (∀ x → p x ≡ true → q (period x) ≡ true) → (∀ x → q (period x) ≡ true → p x ≡ true) →
                count p ≡ Σ B (λ d → bit (q (toℕ d)) * exact (toℕ d))
    by-period B p q bound to from = trans (Σ-cong point)
      (trans (Σ-swap (λ x (d : Fin B) → bit (q (toℕ d)) * bit (does (period x ℕP.≟ toℕ d))))
             (Σ-cong {B} (λ d → Σ-* (bit (q (toℕ d))) (λ x → bit (does (period x ℕP.≟ toℕ d))))))
      where
      point : ∀ x → bit (p x) ≡ Σ B (λ d → bit (q (toℕ d)) * bit (does (period x ℕP.≟ toℕ d)))
      point x = sym (begin
        Σ B (λ d → bit (q (toℕ d)) * bit (does (period x ℕP.≟ toℕ d)))  ≡⟨ Σ-cong guard ⟩
        Σ B (λ d → bit (q (period x)) * bit (does (period x ℕP.≟ toℕ d)))
          ≡⟨ Σ-* (bit (q (period x))) (λ (d : Fin B) → bit (does (period x ℕP.≟ toℕ d))) ⟩
        bit (q (period x)) * count (λ (d : Fin B) → does (period x ℕP.≟ toℕ d))
          ≡⟨ bit-guard (q (period x)) one ⟩
        bit (q (period x)) * 1                                         ≡⟨ ℕP.*-identityʳ _ ⟩
        bit (q (period x))                                             ≡⟨ cong bit (iff (from x) (to x)) ⟩
        bit (p x)                                                      ∎)
        where
        open ≡-Reasoning
        guard : ∀ (d : Fin B) → bit (q (toℕ d)) * bit (does (period x ℕP.≟ toℕ d))
                  ≡ bit (q (period x)) * bit (does (period x ℕP.≟ toℕ d))
        guard d with does (period x ℕP.≟ toℕ d) in e
        ... | true  = cong (λ t → bit (q t) * 1) (sym (does⁻ (period x ℕP.≟ toℕ d) e))
        ... | false = trans (ℕP.*-zeroʳ (bit (q (toℕ d)))) (sym (ℕP.*-zeroʳ (bit (q (period x)))))
        one : q (period x) ≡ true → count (λ (d : Fin B) → does (period x ℕP.≟ toℕ d)) ≡ 1
        one h = count-one (fromℕ< lt)
          (dec-true (period x ℕP.≟ toℕ (fromℕ< lt)) (sym (FP.toℕ-fromℕ< lt)))
          (λ d e → FP.toℕ-injective
            (trans (sym (does⁻ (period x ℕP.≟ toℕ d) e)) (sym (FP.toℕ-fromℕ< lt))))
          where
          lt : period x < B
          lt = bound x (from x h)

  fixed-divisors : ∀ m .{{_ : NonZero m}} →
                   fixedPow m ≡ Σ (suc m) (λ d → bit (does (toℕ d ∣? m)) * exact (toℕ d))
  fixed-divisors m = by-period (suc m) _ (λ d → does (d ∣? m))
    (λ x h → s≤s (∣⇒≤ (returns⇒∣ x m (does⁻ (iter m φ x FP.≟ x) h))))
    (λ x h → dec-true (period x ∣? m) (returns⇒∣ x m (does⁻ (iter m φ x FP.≟ x) h)))
    (λ x h → dec-true (iter m φ x FP.≟ x) (∣⇒returns x (does⁻ (period x ∣? m) h)))

  -- The cycles.
  sameCycle : Fin N → Fin N → Bool
  sameCycle x y = does (FP.any? {n = N} (λ i → iter (toℕ i) φ x FP.≟ y))

  private
    reach : ∀ x y k → iter k φ x ≡ y → sameCycle x y ≡ true
    reach x y k e with iter-reduce φ-inj x k
    ... | r , lt , eq = dec-true (FP.any? {n = N} (λ i → iter (toℕ i) φ x FP.≟ y))
          (fromℕ< lt , trans (cong (λ t → iter t φ x) (FP.toℕ-fromℕ< lt)) (trans (sym eq) e))

    reached : ∀ x y → sameCycle x y ≡ true → Σ[ k ∈ ℕ ] iter k φ x ≡ y
    reached x y h with does⁻ (FP.any? {n = N} (λ i → iter (toℕ i) φ x FP.≟ y)) h
    ... | i , e = toℕ i , e

  sameCycle-refl : ∀ x → sameCycle x x ≡ true
  sameCycle-refl x = reach x x 0 refl

  sameCycle-step : ∀ x → sameCycle x (φ x) ≡ true
  sameCycle-step x = reach x (φ x) 1 refl

  sameCycle-sym : ∀ x y → sameCycle x y ≡ true → sameCycle y x ≡ true
  sameCycle-sym x y h with reached x y h
  ... | k , e = reach y x (k * period x ℕ.∸ k) (begin
          iter (k * period x ℕ.∸ k) φ y               ≡⟨ cong (iter (k * period x ℕ.∸ k) φ) (sym e) ⟩
          iter (k * period x ℕ.∸ k) φ (iter k φ x)    ≡⟨ sym (iter-+ (k * period x ℕ.∸ k) k φ x) ⟩
          iter (k * period x ℕ.∸ k + k) φ x           ≡⟨ cong (λ t → iter t φ x)
                                                           (ℕP.m∸n+n≡m (ℕP.m≤m*n k (period x))) ⟩
          iter (k * period x) φ x                     ≡⟨ iter-mult {π = φ} {x} (period-returns x) k ⟩
          x                                           ∎)
    where open ≡-Reasoning

  sameCycle-trans : ∀ x y z → sameCycle x y ≡ true → sameCycle y z ≡ true → sameCycle x z ≡ true
  sameCycle-trans x y z h h′ with reached x y h | reached y z h′
  ... | k , e | k′ , e′ = reach x z (k′ + k) (trans (iter-+ k′ k φ x) (trans (cong (iter k′ φ) e) e′))

  open Classes sameCycle sameCycle-refl sameCycle-sym sameCycle-trans public
    using (isRep; isRep⁻; isRep⁺; rep; related-rep; rep-isRep; rep-unique; partition;
           Invariant; invariant?; invariant-count)

  -- The period is constant on a cycle.
  period-const : ∀ r x → sameCycle r x ≡ true → period x ≡ period r
  period-const r x h with reached r x h
  ... | k , e = ∣-antisym (returns⇒∣ x (period r) back₁) (returns⇒∣ r (period x) back₂)
    where
    comm : ∀ i j y → iter i φ (iter j φ y) ≡ iter j φ (iter i φ y)
    comm i j y = trans (sym (iter-+ i j φ y))
      (trans (cong (λ t → iter t φ y) (ℕP.+-comm i j)) (iter-+ j i φ y))
    back₁ : iter (period r) φ x ≡ x
    back₁ = trans (cong (iter (period r) φ) (sym e))
      (trans (comm (period r) k r) (trans (cong (iter k φ) (period-returns r)) e))
    back₂ : iter (period x) φ r ≡ r
    back₂ = iter-inj φ-inj k (trans (comm k (period x) r)
      (trans (cong (iter (period x) φ) e) (trans (period-returns x) (sym e))))

  -- A cycle has as many points as its period.
  class-size : ∀ r → count (sameCycle r) ≡ period r
  class-size r = begin
    count (sameCycle r)                                       ≡⟨ Σ-cong point ⟩
    Σ N (λ x → count (λ (i : Fin p) → does (iter (toℕ i) φ r FP.≟ x)))
      ≡⟨ Σ-swap (λ x (i : Fin p) → bit (does (iter (toℕ i) φ r FP.≟ x))) ⟩
    Σ p (λ i → count (λ x → does (iter (toℕ i) φ r FP.≟ x)))  ≡⟨ Σ-cong {p} (λ i → one (iter (toℕ i) φ r)) ⟩
    Σ p (λ _ → 1)                                             ≡⟨ trans (Σ-const p 1) (ℕP.*-identityʳ p) ⟩
    p                                                         ∎
    where
    open ≡-Reasoning
    p = period r
    one : ∀ y → count (λ x → does (y FP.≟ x)) ≡ 1
    one y = count-one y (dec-true (y FP.≟ y) refl) (λ x h → sym (does⁻ (y FP.≟ x) h))
    distinct : ∀ i j → i ≤ j → j < p → iter i φ r ≡ iter j φ r → j ≡ i
    distinct i j i≤j j<p e = trans (sym (ℕP.m∸n+n≡m i≤j)) (cong (_+ i) zeroed)
      where
      shifted : iter i φ (iter (j ℕ.∸ i) φ r) ≡ iter i φ r
      shifted = trans (sym (iter-+ i (j ℕ.∸ i) φ r))
        (trans (cong (λ t → iter t φ r) (ℕP.m+[n∸m]≡n i≤j)) (sym e))
      zeroed : j ℕ.∸ i ≡ 0
      zeroed = small r (j ℕ.∸ i) (ℕP.≤-<-trans (ℕP.m∸n≤m j i) j<p) (iter-inj φ-inj i shifted)
    unique : ∀ (i j : Fin p) → iter (toℕ i) φ r ≡ iter (toℕ j) φ r → i ≡ j
    unique i j e with ℕP.≤-total (toℕ i) (toℕ j)
    ... | inj₁ le = FP.toℕ-injective (sym (distinct (toℕ i) (toℕ j) le (FP.toℕ<n j) e))
    ... | inj₂ ge = FP.toℕ-injective (distinct (toℕ j) (toℕ i) ge (FP.toℕ<n i) (sym e))
    point : ∀ x → bit (sameCycle r x) ≡ count (λ (i : Fin p) → does (iter (toℕ i) φ r FP.≟ x))
    point x with sameCycle r x in s
    ... | false = sym (count-none {p} (λ i h →
            trans (sym s) (reach r x (toℕ i) (does⁻ (iter (toℕ i) φ r FP.≟ x) h))))
    ... | true with reached r x s
    ...   | k , e = sym (count-one i₀ (dec-true (iter (toℕ i₀) φ r FP.≟ x) at)
                          (λ i h → unique i i₀ (trans (does⁻ (iter (toℕ i) φ r FP.≟ x) h) (sym at))))
      where
      i₀ : Fin p
      i₀ = fromℕ< (m%n<n k p)
      at : iter (toℕ i₀) φ r ≡ x
      at = trans (cong (λ t → iter t φ r) (FP.toℕ-fromℕ< (m%n<n k p))) (trans (sym (reduce r k)) e)

  cycleCount : ℕ
  cycleCount = count isRep

  cyclesOfLength : ℕ → ℕ
  cyclesOfLength d = count (λ r → isRep r ∧ does (period r ℕP.≟ d))

  exact-cycles : ∀ d → exact d ≡ d * cyclesOfLength d
  exact-cycles d = begin
    exact d                                                           ≡⟨ partition (λ x → bit (P x)) ⟩
    Σ N (λ r → bit (isRep r) * Σ N (λ x → bit (sameCycle r x) * bit (P x)))
      ≡⟨ Σ-cong (λ r → cong (bit (isRep r) *_) (inner r)) ⟩
    Σ N (λ r → bit (isRep r) * (bit (P r) * d))
      ≡⟨ Σ-cong (λ r → trans (sym (ℕP.*-assoc (bit (isRep r)) (bit (P r)) d))
           (trans (cong (_* d) (sym (bit-∧ (isRep r) (P r)))) (ℕP.*-comm _ d))) ⟩
    Σ N (λ r → d * bit (isRep r ∧ P r))                               ≡⟨ Σ-* d (λ r → bit (isRep r ∧ P r)) ⟩
    d * cyclesOfLength d                                              ∎
    where
    open ≡-Reasoning
    P : Fin N → Bool
    P x = does (period x ℕP.≟ d)
    inner : ∀ r → Σ N (λ x → bit (sameCycle r x) * bit (P x)) ≡ bit (P r) * d
    inner r = begin
      Σ N (λ x → bit (sameCycle r x) * bit (P x))
        ≡⟨ Σ-cong (λ x → trans (bit-guard (sameCycle r x)
             (λ h → cong (λ t → bit (does (t ℕP.≟ d))) (period-const r x h)))
             (ℕP.*-comm (bit (sameCycle r x)) (bit (P r)))) ⟩
      Σ N (λ x → bit (P r) * bit (sameCycle r x))  ≡⟨ Σ-* (bit (P r)) (λ x → bit (sameCycle r x)) ⟩
      bit (P r) * count (sameCycle r)              ≡⟨ cong (bit (P r) *_) (class-size r) ⟩
      bit (P r) * period r
        ≡⟨ bit-guard (P r) (λ h → does⁻ (period r ℕP.≟ d) h) ⟩
      bit (P r) * d                                ∎

  cycle-type-sum : Σ (suc N) (λ d → toℕ d * cyclesOfLength (toℕ d)) ≡ N
  cycle-type-sum = sym (trans (sym (count-all {p = λ (_ : Fin N) → true} (λ _ → refl)))
    (trans (by-period (suc N) (λ _ → true) (λ _ → true) (λ x _ → s≤s (period≤N x)) (λ _ _ → refl) (λ _ _ → refl))
      (Σ-cong {suc N} (λ d → trans (ℕP.+-identityʳ _) (exact-cycles (toℕ d))))))

  fixed-cycle-type : ∀ m .{{_ : NonZero m}} →
    fixedPow m ≡ Σ (suc m) (λ d → bit (does (toℕ d ∣? m)) * (toℕ d * cyclesOfLength (toℕ d)))
  fixed-cycle-type m = trans (fixed-divisors m)
    (Σ-cong {suc m} (λ d → cong (bit (does (toℕ d ∣? m)) *_) (exact-cycles (toℕ d))))

  cycleCount-cycles : cycleCount ≡ Count.cycles φ
  cycleCount-cycles = trans (count-iff to from)
    (sym (trans (sum≡ (λ x → OC.bit (leastB φ x))) (Σ-cong (λ x → bits (leastB φ x)))))
    where
    open import Algebra.Properties.CommutativeMonoid.Sum ℕP.+-0-commutativeMonoid using (sum)
    sum≡ : ∀ {n} (f : Fin n → ℕ) → sum f ≡ Σ n f
    sum≡ {zero}  f = refl
    sum≡ {suc n} f = cong (f zero +_) (sum≡ (f ∘ suc))
    bits : ∀ b → OC.bit b ≡ bit b
    bits true  = refl
    bits false = refl
    to : ∀ x → isRep x ≡ true → leastB φ x ≡ true
    to x h = leastB-complete x (λ k → isRep⁻ x h (iter k φ x) (reach x (iter k φ x) k refl))
    from : ∀ x → leastB φ x ≡ true → isRep x ≡ true
    from x h = isRep⁺ x (λ y s → let (k , e) = reached x y s in
      subst (λ t → toℕ x ≤ toℕ t) e (leastB-sound φ-inj x h k))

  invariant-colourings : ∀ k →
    count (λ (c : Fin (k ^ N)) → does (FP.all? (λ x → finToFun {k} {N} c (φ x) FP.≟ finToFun c x)))
      ≡ k ^ cycleCount
  invariant-colourings k = trans (count-iff to from) (invariant-count k)
    where
    test : (c : Fin (k ^ N)) → _
    test c = FP.all? (λ x → finToFun {k} {N} c (φ x) FP.≟ finToFun c x)
    to : ∀ c → does (test c) ≡ true → does (invariant? {k} c) ≡ true
    to c h = dec-true (invariant? c) inv
      where
      step : ∀ x → finToFun c (φ x) ≡ finToFun {k} {N} c x
      step = does⁻ (test c) h
      iterate : ∀ j x → finToFun c (iter j φ x) ≡ finToFun {k} {N} c x
      iterate zero    x = refl
      iterate (suc j) x = trans (step (iter j φ x)) (iterate j x)
      inv : Invariant (finToFun {k} {N} c)
      inv x y s = let (j , e) = reached x y s in trans (sym (iterate j x)) (cong (finToFun c) e)
    from : ∀ c → does (invariant? {k} c) ≡ true → does (test c) ≡ true
    from c h = dec-true (test c) (λ x → sym (does⁻ (invariant? c) h x (φ x) (sameCycle-step x)))

  -- The cycle-index monomial.
  module Monomial {a ℓ} (M : Algebra.Bundles.CommutativeMonoid a ℓ) where
    open Algebra.Bundles.CommutativeMonoid M
      renaming (Carrier to C; _∙_ to _⊕_; ε to e; ∙-cong to ⊕-cong; refl to ≈refl; sym to ≈sym; trans to ≈trans)
    open import Algebra.Properties.CommutativeMonoid.Sum M using (sum; sum-cong-≋; ∑-comm; sum-replicate-zero)
    open import Algebra.Properties.Monoid.Mult monoid using (_×_; ×-homo-+)
    open import Relation.Binary.Reasoning.Setoid setoid

    private
      sum-× : ∀ {n} (f : Fin n → ℕ) (y : C) → sum (λ i → f i × y) ≈ Σ n f × y
      sum-× {zero}  f y = ≈refl
      sum-× {suc n} f y = ≈trans (⊕-cong ≈refl (sum-× (f ∘ suc) y))
                                (≈sym (×-homo-+ y (f zero) (Σ n (f ∘ suc))))

      only : ∀ {n} (x : ℕ → C) (i : Fin n) → sum (λ (d : Fin n) → bit (does (toℕ i ℕP.≟ toℕ d)) × x (toℕ d)) ≈ x (toℕ i)
      only {suc n} x zero = ≈trans (⊕-cong (identityʳ _) (sum-replicate-zero n)) (identityʳ _)
      only {suc n} x (suc i) = ≈trans (identityˡ _) (only (x ∘ suc) i)

    cycle-index-monomial : (x : ℕ → C) →
      sum (λ r → bit (isRep r) × x (period r)) ≈ sum (λ (d : Fin (suc N)) → cyclesOfLength (toℕ d) × x (toℕ d))
    cycle-index-monomial x = begin
      sum (λ r → bit (isRep r) × x (period r))
        ≈⟨ sum-cong-≋ point ⟩
      sum (λ r → sum (λ (d : Fin (suc N)) → bit (isRep r ∧ does (period r ℕP.≟ toℕ d)) × x (toℕ d)))
        ≈⟨ ∑-comm (λ r (d : Fin (suc N)) → bit (isRep r ∧ does (period r ℕP.≟ toℕ d)) × x (toℕ d)) ⟩
      sum (λ (d : Fin (suc N)) → sum (λ r → bit (isRep r ∧ does (period r ℕP.≟ toℕ d)) × x (toℕ d)))
        ≈⟨ sum-cong-≋ {suc N} (λ d → sum-× {N} (λ r → bit (isRep r ∧ does (period r ℕP.≟ toℕ d))) (x (toℕ d))) ⟩
      sum (λ (d : Fin (suc N)) → cyclesOfLength (toℕ d) × x (toℕ d)) ∎
      where
      point : ∀ r → bit (isRep r) × x (period r)
                  ≈ sum (λ (d : Fin (suc N)) → bit (isRep r ∧ does (period r ℕP.≟ toℕ d)) × x (toℕ d))
      point r with isRep r
      ... | false = ≈sym (sum-replicate-zero (suc N))
      ... | true  = ≈trans (identityʳ _) (≈sym (subst
              (λ t → sum (λ (d : Fin (suc N)) → bit (does (t ℕP.≟ toℕ d)) × x (toℕ d)) ≈ x t)
              (FP.toℕ-fromℕ< lt) (only x (fromℕ< lt))))
        where
        lt : period r < suc N
        lt = s≤s (period≤N r)
