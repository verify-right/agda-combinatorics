{-# OPTIONS --safe --without-K #-}
-- Necklaces and primitive words over an alphabet of k letters.
--
-- Words of length N are maps Fin N → Fin k, coded by Fin (k ^ N). The cyclic group of order N rotates them.
--   * `necklace-count`: (number of necklaces) * N ≡ Σ_{g < N} k ^ gcd g N;
--   * `primitive-divisor-sum`: k ^ N ≡ Σ_{d ∣ N} primitiveCount d, where `primitiveCount d` counts the words of length d
--     whose period is d;
--   * `primitive-necklaces`: primitiveCount d ≡ d * lyndon d, where `lyndon d` counts the classes of such words;
--     hence `lyndon-divisor-sum`: k ^ N ≡ Σ_{d ∣ N} d * lyndon d.
-- References: Stanley, Enumerative Combinatorics vol. 2, Exercise 7.111 and §7.24; C. Moreau, Sur les
-- permutations circulaires distinctes (1872).
module Combinatorics.Necklace where

open import Algebra.Structures using (IsGroup)
open import Data.Bool.Base using (Bool; true; false; _∧_)
open import Data.Fin.Base using (Fin; zero; suc; toℕ; fromℕ<; inject≤; finToFun; funToFin; combine)
import Data.Fin.Properties as FP
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _^_; _∸_; _<_; _≤_; z≤n; s≤s; NonZero)
import Data.Nat.Properties as ℕP
open import Data.Nat.DivMod
  using (_%_; _/_; m%n<n; m%n%n≡m%n; %-distribˡ-+; [m+kn]%n≡m%n; m<n⇒m%n≡m; m≡m%n+[m/n]*n; n%n≡0; m%n≤m)
open import Data.Nat.Divisibility using (_∣_; divides; _∣?_; ∣⇒≤; ∣n⇒∣m*n; n∣m*n)
open import Data.Nat.GCD using (gcd; gcd[m,n]∣m; gcd[m,n]∣n; gcd-GCD; gcd[m,n]≢0; module Bézout)
open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (inj₂)
open import Function.Base using (_∘_)
open import Function.Definitions using (Injective)
open import Relation.Nullary.Decidable using (does; dec-true)
open import Relation.Binary.PropositionalEquality
  using (_≡_; _≗_; refl; sym; trans; cong; cong₂; subst; isEquivalence; module ≡-Reasoning)
open import Combinatorics.Orbit using (iter; iter-+)
open import Combinatorics.FinSum using (Σ; Σ-cong)
open import Combinatorics.Quasimorphism using (bit)
open import Combinatorics.GroupActionCount
open import Combinatorics.GroupAction
open import Combinatorics.Burnside
import Combinatorics.CycleIndex as CI

module Cyclic (N : ℕ) .{{_ : NonZero N}} where

  residue : ℕ → Fin N
  residue a = fromℕ< (m%n<n a N)

  toℕ-residue : ∀ a → toℕ (residue a) ≡ a % N
  toℕ-residue a = FP.toℕ-fromℕ< (m%n<n a N)

  residue-cong : ∀ {a b} → a % N ≡ b % N → residue a ≡ residue b
  residue-cong e = FP.toℕ-injective (trans (toℕ-residue _) (trans e (sym (toℕ-residue _))))

  residue-toℕ : ∀ i → residue (toℕ i) ≡ i
  residue-toℕ i = FP.toℕ-injective (trans (toℕ-residue _) (m<n⇒m%n≡m (FP.toℕ<n i)))

  add-mod : ∀ a b → (a % N + b) % N ≡ (a + b) % N
  add-mod a b = trans (%-distribˡ-+ (a % N) b N)
    (trans (cong (λ t → (t + b % N) % N) (m%n%n≡m%n a N)) (sym (%-distribˡ-+ a b N)))

  mod-add : ∀ a b → (a + b % N) % N ≡ (a + b) % N
  mod-add a b = trans (cong (_% N) (ℕP.+-comm a (b % N)))
    (trans (add-mod b a) (cong (_% N) (ℕP.+-comm b a)))

  -- Rotation of positions by t.
  shift : ℕ → Fin N → Fin N
  shift t i = residue (t + toℕ i)

  shift-+ : ∀ s t i → shift s (shift t i) ≡ shift (s + t) i
  shift-+ s t i = residue-cong (trans (cong (λ u → (s + u) % N) (toℕ-residue (t + toℕ i)))
    (trans (mod-add s (t + toℕ i)) (cong (_% N) (sym (ℕP.+-assoc s t (toℕ i))))))

  shift-mod : ∀ {s t} i → s % N ≡ t % N → shift s i ≡ shift t i
  shift-mod {s} {t} i e = residue-cong (trans (sym (add-mod s (toℕ i)))
    (trans (cong (λ u → (u + toℕ i) % N) e) (add-mod t (toℕ i))))

  shift-period : ∀ q i → shift (q * N) i ≡ i
  shift-period q i = trans (residue-cong (trans (cong (_% N) (ℕP.+-comm (q * N) (toℕ i)))
    ([m+kn]%n≡m%n (toℕ i) q N))) (residue-toℕ i)

  private
    neg : Fin N → Fin N
    neg a = residue (N ∸ toℕ a)

    op : Fin N → Fin N → Fin N
    op a b = shift (toℕ a) b

    unit : Fin N
    unit = residue 0

    toℕ-unit : toℕ unit ≡ 0
    toℕ-unit = trans (toℕ-residue 0) (m<n⇒m%n≡m (ℕP.n≢0⇒n>0 (Data.Nat.Base.≢-nonZero⁻¹ N)))

    op-comm : ∀ a b → op a b ≡ op b a
    op-comm a b = cong residue (ℕP.+-comm (toℕ a) (toℕ b))

    op-assoc : ∀ a b c → op (op a b) c ≡ op a (op b c)
    op-assoc a b c = sym (trans (shift-+ (toℕ a) (toℕ b) c)
      (shift-mod c (trans (sym (m%n%n≡m%n (toℕ a + toℕ b) N))
        (cong (_% N) (sym (toℕ-residue (toℕ a + toℕ b)))))))

    op-identityˡ : ∀ a → op unit a ≡ a
    op-identityˡ a = trans (cong (λ t → shift t a) toℕ-unit) (residue-toℕ a)

    op-inverseˡ : ∀ a → op (neg a) a ≡ unit
    op-inverseˡ a = residue-cong (begin
      (toℕ (neg a) + toℕ a) % N      ≡⟨ cong (λ t → (t + toℕ a) % N) (toℕ-residue (N ∸ toℕ a)) ⟩
      ((N ∸ toℕ a) % N + toℕ a) % N  ≡⟨ add-mod (N ∸ toℕ a) (toℕ a) ⟩
      (N ∸ toℕ a + toℕ a) % N        ≡⟨ cong (_% N) (ℕP.m∸n+n≡m (ℕP.<⇒≤ (FP.toℕ<n a))) ⟩
      N % N                          ≡⟨ n%n≡0 N ⟩
      0                              ≡⟨ sym (m<n⇒m%n≡m (ℕP.n≢0⇒n>0 (Data.Nat.Base.≢-nonZero⁻¹ N))) ⟩
      0 % N                          ∎)
      where open ≡-Reasoning

  group : FinGroup N
  group = record
    { _∙_ = op ; ε = unit ; _⁻¹ = neg
    ; isGroup = record
      { isMonoid = record
        { isSemigroup = record
          { isMagma = record { isEquivalence = isEquivalence ; ∙-cong = cong₂ op }
          ; assoc = op-assoc }
        ; identity = op-identityˡ , (λ a → trans (op-comm a unit) (op-identityˡ a)) }
      ; inverse = op-inverseˡ , (λ a → trans (op-comm a (neg a)) (op-inverseˡ a))
      ; ⁻¹-cong = cong neg } }

  positions : Action group N
  positions = record { act = op ; act-ε = op-identityˡ ; act-∙ = op-assoc }

  -- The cycles of the rotation by g are the residue classes modulo gcd g N.
  module Gcd (g : Fin N) where
    d : ℕ
    d = gcd (toℕ g) N

    instance
      d≢0 : NonZero d
      d≢0 = Data.Nat.Base.≢-nonZero (gcd[m,n]≢0 (toℕ g) N (inj₂ (Data.Nat.Base.≢-nonZero⁻¹ N)))

    R : Fin N → Fin N → Bool
    R x y = does (toℕ x % d ℕP.≟ toℕ y % d)

    R⁻ : ∀ x y → R x y ≡ true → toℕ x % d ≡ toℕ y % d
    R⁻ x y = does⁻ (toℕ x % d ℕP.≟ toℕ y % d)

    R⁺ : ∀ x y → toℕ x % d ≡ toℕ y % d → R x y ≡ true
    R⁺ x y = dec-true (toℕ x % d ℕP.≟ toℕ y % d)

    private
      drop : ∀ a b → d ∣ b → (a + b) % d ≡ a % d
      drop a b (divides q e) = trans (cong (λ t → (a + t) % d) e) ([m+kn]%n≡m%n a q d)

      mod-N-d : ∀ a → (a % N) % d ≡ a % d
      mod-N-d a = sym (trans (cong (_% d) (m≡m%n+[m/n]*n a N))
        (drop (a % N) (a / N * N) (∣n⇒∣m*n (a / N) (gcd[m,n]∣n (toℕ g) N))))

    R-step : ∀ x → R x (op g x) ≡ true
    R-step x = R⁺ x (op g x) (sym (trans (cong (_% d) (toℕ-residue (toℕ g + toℕ x)))
      (trans (mod-N-d (toℕ g + toℕ x))
        (trans (cong (_% d) (ℕP.+-comm (toℕ g) (toℕ x))) (drop (toℕ x) (toℕ g) (gcd[m,n]∣m (toℕ g) N))))))

    module _ {k : ℕ} (w : Fin N → Fin k) (inv : ∀ x → w (op g x) ≡ w x) where
      private
        by-g : ∀ t x → w (shift (t * toℕ g) x) ≡ w x
        by-g zero    x = cong w (residue-toℕ x)
        by-g (suc t) x = trans (cong w (sym (shift-+ (toℕ g) (t * toℕ g) x)))
          (trans (inv (shift (t * toℕ g) x)) (by-g t x))

        by-d : ∀ x → w (shift d x) ≡ w x
        by-d x with Bézout.identity (gcd-GCD (toℕ g) N)
        ... | Bézout.+- a b e = trans (cong w (shift-mod x (sym (trans (cong (_% N) (sym e))
                                   ([m+kn]%n≡m%n d b N))))) (by-g a x)
        ... | Bézout.-+ a b e = trans (sym (by-g a (shift d x))) (cong w
                (trans (shift-+ (a * toℕ g) d x)
                  (trans (cong (λ t → shift t x) (trans (ℕP.+-comm (a * toℕ g) d) e)) (shift-period b x))))

        by-multiple : ∀ q x → w (shift (q * d) x) ≡ w x
        by-multiple zero    x = cong w (residue-toℕ x)
        by-multiple (suc q) x = trans (cong w (sym (shift-+ d (q * d) x)))
          (trans (by-d (shift (q * d) x)) (by-multiple q x))

        low : ∀ x → w x ≡ w (residue (toℕ x % d))
        low x = trans (cong w (sym at)) (by-multiple (toℕ x / d) (residue (toℕ x % d)))
          where
          small : toℕ x % d < N
          small = ℕP.≤-<-trans (m%n≤m (toℕ x) d) (FP.toℕ<n x)
          at : shift (toℕ x / d * d) (residue (toℕ x % d)) ≡ x
          at = trans (cong (λ t → residue (toℕ x / d * d + t))
                        (trans (toℕ-residue (toℕ x % d)) (m<n⇒m%n≡m small)))
                 (trans (cong residue (trans (ℕP.+-comm (toℕ x / d * d) (toℕ x % d))
                                             (sym (m≡m%n+[m/n]*n (toℕ x) d))))
                        (residue-toℕ x))

      classes-constant : ∀ x y → R x y ≡ true → w x ≡ w y
      classes-constant x y h = trans (low x)
        (trans (cong (w ∘ residue) (R⁻ x y h)) (sym (low y)))

  cycleRelation : ∀ k g → CycleRelation positions k g
  cycleRelation k g = record
    { R       = R
    ; R-refl  = λ x → R⁺ x x refl
    ; R-sym   = λ x y h → R⁺ y x (sym (R⁻ x y h))
    ; R-trans = λ x y z h h′ → R⁺ x z (trans (R⁻ x y h) (R⁻ y z h′))
    ; step    = R-step
    ; closed  = classes-constant
    }
    where open Gcd g

  cycleCount-gcd : ∀ k g → CycleRelation.cycleCount (cycleRelation k g) ≡ gcd (toℕ g) N
  cycleCount-gcd k g = trans
    (count-bij {p = C.isRep} {q = λ (_ : Fin d) → true} down up to from)
    (count-all {p = λ (_ : Fin d) → true} (λ _ → refl))
    where
    open Gcd g
    module C = Classes R (λ x → R⁺ x x refl) (λ x y h → R⁺ y x (sym (R⁻ x y h)))
                         (λ x y z h h′ → R⁺ x z (trans (R⁻ x y h) (R⁻ y z h′)))
    d≤N : d ≤ N
    d≤N = ∣⇒≤ (gcd[m,n]∣n (toℕ g) N)
    down : Fin N → Fin d
    down r = fromℕ< (m%n<n (toℕ r) d)
    up : Fin d → Fin N
    up i = inject≤ i d≤N
    to : ∀ r → C.isRep r ≡ true → true ≡ true × up (down r) ≡ r
    to r h = refl , FP.toℕ-injective (trans (FP.toℕ-inject≤ _ d≤N)
      (trans (FP.toℕ-fromℕ< (m%n<n (toℕ r) d))
        (ℕP.≤-antisym (m%n≤m (toℕ r) d) (subst (toℕ r ≤_) at (C.isRep⁻ r h low (R⁺ r low (sym same)))))))
      where
      small : toℕ r % d < N
      small = ℕP.≤-<-trans (m%n≤m (toℕ r) d) (FP.toℕ<n r)
      low : Fin N
      low = fromℕ< small
      at : toℕ low ≡ toℕ r % d
      at = FP.toℕ-fromℕ< small
      same : toℕ low % d ≡ toℕ r % d
      same = trans (cong (_% d) at) (m%n%n≡m%n (toℕ r) d)
    from : ∀ i → true ≡ true → C.isRep (up i) ≡ true × down (up i) ≡ i
    from i _ = C.isRep⁺ (up i) least , FP.toℕ-injective
        (trans (FP.toℕ-fromℕ< (m%n<n (toℕ (up i)) d)) (trans (cong (_% d) at) own))
      where
      at : toℕ (up i) ≡ toℕ i
      at = FP.toℕ-inject≤ i d≤N
      own : toℕ i % d ≡ toℕ i
      own = m<n⇒m%n≡m (FP.toℕ<n i)
      least : ∀ y → R (up i) y ≡ true → toℕ (up i) ≤ toℕ y
      least y h = subst (_≤ toℕ y)
        (sym (trans at (trans (sym own) (trans (cong (_% d) (sym at)) (R⁻ (up i) y h)))))
        (m%n≤m (toℕ y) d)

  necklaces : ℕ → ℕ
  necklaces k = orbits (colouringAction positions k)

  necklace-count : ∀ k → necklaces k * N ≡ Σ N (λ g → k ^ gcd (toℕ g) N)
  necklace-count k = trans (polya positions k (cycleRelation k))
    (Σ-cong {N} (λ g → cong (k ^_) (cycleCount-gcd k g)))

  -- Rotation of words by one letter.
  module Words (k : ℕ) where
    word : Fin (k ^ N) → Fin N → Fin k
    word = finToFun {k} {N}

    word-injective : ∀ {a b} → word a ≗ word b → a ≡ b
    word-injective {a} {b} h = trans (sym (FP.funToFin-finToFin {N} {k} a))
      (trans (funToFin-cong h) (FP.funToFin-finToFin {N} {k} b))

    rotate : Fin (k ^ N) → Fin (k ^ N)
    rotate c = funToFin (word c ∘ shift 1)

    iterate : ∀ t c i → word (iter t rotate c) i ≡ word c (shift t i)
    iterate zero    c i = sym (cong (word c) (residue-toℕ i))
    iterate (suc t) c i = trans (FP.finToFun-funToFin (word (iter t rotate c) ∘ shift 1) i)
      (trans (iterate t c (shift 1 i))
        (cong (word c) (trans (shift-+ t 1 i) (cong (λ u → shift u i) (ℕP.+-comm t 1)))))

    full-turn : ∀ c → iter N rotate c ≡ c
    full-turn c = word-injective (λ i → trans (iterate N c i)
      (cong (word c) (trans (cong (λ t → shift t i) (sym (ℕP.*-identityˡ N))) (shift-period 1 i))))

    rotate-injective : Injective _≡_ _≡_ rotate
    rotate-injective {a} {b} e = trans (sym (undo a)) (trans (cong (iter (N ∸ 1) rotate) e) (undo b))
      where
      undo : ∀ c → iter (N ∸ 1) rotate (rotate c) ≡ c
      undo c = trans (sym (iter-+ (N ∸ 1) 1 rotate c))
        (trans (cong (λ t → iter t rotate c) (ℕP.m∸n+n≡m (ℕP.n≢0⇒n>0 (Data.Nat.Base.≢-nonZero⁻¹ N))))
          (full-turn c))

    module Rot = CI.Permutation rotate rotate-injective

open Cyclic public using (module Words)

module _ (k : ℕ) where

  -- Words of length d whose period is d, and their rotation classes.
  primitiveCount : ℕ → ℕ
  primitiveCount zero    = 0
  primitiveCount (suc d) = Cyclic.Words.Rot.exact (suc d) k (suc d)

  lyndon : ℕ → ℕ
  lyndon zero    = 0
  lyndon (suc d) = Cyclic.Words.Rot.cyclesOfLength (suc d) k (suc d)

  primitive-necklaces : ∀ d → primitiveCount d ≡ d * lyndon d
  primitive-necklaces zero    = refl
  primitive-necklaces (suc d) = Cyclic.Words.Rot.exact-cycles (suc d) k (suc d)

  -- The words of length N and period d are the periodic extensions of the primitive words of length d.
  private
    module Extend (d N : ℕ) .{{_ : NonZero d}} .{{_ : NonZero N}} (d∣N : d ∣ N) where
      module Cd = Cyclic d
      module CN = Cyclic N
      module Wd = Cyclic.Words d k
      module WN = Cyclic.Words N k

      wrap : Fin N → Fin d
      wrap i = Cd.residue (toℕ i)

      lift : Fin d → Fin N
      lift j = inject≤ j (∣⇒≤ d∣N)

      wrap-lift : ∀ j → wrap (lift j) ≡ j
      wrap-lift j = trans (cong Cd.residue (FP.toℕ-inject≤ j (∣⇒≤ d∣N))) (Cd.residue-toℕ j)

      mod-N-d : ∀ a → (a % N) % d ≡ a % d
      mod-N-d a = go d∣N
        where
        go : d ∣ N → (a % N) % d ≡ a % d
        go (divides q e) = sym (trans (cong (_% d) (trans (m≡m%n+[m/n]*n a N)
              (cong (a % N +_) (trans (cong (a / N *_) e) (sym (ℕP.*-assoc (a / N) q d))))))
            ([m+kn]%n≡m%n (a % N) (a / N * q) d))

      wrap-shift : ∀ t i → wrap (CN.shift t i) ≡ Cd.shift t (wrap i)
      wrap-shift t i = Cd.residue-cong (trans (cong (_% d) (CN.toℕ-residue (t + toℕ i)))
        (trans (mod-N-d (t + toℕ i))
          (sym (trans (cong (λ u → (t + u) % d) (Cd.toℕ-residue (toℕ i))) (Cd.mod-add t (toℕ i))))))

      extend : Fin (k ^ d) → Fin (k ^ N)
      extend c = funToFin (Wd.word c ∘ wrap)

      restrict : Fin (k ^ N) → Fin (k ^ d)
      restrict c = funToFin (WN.word c ∘ lift)

      word-extend : ∀ c i → WN.word (extend c) i ≡ Wd.word c (wrap i)
      word-extend c = FP.finToFun-funToFin (Wd.word c ∘ wrap)

      word-restrict : ∀ c j → Wd.word (restrict c) j ≡ WN.word c (lift j)
      word-restrict c = FP.finToFun-funToFin (WN.word c ∘ lift)

      restrict-extend : ∀ c → restrict (extend c) ≡ c
      restrict-extend c = Wd.word-injective (λ j → trans (word-restrict (extend c) j)
        (trans (word-extend c (lift j)) (cong (Wd.word c) (wrap-lift j))))

      intertwine : ∀ t c → iter t WN.rotate (extend c) ≡ extend (iter t Wd.rotate c)
      intertwine t c = WN.word-injective (λ i → trans (WN.iterate t (extend c) i)
        (trans (word-extend c (CN.shift t i))
          (trans (cong (Wd.word c) (wrap-shift t i))
            (trans (sym (Wd.iterate t c (wrap i))) (sym (word-extend (iter t Wd.rotate c) i))))))

      extend-returns : ∀ t c → iter t WN.rotate (extend c) ≡ extend c → iter t Wd.rotate c ≡ c
      extend-returns t c e = trans (sym (restrict-extend _))
        (trans (cong restrict (trans (sym (intertwine t c)) e)) (restrict-extend c))

      returns-extend : ∀ t c → iter t Wd.rotate c ≡ c → iter t WN.rotate (extend c) ≡ extend c
      returns-extend t c e = trans (intertwine t c) (cong extend e)

      period-extend : ∀ c → WN.Rot.period (extend c) ≡ Wd.Rot.period c
      period-extend c = Data.Nat.Divisibility.∣-antisym
        (WN.Rot.returns⇒∣ (extend c) (Wd.Rot.period c) (returns-extend (Wd.Rot.period c) c (Wd.Rot.period-returns c)))
        (Wd.Rot.returns⇒∣ c (WN.Rot.period (extend c)) (extend-returns (WN.Rot.period (extend c)) c (WN.Rot.period-returns (extend c))))

      extend-restrict : ∀ c → iter d WN.rotate c ≡ c → extend (restrict c) ≡ c
      extend-restrict c e = WN.word-injective (λ i → trans (word-extend (restrict c) i)
        (trans (word-restrict c (wrap i)) (sym (periodic i))))
        where
        turns : ∀ q → iter (q * d) WN.rotate c ≡ c
        turns q = Combinatorics.Orbit.iter-mult {π = WN.rotate} {c} {d} e q
        periodic : ∀ i → WN.word c i ≡ WN.word c (lift (wrap i))
        periodic i = trans (cong (WN.word c) (sym at))
          (trans (sym (WN.iterate (toℕ i / d * d) c (lift (wrap i))))
                 (cong (λ u → WN.word u (lift (wrap i))) (turns (toℕ i / d))))
          where
          low : toℕ (lift (wrap i)) ≡ toℕ i % d
          low = trans (FP.toℕ-inject≤ (wrap i) (∣⇒≤ d∣N)) (Cd.toℕ-residue (toℕ i))
          at : CN.shift (toℕ i / d * d) (lift (wrap i)) ≡ i
          at = trans (cong CN.residue (trans (cong (toℕ i / d * d +_) low)
                 (trans (ℕP.+-comm (toℕ i / d * d) (toℕ i % d)) (sym (m≡m%n+[m/n]*n (toℕ i) d)))))
                 (CN.residue-toℕ i)

      exact-extend : WN.Rot.exact d ≡ Wd.Rot.exact d
      exact-extend = count-bij
        {p = λ c → does (WN.Rot.period c ℕP.≟ d)} {q = λ c → does (Wd.Rot.period c ℕP.≟ d)}
        restrict extend to from
        where
        to : ∀ c → does (WN.Rot.period c ℕP.≟ d) ≡ true →
             does (Wd.Rot.period (restrict c) ℕP.≟ d) ≡ true × extend (restrict c) ≡ c
        to c h = dec-true (Wd.Rot.period (restrict c) ℕP.≟ d)
            (trans (sym (period-extend (restrict c))) (trans (cong WN.Rot.period back) p)) , back
          where
          p : WN.Rot.period c ≡ d
          p = does⁻ (WN.Rot.period c ℕP.≟ d) h
          back : extend (restrict c) ≡ c
          back = extend-restrict c (subst (λ t → iter t WN.rotate c ≡ c) p (WN.Rot.period-returns c))
        from : ∀ c → does (Wd.Rot.period c ℕP.≟ d) ≡ true →
               does (WN.Rot.period (extend c) ℕP.≟ d) ≡ true × restrict (extend c) ≡ c
        from c h = dec-true (WN.Rot.period (extend c) ℕP.≟ d)
            (trans (period-extend c) (does⁻ (Wd.Rot.period c ℕP.≟ d) h)) , restrict-extend c

  primitive-divisor-sum : ∀ N .{{_ : NonZero N}} →
                          k ^ N ≡ Σ (suc N) (λ d → bit (does (toℕ d ∣? N)) * primitiveCount (toℕ d))
  primitive-divisor-sum N = trans (sym all-fixed) (trans (Rot.fixed-divisors N) (Σ-cong {suc N} term))
    where
    open Cyclic.Words N k
    all-fixed : Rot.fixedPow N ≡ k ^ N
    all-fixed = count-all (λ c → dec-true (iter N rotate c FP.≟ c) (full-turn c))
    term : ∀ (d : Fin (suc N)) → bit (does (toℕ d ∣? N)) * Rot.exact (toℕ d)
                                 ≡ bit (does (toℕ d ∣? N)) * primitiveCount (toℕ d)
    term d = bit-guard (does (toℕ d ∣? N)) (λ h → same (toℕ d) (does⁻ (toℕ d ∣? N) h))
      where
      same : ∀ e → e ∣ N → Rot.exact e ≡ primitiveCount e
      same zero    _   = count-none (λ c h → λ-false c h)
        where
        λ-false : ∀ c → does (Rot.period c ℕP.≟ 0) ≡ true → false ≡ true
        λ-false c h with () ← does⁻ (Rot.period c ℕP.≟ 0) h
      same (suc e) e∣N = Extend.exact-extend (suc e) N e∣N

  lyndon-divisor-sum : ∀ N .{{_ : NonZero N}} →
                       k ^ N ≡ Σ (suc N) (λ d → bit (does (toℕ d ∣? N)) * (toℕ d * lyndon (toℕ d)))
  lyndon-divisor-sum N = trans (primitive-divisor-sum N)
    (Σ-cong {suc N} (λ d → cong (bit (does (toℕ d ∣? N)) *_) (primitive-necklaces (toℕ d))))
