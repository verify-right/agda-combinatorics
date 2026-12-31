{-# OPTIONS --safe --without-K #-}
-- Counting subsets of Fin n given by Boolean tests.
--
--   * `count-bij`: mutually inverse maps between two subsets give equal counts;
--   * `Classes.partition`: for a decidable equivalence relation R on Fin n, a sum over Fin n is the sum over the
--     least representatives r of the sums over the classes of r;
--   * `Classes.invariant-count`: exactly k ^ (number of classes) maps Fin n → Fin k are constant on the classes.
--     Maps are coded by Fin (k ^ n) through `Data.Fin.Base.finToFun`.
module Combinatorics.GroupActionCount where

open import Data.Bool.Base using (Bool; true; false; _∧_)
open import Data.Bool.Properties using () renaming (_≟_ to _≟ᵇ_)
open import Data.Empty using (⊥-elim)
open import Data.Fin.Base using (Fin; zero; suc; toℕ; finToFun; funToFin)
open import Data.Fin.Properties using (_≟_; toℕ-injective; all?; finToFun-funToFin; funToFin-finToFin)
open import Data.List.Base using (length; lookup; allFin)
import Data.List.Extrema.Nat as Ext
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _^_; _<_; _≤_; z≤n; s≤s)
import Data.Nat.Properties as ℕP
open import Data.Product.Base using (Σ-syntax; _,_; _×_; proj₁; proj₂)
open import Data.Sum.Base using (inj₁; inj₂)
open import Function.Base using (_∘_)
open import Function.Bundles using (_↔_; Inverse)
open import Relation.Nullary using (Dec; yes; no)
open import Relation.Nullary.Decidable using (does; dec-true; _→?_)
open import Relation.Binary.PropositionalEquality
  using (_≡_; _≗_; refl; sym; trans; cong; cong₂; subst; module ≡-Reasoning)
import Axiom.UniquenessOfIdentityProofs as UIP
open import Combinatorics.FinSum using (Σ; Σ-cong; Σ-swap; Σ-δ; Σ-*; Σ-0; δ; δ-≡; δ-≢)
open import Combinatorics.Quasimorphism using (bit)
open import Combinatorics.FinSelect using (sel; sel-length; sel-unique; sel-mem⁺)
open import Counting.Enumeration using (enumerated)

private variable
  m n k : ℕ
  a b : Bool

count : (Fin n → Bool) → ℕ
count {n} p = Σ n (λ x → bit (p x))

does⁻ : ∀ {P : Set} (d : Dec P) → does d ≡ true → P
does⁻ (yes p) _ = p

∧⁻ˡ : a ∧ b ≡ true → a ≡ true
∧⁻ˡ {true} _ = refl

∧⁻ʳ : a ∧ b ≡ true → b ≡ true
∧⁻ʳ {true} h = h

∧⁺ : a ≡ true → b ≡ true → a ∧ b ≡ true
∧⁺ refl refl = refl

iff : (a ≡ true → b ≡ true) → (b ≡ true → a ≡ true) → a ≡ b
iff {true}  {b}     f g = sym (f refl)
iff {false} {false} f g = refl
iff {false} {true}  f g = g refl

bit-∧ : ∀ a b → bit (a ∧ b) ≡ bit a * bit b
bit-∧ true  b = sym (ℕP.+-identityʳ (bit b))
bit-∧ false b = refl

-- A factor that is constant where the indicator holds.
bit-guard : ∀ a {u v} → (a ≡ true → u ≡ v) → bit a * u ≡ bit a * v
bit-guard true  h = cong (1 *_) (h refl)
bit-guard false h = refl

count-cong : {p q : Fin n → Bool} → (∀ x → p x ≡ q x) → count p ≡ count q
count-cong h = Σ-cong (λ x → cong bit (h x))

count-iff : {p q : Fin n → Bool} → (∀ x → p x ≡ true → q x ≡ true) → (∀ x → q x ≡ true → p x ≡ true) →
            count p ≡ count q
count-iff f g = count-cong (λ x → iff (f x) (g x))

Σ-const : ∀ n c → Σ n (λ _ → c) ≡ n * c
Σ-const zero    c = refl
Σ-const (suc n) c = cong (c +_) (Σ-const n c)

count-all : {p : Fin n → Bool} → (∀ x → p x ≡ true) → count p ≡ n
count-all {n} h = trans (Σ-cong (λ x → cong bit (h x))) (trans (Σ-const n 1) (ℕP.*-identityʳ n))

count-none : {p : Fin n → Bool} → (∀ x → p x ≡ true → false ≡ true) → count p ≡ 0
count-none {n} {p} h = trans (Σ-cong (λ x → cong bit (iff (h x) (λ ())))) (Σ-0 {n})

Σ-δ₁ : (a : Fin n) → Σ n (λ x → δ x a) ≡ 1
Σ-δ₁ {n} a = trans (Σ-cong (λ x → sym (ℕP.*-identityʳ (δ x a)))) (Σ-δ (λ _ → 1) a)

bit-δ : (p : Bool) (x a : Fin n) → (p ≡ true → x ≡ a) → (x ≡ a → p ≡ true) → bit p ≡ δ x a
bit-δ p x a f g with x ≟ a
... | yes e = trans (cong bit (g e)) (sym (δ-≡ e))
... | no ne = trans (cong bit (iff {p} {false} (λ h → ⊥-elim (ne (f h))) (λ ()))) (sym (δ-≢ ne))

count-one : {p : Fin n → Bool} (a : Fin n) → p a ≡ true → (∀ x → p x ≡ true → x ≡ a) → count p ≡ 1
count-one {p = p} a pa u = trans (Σ-cong (λ x → bit-δ (p x) x a (u x) (λ { refl → pa }))) (Σ-δ₁ a)

count-pos : {p : Fin n → Bool} (x : Fin n) → p x ≡ true → 0 < count p
count-pos {p = p} zero h = ℕP.≤-trans (ℕP.≤-reflexive (cong bit (sym h))) (ℕP.m≤m+n _ _)
count-pos {p = p} (suc x) h = ℕP.≤-trans (count-pos {p = p ∘ suc} x h) (ℕP.m≤n+m _ (bit (p zero)))

-- Splitting a count along the fibres of f.
count-fibres : (p : Fin m → Bool) (f : Fin m → Fin n) →
               count p ≡ Σ n (λ y → count (λ x → p x ∧ does (f x ≟ y)))
count-fibres {m} {n} p f = trans (Σ-cong point) (Σ-swap (λ x y → bit (p x ∧ does (f x ≟ y))))
  where
  point : ∀ x → bit (p x) ≡ Σ n (λ y → bit (p x ∧ does (f x ≟ y)))
  point x = sym (begin
    Σ n (λ y → bit (p x ∧ does (f x ≟ y)))  ≡⟨ Σ-cong (λ y → bit-∧ (p x) (does (f x ≟ y))) ⟩
    Σ n (λ y → bit (p x) * bit (does (f x ≟ y)))
      ≡⟨ Σ-cong (λ y → cong (bit (p x) *_) (bit-δ (does (f x ≟ y)) y (f x)
           (λ h → sym (does⁻ (f x ≟ y) h)) (λ e → dec-true (f x ≟ y) (sym e)))) ⟩
    Σ n (λ y → bit (p x) * δ y (f x))        ≡⟨ Σ-* (bit (p x)) (λ y → δ y (f x)) ⟩
    bit (p x) * Σ n (λ y → δ y (f x))        ≡⟨ cong (bit (p x) *_) (Σ-δ₁ (f x)) ⟩
    bit (p x) * 1                            ≡⟨ ℕP.*-identityʳ (bit (p x)) ⟩
    bit (p x)                                ∎)
    where open ≡-Reasoning

count-bij : {p : Fin m → Bool} {q : Fin n → Bool} (f : Fin m → Fin n) (g : Fin n → Fin m) →
            (∀ x → p x ≡ true → q (f x) ≡ true × g (f x) ≡ x) →
            (∀ y → q y ≡ true → p (g y) ≡ true × f (g y) ≡ y) → count p ≡ count q
count-bij {m} {n} {p} {q} f g to from = trans (count-fibres p f) (Σ-cong fibre)
  where
  fibre : ∀ y → count (λ x → p x ∧ does (f x ≟ y)) ≡ bit (q y)
  fibre y with q y in qy
  ... | true = count-one (g y)
          (∧⁺ (proj₁ (from y qy)) (dec-true (f (g y) ≟ y) (proj₂ (from y qy))))
          (λ x h → trans (sym (proj₂ (to x (∧⁻ˡ h))))
                         (cong g (does⁻ (f x ≟ y) (∧⁻ʳ {p x} h))))
  ... | false = count-none (λ x h →
          trans (sym qy) (subst (λ z → q z ≡ true) (does⁻ (f x ≟ y) (∧⁻ʳ {p x} h)) (proj₁ (to x (∧⁻ˡ h)))))

-- The least argument at which a test succeeds.
record Minimum (p : ℕ → Bool) : Set where
  field
    value : ℕ
    holds : p value ≡ true
    least : ∀ j → p j ≡ true → value ≤ j

search : (p : ℕ → Bool) (n : ℕ) → p n ≡ true → Minimum p
search p n h = go n 0 (λ j _ → z≤n) (subst (λ t → p t ≡ true) (sym (ℕP.+-identityʳ n)) h)
  where
  go : ∀ fuel i → (∀ j → p j ≡ true → i ≤ j) → p (fuel + i) ≡ true → Minimum p
  go fuel i below top with p i in pi
  ... | true  = record { value = i ; holds = pi ; least = below }
  go zero i below top | false with () ← trans (sym pi) top
  go (suc fuel) i below top | false =
    go fuel (suc i) above (subst (λ t → p t ≡ true) (sym (ℕP.+-suc fuel i)) top)
    where
    above : ∀ j → p j ≡ true → suc i ≤ j
    above j pj with ℕP.m≤n⇒m<n∨m≡n (below j pj)
    ... | inj₁ i<j = i<j
    ... | inj₂ refl with () ← trans (sym pi) pj

-- Equivalence classes of a decidable equivalence relation on Fin n.
module Classes {n : ℕ} (R : Fin n → Fin n → Bool)
               (R-refl : ∀ x → R x x ≡ true)
               (R-sym : ∀ x y → R x y ≡ true → R y x ≡ true)
               (R-trans : ∀ x y z → R x y ≡ true → R y z ≡ true → R x z ≡ true) where

  private
    least? : (r : Fin n) → Dec (∀ y → R r y ≡ true → toℕ r ≤ toℕ y)
    least? r = all? (λ y → (R r y ≟ᵇ true) →? (toℕ r ℕP.≤? toℕ y))

  isRep : Fin n → Bool
  isRep r = does (least? r)

  isRep⁻ : ∀ r → isRep r ≡ true → ∀ y → R r y ≡ true → toℕ r ≤ toℕ y
  isRep⁻ r = does⁻ (least? r)

  isRep⁺ : ∀ r → (∀ y → R r y ≡ true → toℕ r ≤ toℕ y) → isRep r ≡ true
  isRep⁺ r = dec-true (least? r)

  private
    pick : (x : Fin n) → Σ[ r ∈ Fin n ] (R x r ≡ true × (∀ y → R x y ≡ true → toℕ r ≤ toℕ y))
    pick x = r , Ext.argmin-all toℕ {P = λ y → R x y ≡ true} (R-refl x) (all-filter _ (allFin n)) , least
      where
      open import Data.List.Base using (filter)
      open import Data.List.Relation.Unary.All using () renaming (lookup to All-lookup)
      open import Data.List.Relation.Unary.All.Properties using (all-filter)
      open import Data.List.Membership.Propositional.Properties using (∈-filter⁺; ∈-allFin)
      cands = filter (λ y → R x y ≟ᵇ true) (allFin n)
      r = Ext.argmin toℕ x cands
      least : ∀ y → R x y ≡ true → toℕ r ≤ toℕ y
      least y h = All-lookup (Ext.f[argmin]≤f[xs] {f = toℕ} x cands) (∈-filter⁺ (λ z → R x z ≟ᵇ true) (∈-allFin y) h)

  rep : Fin n → Fin n
  rep x = proj₁ (pick x)

  related-rep : ∀ x → R x (rep x) ≡ true
  related-rep x = proj₁ (proj₂ (pick x))

  rep-isRep : ∀ x → isRep (rep x) ≡ true
  rep-isRep x = isRep⁺ (rep x) (λ y h → proj₂ (proj₂ (pick x)) y (R-trans x (rep x) y (related-rep x) h))

  rep-unique : ∀ r x → isRep r ≡ true → R r x ≡ true → r ≡ rep x
  rep-unique r x ir rx = toℕ-injective (ℕP.≤-antisym
    (isRep⁻ r ir (rep x) (R-trans r x (rep x) rx (related-rep x)))
    (proj₂ (proj₂ (pick x)) r (R-sym r x rx)))

  one-rep : ∀ x → count (λ r → isRep r ∧ R r x) ≡ 1
  one-rep x = count-one (rep x) (∧⁺ (rep-isRep x) (R-sym x (rep x) (related-rep x)))
                        (λ r h → rep-unique r x (∧⁻ˡ h) (∧⁻ʳ {isRep r} h))

  partition : (f : Fin n → ℕ) → Σ n f ≡ Σ n (λ r → bit (isRep r) * Σ n (λ x → bit (R r x) * f x))
  partition f = begin
    Σ n f                                                        ≡⟨ Σ-cong split ⟩
    Σ n (λ x → Σ n (λ r → bit (isRep r) * (bit (R r x) * f x)))  ≡⟨ Σ-swap (λ x r → bit (isRep r) * (bit (R r x) * f x)) ⟩
    Σ n (λ r → Σ n (λ x → bit (isRep r) * (bit (R r x) * f x)))  ≡⟨ Σ-cong (λ r → Σ-* (bit (isRep r)) (λ x → bit (R r x) * f x)) ⟩
    Σ n (λ r → bit (isRep r) * Σ n (λ x → bit (R r x) * f x))    ∎
    where
    open ≡-Reasoning
    split : ∀ x → f x ≡ Σ n (λ r → bit (isRep r) * (bit (R r x) * f x))
    split x = sym (begin
      Σ n (λ r → bit (isRep r) * (bit (R r x) * f x))
        ≡⟨ Σ-cong (λ r → trans (sym (ℕP.*-assoc (bit (isRep r)) (bit (R r x)) (f x)))
             (trans (cong (_* f x) (sym (bit-∧ (isRep r) (R r x)))) (ℕP.*-comm _ (f x)))) ⟩
      Σ n (λ r → f x * bit (isRep r ∧ R r x))  ≡⟨ Σ-* (f x) (λ r → bit (isRep r ∧ R r x)) ⟩
      f x * count (λ r → isRep r ∧ R r x)      ≡⟨ cong (f x *_) (one-rep x) ⟩
      f x * 1                                  ≡⟨ ℕP.*-identityʳ (f x) ⟩
      f x                                      ∎)

  -- The representatives, numbered.
  private
    Rep : Set
    Rep = Σ[ r ∈ Fin n ] isRep r ≡ true

    numbering : Rep ↔ Fin (length (sel isRep))
    numbering = enumerated (sel isRep) (UIP.Decidable⇒UIP.≡-irrelevant _≟ᵇ_) (sel-unique isRep)
      (all-sel isRep) (sel-mem⁺ isRep)
      where
      open import Data.List.Relation.Unary.All using (All; tabulate)
      open import Combinatorics.FinSelect using (sel-mem⁻)
      all-sel : (p : Fin n → Bool) → All (λ x → p x ≡ true) (sel p)
      all-sel p = tabulate (sel-mem⁻ p)

    #reps : length (sel isRep) ≡ count isRep
    #reps = sel-length isRep

    numbering′ : Rep ↔ Fin (count isRep)
    numbering′ = subst (λ t → Rep ↔ Fin t) #reps numbering

  Invariant : (Fin n → Fin k) → Set
  Invariant w = ∀ x y → R x y ≡ true → w x ≡ w y

  private
    funToFin-cong : ∀ {m} {f g : Fin m → Fin k} → f ≗ g → funToFin f ≡ funToFin g
    funToFin-cong {m = zero}  h = refl
    funToFin-cong {m = suc m} h = cong₂ Data.Fin.Base.combine (h zero) (funToFin-cong (h ∘ suc))

  invariant? : (c : Fin (k ^ n)) → Dec (Invariant (finToFun {k} {n} c))
  invariant? c = all? (λ x → all? (λ y → (R x y ≟ᵇ true) →? (finToFun c x ≟ finToFun c y)))

  invariant-count : ∀ k → count (λ c → does (invariant? {k} c)) ≡ k ^ count isRep
  invariant-count k = trans
    (count-bij {p = λ c → does (invariant? {k} c)} {q = λ _ → true} restrict extend to from)
    (count-all {p = λ _ → true} (λ _ → refl))
    where
    open Inverse numbering′ renaming (to to index; from to element)
    cls : Fin n → Fin (count isRep)
    cls x = index (rep x , rep-isRep x)
    point : Fin (count isRep) → Fin n
    point i = proj₁ (element i)
    restrict : Fin (k ^ n) → Fin (k ^ count isRep)
    restrict c = funToFin (finToFun c ∘ point)
    extend : Fin (k ^ count isRep) → Fin (k ^ n)
    extend d = funToFin (finToFun d ∘ cls)
    cls-rel : ∀ x y → R x y ≡ true → cls x ≡ cls y
    cls-rel x y h = cong index (same (rep-unique (rep x) y (rep-isRep x)
        (R-trans (rep x) x y (R-sym x (rep x) (related-rep x)) h)))
      where
      same : ∀ {r s} {p : isRep r ≡ true} {q : isRep s ≡ true} → r ≡ s → _≡_ {A = Rep} (r , p) (s , q)
      same {p = p} {q} refl = cong (_ ,_) (UIP.Decidable⇒UIP.≡-irrelevant _≟ᵇ_ p q)
    cls-point : ∀ i → cls (point i) ≡ i
    cls-point i = trans (cong index (same (sym (rep-unique (point i) (point i) (proj₂ (element i)) (R-refl _)))))
                        (strictlyInverseˡ i)
      where
      same : ∀ {r s} {p : isRep r ≡ true} {q : isRep s ≡ true} → r ≡ s → _≡_ {A = Rep} (r , p) (s , q)
      same {p = p} {q} refl = cong (_ ,_) (UIP.Decidable⇒UIP.≡-irrelevant _≟ᵇ_ p q)
    point-cls : ∀ x → point (cls x) ≡ rep x
    point-cls x = cong proj₁ (strictlyInverseʳ (rep x , rep-isRep x))
    to : ∀ c → does (invariant? c) ≡ true → true ≡ true × extend (restrict c) ≡ c
    to c h = refl , trans (funToFin-cong back) (funToFin-finToFin {n} {k} c)
      where
      back : ∀ x → finToFun (restrict c) (cls x) ≡ finToFun c x
      back x = trans (finToFun-funToFin (finToFun c ∘ point) (cls x))
        (trans (cong (finToFun c) (point-cls x))
          (sym (does⁻ (invariant? c) h x (rep x) (related-rep x))))
    from : ∀ d → true ≡ true → does (invariant? (extend d)) ≡ true × restrict (extend d) ≡ d
    from d _ = dec-true (invariant? (extend d)) inv , trans (funToFin-cong back) (funToFin-finToFin {count isRep} {k} d)
      where
      inv : Invariant (finToFun {k} {n} (extend d))
      inv x y h = trans (finToFun-funToFin (finToFun d ∘ cls) x)
        (trans (cong (finToFun d) (cls-rel x y h)) (sym (finToFun-funToFin (finToFun d ∘ cls) y)))
      back : ∀ i → finToFun (extend d) (point i) ≡ finToFun d i
      back i = trans (finToFun-funToFin (finToFun d ∘ cls) (point i)) (cong (finToFun d) (cls-point i))
