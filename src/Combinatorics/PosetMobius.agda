{-# OPTIONS --safe --without-K #-}
-- Möbius inversion on a finite poset (Fin n, ≤) with values in a commutative ring.
--
-- `zeta f x` is Σ_{y ≤ x} f y. `invert g` solves zeta f ≈ g by the recursion f x = g x − Σ_{y < x} f y, which
-- terminates because the number of elements below x decreases. Results:
--   * `zeta-invert`, `invert-zeta`: the two maps are mutually inverse;
--   * `zeta-μ`: Σ_{z ≤ x} μ y z ≈ δ y x, the defining property of the Möbius function μ;
--   * `mobius-inversion`: invert g x ≈ Σ_y g y * μ y x.
-- References: G.-C. Rota, On the foundations of combinatorial theory I (1964), Proposition 2; Stanley,
-- Enumerative Combinatorics vol. 1, Proposition 3.7.1.
open import Algebra.Bundles using (CommutativeRing)
open import Data.Bool.Base using (Bool; true; false; _∧_; not)
open import Data.Fin.Base using (Fin)
open import Data.Nat.Base using (ℕ)
open import Relation.Binary.PropositionalEquality using (_≡_)

module Combinatorics.PosetMobius
  {c ℓ} (R : CommutativeRing c ℓ) {n : ℕ} (le : Fin n → Fin n → Bool)
  (le-refl : ∀ x → le x x ≡ true)
  (le-antisym : ∀ x y → le x y ≡ true → le y x ≡ true → x ≡ y)
  (le-trans : ∀ x y z → le x y ≡ true → le y z ≡ true → le x z ≡ true)
  where

open CommutativeRing R hiding (zero)
open import Data.Empty using (⊥-elim)
open import Data.Fin.Base using (zero; suc)
open import Data.Fin.Properties using (_≟_)
open import Data.Nat.Base as ℕ using (zero; suc; z≤n; s≤s)
import Data.Nat.Properties as ℕP
open import Function.Base using (_∘_)
open import Relation.Nullary using (yes; no)
open import Relation.Nullary.Decidable using (does; dec-true; dec-false)
import Relation.Binary.PropositionalEquality as ≡
open import Algebra.Properties.CommutativeMonoid.Sum +-commutativeMonoid
  using (sum; sum-cong-≋; ∑-distrib-+; ∑-comm; sum-replicate-zero)
open import Algebra.Properties.Semiring.Sum semiring using (*-distribˡ-sum)
open import Algebra.Properties.Ring ring using (+-cancelʳ)
open import Relation.Binary.Reasoning.Setoid setoid
open import Combinatorics.GroupActionCount using (count; count-pos; does⁻)
open import Combinatorics.FinSum using () renaming (Σ to Sum)
open import Combinatorics.Quasimorphism using (bit)

-- [p] a.
when : Bool → Carrier → Carrier
when true  a = a
when false a = 0#

lt : Fin n → Fin n → Bool
lt y x = le y x ∧ not (does (y ≟ x))

δ : Fin n → Fin n → Carrier
δ y x = when (does (y ≟ x)) 1#

height : Fin n → ℕ
height x = count (λ y → le y x)

private
  lt-le : ∀ y x → lt y x ≡ true → le y x ≡ true
  lt-le y x h with le y x
  ... | true = ≡.refl

  lt-≢ : ∀ y x → lt y x ≡ true → y ≡ x → Data.Empty.⊥
  lt-≢ y x h e with le y x | y ≟ x
  ... | true  | no ne = ne e
  ... | true  | yes _ with () ← h
  ... | false | _ with () ← h

  count-mono : ∀ {m} (p q : Fin m → Bool) → (∀ i → p i ≡ true → q i ≡ true) → count p ℕ.≤ count q
  count-mono {zero}  p q h = z≤n
  count-mono {suc m} p q h = ℕP.+-mono-≤ (head (p zero) (q zero) (h zero)) (count-mono (p ∘ suc) (q ∘ suc) (h ∘ suc))
    where
    head : ∀ a b → (a ≡ true → b ≡ true) → bit a ℕ.≤ bit b
    head false b _ = z≤n
    head true  b f rewrite f ≡.refl = s≤s z≤n

  count-strict : ∀ {m} (p q : Fin m → Bool) → (∀ i → p i ≡ true → q i ≡ true) →
                 ∀ j → p j ≡ false → q j ≡ true → count p ℕ.< count q
  count-strict p q h zero pj qj rewrite pj | qj = s≤s (count-mono (p ∘ suc) (q ∘ suc) (h ∘ suc))
  count-strict p q h (suc j) pj qj =
    ℕP.+-mono-≤-< (head (p zero) (q zero) (h zero)) (count-strict (p ∘ suc) (q ∘ suc) (h ∘ suc) j pj qj)
    where
    head : ∀ a b → (a ≡ true → b ≡ true) → bit a ℕ.≤ bit b
    head false b _ = z≤n
    head true  b f rewrite f ≡.refl = s≤s z≤n

height-lt : ∀ y x → lt y x ≡ true → height y ℕ.< height x
height-lt y x h = count-strict (λ z → le z y) (λ z → le z x)
  (λ z k → le-trans z y x k (lt-le y x h)) x notbelow (le-refl x)
  where
  notbelow : le x y ≡ false
  notbelow with le x y in e
  ... | false = ≡.refl
  ... | true  = ⊥-elim (lt-≢ y x h (le-antisym y x (lt-le y x h) e))

height-pos : ∀ x → 0 ℕ.< height x
height-pos x = count-pos {p = λ y → le y x} x (le-refl x)

zeta : (Fin n → Carrier) → Fin n → Carrier
zeta f x = sum (λ y → when (le y x) (f y))

below : (Fin n → Carrier) → Fin n → Carrier
below f x = sum (λ y → when (lt y x) (f y))

private
  when-cong : ∀ b {u v} → (b ≡ true → u ≈ v) → when b u ≈ when b v
  when-cong true  h = h ≡.refl
  when-cong false h = refl

  below-cong : ∀ {f g} x → (∀ y → lt y x ≡ true → f y ≈ g y) → below f x ≈ below g x
  below-cong x h = sum-cong-≋ (λ y → when-cong (lt y x) (h y))

  pick : ∀ {m} (f : Fin m → Carrier) x → sum (λ y → when (does (y ≟ x)) (f y)) ≈ f x
  pick {suc m} f zero = trans (+-congˡ (sum-replicate-zero m)) (+-identityʳ _)
  pick {suc m} f (suc x) = trans (+-identityˡ _) (pick (f ∘ suc) x)

zeta-split : ∀ f x → zeta f x ≈ f x + below f x
zeta-split f x = begin
  zeta f x                                                  ≈⟨ sum-cong-≋ point ⟩
  sum (λ y → when (does (y ≟ x)) (f y) + when (lt y x) (f y))
    ≈⟨ ∑-distrib-+ (λ y → when (does (y ≟ x)) (f y)) (λ y → when (lt y x) (f y)) ⟩
  sum (λ y → when (does (y ≟ x)) (f y)) + below f x         ≈⟨ +-congʳ (pick f x) ⟩
  f x + below f x                                           ∎
  where
  point : ∀ y → when (le y x) (f y) ≈ when (does (y ≟ x)) (f y) + when (lt y x) (f y)
  point y with y ≟ x
  ... | yes ≡.refl rewrite le-refl y = sym (+-identityʳ _)
  ... | no _ with le y x
  ...   | true  = sym (+-identityˡ _)
  ...   | false = sym (+-identityˡ _)

private
  solve : ℕ → (Fin n → Carrier) → Fin n → Carrier
  solve zero    g x = 0#
  solve (suc k) g x = g x - below (solve k g) x

  stable : ∀ g k l x → height x ℕ.≤ k → height x ℕ.≤ l → solve k g x ≈ solve l g x
  stable g zero    l       x hk _ = ⊥-elim (ℕP.<⇒≱ (height-pos x) hk)
  stable g (suc k) zero    x _ hl = ⊥-elim (ℕP.<⇒≱ (height-pos x) hl)
  stable g (suc k) (suc l) x hk hl = +-congˡ (-‿cong (below-cong x (λ y h →
    stable g k l y (ℕP.≤-pred (ℕP.≤-trans (height-lt y x h) hk)) (ℕP.≤-pred (ℕP.≤-trans (height-lt y x h) hl)))))

invert : (Fin n → Carrier) → Fin n → Carrier
invert g x = solve (height x) g x

invert-rec : ∀ g x → invert g x ≈ g x - below (invert g) x
invert-rec g x = trans (stable g (height x) (suc (height x)) x ℕP.≤-refl (ℕP.n≤1+n _))
  (+-congˡ (-‿cong (below-cong x (λ y h →
    stable g (height x) (height y) y (ℕP.<⇒≤ (height-lt y x h)) ℕP.≤-refl))))

zeta-invert : ∀ g x → zeta (invert g) x ≈ g x
zeta-invert g x = begin
  zeta (invert g) x                              ≈⟨ zeta-split (invert g) x ⟩
  invert g x + below (invert g) x                ≈⟨ +-congʳ (invert-rec g x) ⟩
  (g x - below (invert g) x) + below (invert g) x ≈⟨ +-assoc _ _ _ ⟩
  g x + (- below (invert g) x + below (invert g) x) ≈⟨ +-congˡ (-‿inverseˡ _) ⟩
  g x + 0#                                       ≈⟨ +-identityʳ _ ⟩
  g x                                            ∎

zeta-injective : ∀ f g → (∀ x → zeta f x ≈ zeta g x) → ∀ x → f x ≈ g x
zeta-injective f g h x = go (height x) x ℕP.≤-refl
  where
  go : ∀ k x → height x ℕ.≤ k → f x ≈ g x
  go zero    x hk = ⊥-elim (ℕP.<⇒≱ (height-pos x) hk)
  go (suc k) x hk = +-cancelʳ (below g x) (f x) (g x) (begin
    f x + below g x  ≈⟨ +-congˡ (sym (below-cong x (λ y l → go k y (ℕP.≤-pred (ℕP.≤-trans (height-lt y x l) hk))))) ⟩
    f x + below f x  ≈⟨ sym (zeta-split f x) ⟩
    zeta f x         ≈⟨ h x ⟩
    zeta g x         ≈⟨ zeta-split g x ⟩
    g x + below g x  ∎)

invert-zeta : ∀ f x → invert (zeta f) x ≈ f x
invert-zeta f = zeta-injective (invert (zeta f)) f (zeta-invert (zeta f))

μ : Fin n → Fin n → Carrier
μ y = invert (δ y)

zeta-μ : ∀ y x → zeta (μ y) x ≈ δ y x
zeta-μ y = zeta-invert (δ y)

mobius-inversion : ∀ g x → invert g x ≈ sum (λ y → g y * μ y x)
mobius-inversion g = zeta-injective (invert g) F (λ x → trans (zeta-invert g x) (sym (zetaF x)))
  where
  F : Fin n → Carrier
  F x = sum (λ y → g y * μ y x)
  scale : ∀ b a (h : Fin n → Carrier) → when b (sum (λ y → a y * h y)) ≈ sum (λ y → a y * when b (h y))
  scale true  a h = refl
  scale false a h = sym (trans (sum-cong-≋ (λ y → zeroʳ (a y))) (sum-replicate-zero n))
  only : ∀ x y → g y * δ y x ≈ when (does (y ≟ x)) (g y)
  only x y with does (y ≟ x)
  ... | true  = *-identityʳ _
  ... | false = zeroʳ _
  zetaF : ∀ x → zeta F x ≈ g x
  zetaF x = begin
    zeta F x                                              ≈⟨ sum-cong-≋ (λ z → scale (le z x) g (λ y → μ y z)) ⟩
    sum (λ z → sum (λ y → g y * when (le z x) (μ y z)))   ≈⟨ ∑-comm (λ z y → g y * when (le z x) (μ y z)) ⟩
    sum (λ y → sum (λ z → g y * when (le z x) (μ y z)))
      ≈⟨ sum-cong-≋ (λ y → sym (*-distribˡ-sum (g y) (λ z → when (le z x) (μ y z)))) ⟩
    sum (λ y → g y * zeta (μ y) x)                        ≈⟨ sum-cong-≋ (λ y → *-congˡ (zeta-μ y x)) ⟩
    sum (λ y → g y * δ y x)                               ≈⟨ sum-cong-≋ (only x) ⟩
    sum (λ y → when (does (y ≟ x)) (g y))                 ≈⟨ pick g x ⟩
    g x                                                   ∎
