{-# OPTIONS --safe --without-K #-}
-- Actions of a finite group on Fin n.
--
-- The group has carrier Fin m. All data are computed by search:
--   * `fibre`: the number of g with g · x ≡ y is the order of the stabiliser of x if y is in the orbit of x,
--     and 0 otherwise;
--   * `orbit-stabilizer`: m ≡ |orbit x| * |stabiliser x|;
--   * `orbit-stabilizer↔`: the bijection Fin m ↔ orbit x × stabiliser x. An element g goes to g · x and to
--     t⁻¹ g, where t = `transport` (g · x) is a chosen element with t · x ≡ g · x.
-- Reference: standard; see e.g. Stanley, Enumerative Combinatorics vol. 2, §7.24.
module Combinatorics.GroupAction where

open import Algebra.Structures using (IsGroup)
open import Data.Bool.Base using (Bool; true; false; T)
open import Data.Bool.Properties using (T-irrelevant; T-≡)
open import Data.Empty using (⊥-elim)
open import Data.Fin.Base using (Fin; toℕ)
open import Data.Fin.Properties using (_≟_; any?)
open import Data.Fin.Permutation using (Permutation; permutation)
open import Data.Nat.Base using (ℕ; _+_; _*_)
import Data.Nat.Properties as ℕP
open import Data.Product.Base using (Σ; Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Function.Bundles using (_↔_; mk↔ₛ′; Equivalence)
open import Relation.Nullary using (yes; no)
open import Relation.Nullary.Decidable using (does; dec-true)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; sym; trans; cong; cong₂; subst; module ≡-Reasoning)
import Algebra.Properties.CommutativeMonoid.Sum ℕP.+-0-commutativeMonoid as Sum
open import Combinatorics.FinSum using (Σ-cong) renaming (Σ to Sum)
open import Combinatorics.Quasimorphism using (bit)
open import Combinatorics.GroupActionCount

record FinGroup (m : ℕ) : Set where
  infixl 7 _∙_
  field
    _∙_     : Fin m → Fin m → Fin m
    ε       : Fin m
    _⁻¹     : Fin m → Fin m
    isGroup : IsGroup _≡_ _∙_ ε _⁻¹
  open IsGroup isGroup public using (assoc; identityˡ; identityʳ; inverseˡ; inverseʳ)

  cancelˡ : ∀ a b → a ⁻¹ ∙ (a ∙ b) ≡ b
  cancelˡ a b = trans (sym (assoc _ _ _)) (trans (cong (_∙ b) (inverseˡ a)) (identityˡ b))

  cancelˡ′ : ∀ a b → a ∙ (a ⁻¹ ∙ b) ≡ b
  cancelˡ′ a b = trans (sym (assoc _ _ _)) (trans (cong (_∙ b) (inverseʳ a)) (identityˡ b))

  translate : Fin m → Permutation m m
  translate a = permutation (a ∙_) (a ⁻¹ ∙_) (cancelˡ′ a) (cancelˡ a)

sum≡Σ : ∀ {n} (f : Fin n → ℕ) → Sum.sum f ≡ Sum n f
sum≡Σ {ℕ.zero}  f = refl
sum≡Σ {ℕ.suc n} f = cong (f Fin.zero +_) (sum≡Σ (λ i → f (Fin.suc i)))

Σ-permute : ∀ {m n} (f : Fin n → ℕ) (π : Permutation m n) →
            Sum n f ≡ Sum m (λ i → f (Data.Fin.Permutation._⟨$⟩ʳ_ π i))
Σ-permute f π = trans (sym (sum≡Σ f)) (trans (Sum.sum-permute f π) (sum≡Σ (λ i → f (Data.Fin.Permutation._⟨$⟩ʳ_ π i))))

record Action {m} (G : FinGroup m) (n : ℕ) : Set where
  open FinGroup G
  field
    act   : Fin m → Fin n → Fin n
    act-ε : ∀ x → act ε x ≡ x
    act-∙ : ∀ g h x → act (g ∙ h) x ≡ act g (act h x)

  act-inverseˡ : ∀ g x → act (g ⁻¹) (act g x) ≡ x
  act-inverseˡ g x = trans (sym (act-∙ _ _ _)) (trans (cong (λ h → act h x) (inverseˡ g)) (act-ε x))

  act-inverseʳ : ∀ g x → act g (act (g ⁻¹) x) ≡ x
  act-inverseʳ g x = trans (sym (act-∙ _ _ _)) (trans (cong (λ h → act h x) (inverseʳ g)) (act-ε x))

  act-injective : ∀ g {x y} → act g x ≡ act g y → x ≡ y
  act-injective g {x} {y} e = trans (sym (act-inverseˡ g x)) (trans (cong (act (g ⁻¹)) e) (act-inverseˡ g y))

  fixes : Fin m → Fin n → Bool
  fixes g x = does (act g x ≟ x)

  inOrbit : Fin n → Fin n → Bool
  inOrbit x y = does (any? (λ g → act g x ≟ y))

  inOrbit⁻ : ∀ x y → inOrbit x y ≡ true → Σ[ g ∈ Fin m ] act g x ≡ y
  inOrbit⁻ x y = does⁻ (any? (λ g → act g x ≟ y))

  inOrbit⁺ : ∀ x y g → act g x ≡ y → inOrbit x y ≡ true
  inOrbit⁺ x y g e = dec-true (any? (λ h → act h x ≟ y)) (g , e)

  inOrbit-refl : ∀ x → inOrbit x x ≡ true
  inOrbit-refl x = inOrbit⁺ x x ε (act-ε x)

  inOrbit-sym : ∀ x y → inOrbit x y ≡ true → inOrbit y x ≡ true
  inOrbit-sym x y h with inOrbit⁻ x y h
  ... | g , e = inOrbit⁺ y x (g ⁻¹) (trans (cong (act (g ⁻¹)) (sym e)) (act-inverseˡ g x))

  inOrbit-trans : ∀ x y z → inOrbit x y ≡ true → inOrbit y z ≡ true → inOrbit x z ≡ true
  inOrbit-trans x y z h k with inOrbit⁻ x y h | inOrbit⁻ y z k
  ... | g , e | g′ , e′ = inOrbit⁺ x z (g′ ∙ g) (trans (act-∙ _ _ _) (trans (cong (act g′) e) e′))

  orbitSize : Fin n → ℕ
  orbitSize x = count (inOrbit x)

  stabSize : Fin n → ℕ
  stabSize x = count (λ g → fixes g x)

  fibre : ∀ x y → count (λ g → does (act g x ≟ y)) ≡ bit (inOrbit x y) * stabSize x
  fibre x y with inOrbit x y in o
  ... | false = count-none (λ g h → trans (sym o) (inOrbit⁺ x y g (does⁻ (act g x ≟ y) h)))
  ... | true with inOrbit⁻ x y o
  ...   | t , e = trans (Σ-permute (λ g → bit (does (act g x ≟ y))) (translate t))
                    (trans (count-iff to from) (sym (ℕP.+-identityʳ _)))
    where
    to : ∀ g → does (act (t ∙ g) x ≟ y) ≡ true → fixes g x ≡ true
    to g h = dec-true (act g x ≟ x)
      (act-injective t (trans (sym (act-∙ _ _ _)) (trans (does⁻ (act (t ∙ g) x ≟ y) h) (sym e))))
    from : ∀ g → fixes g x ≡ true → does (act (t ∙ g) x ≟ y) ≡ true
    from g h = dec-true (act (t ∙ g) x ≟ y)
      (trans (act-∙ _ _ _) (trans (cong (act t) (does⁻ (act g x ≟ x) h)) e))

  orbit-stabilizer : ∀ x → m ≡ orbitSize x * stabSize x
  orbit-stabilizer x = begin
    m                                                 ≡⟨ sym (count-all {p = λ _ → true} (λ _ → refl)) ⟩
    count {m} (λ _ → true)                            ≡⟨ count-fibres (λ _ → true) (λ g → act g x) ⟩
    Sum n (λ y → count (λ g → does (act g x ≟ y)))    ≡⟨ Σ-cong (fibre x) ⟩
    Sum n (λ y → bit (inOrbit x y) * stabSize x)      ≡⟨ Σ-cong (λ y → ℕP.*-comm (bit (inOrbit x y)) (stabSize x)) ⟩
    Sum n (λ y → stabSize x * bit (inOrbit x y))      ≡⟨ Combinatorics.FinSum.Σ-* (stabSize x) (λ y → bit (inOrbit x y)) ⟩
    stabSize x * orbitSize x                          ≡⟨ ℕP.*-comm (stabSize x) (orbitSize x) ⟩
    orbitSize x * stabSize x                          ∎
    where
    open ≡-Reasoning
    import Combinatorics.FinSum

  -- The bijection behind the orbit–stabiliser theorem.
  Orbit : Fin n → Set
  Orbit x = Σ[ y ∈ Fin n ] T (inOrbit x y)

  Stabilizer : Fin n → Set
  Stabilizer x = Σ[ g ∈ Fin m ] T (fixes g x)

  transport : ∀ x → Orbit x → Fin m
  transport x (y , p) = proj₁ (inOrbit⁻ x y (Equivalence.to T-≡ p))

  transport-act : ∀ x (o : Orbit x) → act (transport x o) x ≡ proj₁ o
  transport-act x (y , p) = proj₂ (inOrbit⁻ x y (Equivalence.to T-≡ p))

  orbit-stabilizer↔ : ∀ x → Fin m ↔ (Orbit x × Stabilizer x)
  orbit-stabilizer↔ x = mk↔ₛ′ to from to-from from-to
    where
    point : Fin m → Orbit x
    point g = act g x , Equivalence.from T-≡ (inOrbit⁺ x (act g x) g refl)
    rest : Fin m → Fin m
    rest g = transport x (point g) ⁻¹ ∙ g
    rest-fixes : ∀ g → act (rest g) x ≡ x
    rest-fixes g = trans (act-∙ _ _ _)
      (trans (cong (act (transport x (point g) ⁻¹)) (sym (transport-act x (point g))))
        (act-inverseˡ (transport x (point g)) x))
    to : Fin m → Orbit x × Stabilizer x
    to g = point g , rest g , Equivalence.from T-≡ (dec-true (act (rest g) x ≟ x) (rest-fixes g))
    from : Orbit x × Stabilizer x → Fin m
    from (o , s , _) = transport x o ∙ s
    from-to : ∀ g → from (to g) ≡ g
    from-to g = cancelˡ′ (transport x (point g)) g
    orbit≡ : ∀ {o o′ : Orbit x} → proj₁ o ≡ proj₁ o′ → o ≡ o′
    orbit≡ {y , p} {_ , q} refl = cong (y ,_) (T-irrelevant p q)
    stab≡ : ∀ {s s′ : Stabilizer x} → proj₁ s ≡ proj₁ s′ → s ≡ s′
    stab≡ {g , p} {_ , q} refl = cong (g ,_) (T-irrelevant p q)
    to-from : ∀ os → to (from os) ≡ os
    to-from (o , s , p) = cong₂ _,_ same (stab≡ tail)
      where
      fix : act s x ≡ x
      fix = does⁻ (act s x ≟ x) (Equivalence.to T-≡ p)
      same : point (transport x o ∙ s) ≡ o
      same = orbit≡ (trans (act-∙ _ _ _) (trans (cong (act (transport x o)) fix) (transport-act x o)))
      tail : rest (transport x o ∙ s) ≡ s
      tail = trans (cong (λ u → transport x u ⁻¹ ∙ (transport x o ∙ s)) same) (cancelˡ (transport x o) s)
