{-# OPTIONS --safe --without-K #-}
-- Burnside's lemma (Cauchy–Frobenius) and Pólya's count of colourings.
--
--   * `burnside`: #orbits * |G| ≡ Σ_g |Fix g|. Orbits are counted by their least points (`orbits`).
--   * `polya`: for the action of G on the k-colourings of Fin n,
--     #orbits of colourings * |G| ≡ Σ_g k ^ c(g), where c(g) is the number of orbits of the point map of g,
--     given here as the number of classes of any equivalence relation that describes them (`cycleRelation`).
-- Proof of `burnside`: count pairs (g, x) with g · x ≡ x. Summing over x first gives Σ_x |stabiliser x|. The
-- points of one orbit have stabilisers of equal order, so each orbit contributes |orbit| * |stabiliser| = |G|.
-- References: Stanley, Enumerative Combinatorics vol. 2, Lemma 7.24.5 and Theorem 7.24.4; the statement of
-- `burnside` is Mathlib's `MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group`.
module Combinatorics.Burnside where

open import Data.Bool.Base using (Bool; true)
open import Data.Fin.Base using (Fin; finToFun; funToFin; combine)
open import Data.Fin.Properties using (_≟_; finToFun-funToFin; funToFin-finToFin)
open import Data.Nat.Base using (ℕ; zero; suc; _*_; _^_; NonZero)
import Data.Nat.Properties as ℕP
open import Function.Base using (_∘_)
open import Relation.Nullary.Decidable using (does; dec-true)
open import Relation.Binary.PropositionalEquality
  using (_≡_; _≗_; refl; sym; trans; cong; cong₂; subst; module ≡-Reasoning)
open import Combinatorics.FinSum using (Σ-cong; Σ-swap; Σ-*) renaming (Σ to Sum)
open import Combinatorics.Quasimorphism using (bit)
open import Combinatorics.GroupActionCount
open import Combinatorics.GroupAction

private variable m n : ℕ

module _ {G : FinGroup m} (A : Action G n) where
  open Action A
  open Classes inOrbit inOrbit-refl inOrbit-sym inOrbit-trans public
    using (isRep; rep; related-rep; rep-isRep; rep-unique)
  private module C = Classes inOrbit inOrbit-refl inOrbit-sym inOrbit-trans

  orbits : ℕ
  orbits = count isRep

  fixedCount : Fin m → ℕ
  fixedCount g = count (fixes g)

  private
    instance
      order≢0 : NonZero m
      order≢0 = Data.Fin.Properties.nonZeroIndex (FinGroup.ε G)

    orbit≢0 : ∀ x → NonZero (orbitSize x)
    orbit≢0 x = Data.Nat.Base.>-nonZero (count-pos {p = inOrbit x} x (inOrbit-refl x))

    orbit-const : ∀ r x → inOrbit r x ≡ true → orbitSize x ≡ orbitSize r
    orbit-const r x h = count-iff {p = inOrbit x} {q = inOrbit r}
      (λ y k → inOrbit-trans r x y h k) (λ y k → inOrbit-trans x r y (inOrbit-sym r x h) k)

  stab-const : ∀ r x → inOrbit r x ≡ true → stabSize x ≡ stabSize r
  stab-const r x h = ℕP.*-cancelˡ-≡ (stabSize x) (stabSize r) (orbitSize r) {{orbit≢0 r}} (begin
    orbitSize r * stabSize x  ≡⟨ cong (_* stabSize x) (sym (orbit-const r x h)) ⟩
    orbitSize x * stabSize x  ≡⟨ sym (orbit-stabilizer x) ⟩
    m                         ≡⟨ orbit-stabilizer r ⟩
    orbitSize r * stabSize r  ∎)
    where open ≡-Reasoning

  burnside : orbits * m ≡ Sum m fixedCount
  burnside = sym (begin
    Sum m fixedCount                     ≡⟨ Σ-swap (λ g x → bit (fixes g x)) ⟩
    Sum n stabSize                       ≡⟨ C.partition stabSize ⟩
    Sum n (λ r → bit (isRep r) * Sum n (λ x → bit (inOrbit r x) * stabSize x))
                                         ≡⟨ Σ-cong (λ r → cong (bit (isRep r) *_) (orbit r)) ⟩
    Sum n (λ r → bit (isRep r) * m)      ≡⟨ Σ-cong (λ r → ℕP.*-comm (bit (isRep r)) m) ⟩
    Sum n (λ r → m * bit (isRep r))      ≡⟨ Σ-* m (λ r → bit (isRep r)) ⟩
    m * orbits                           ≡⟨ ℕP.*-comm m orbits ⟩
    orbits * m                           ∎)
    where
    open ≡-Reasoning
    orbit : ∀ r → Sum n (λ x → bit (inOrbit r x) * stabSize x) ≡ m
    orbit r = begin
      Sum n (λ x → bit (inOrbit r x) * stabSize x)
        ≡⟨ Σ-cong (λ x → trans (bit-guard (inOrbit r x) (stab-const r x))
                               (ℕP.*-comm (bit (inOrbit r x)) (stabSize r))) ⟩
      Sum n (λ x → stabSize r * bit (inOrbit r x))  ≡⟨ Σ-* (stabSize r) (λ x → bit (inOrbit r x)) ⟩
      stabSize r * orbitSize r                      ≡⟨ ℕP.*-comm (stabSize r) (orbitSize r) ⟩
      orbitSize r * stabSize r                      ≡⟨ sym (orbit-stabilizer r) ⟩
      m                                             ∎

funToFin-cong : ∀ {k} {f g : Fin n → Fin k} → f ≗ g → funToFin f ≡ funToFin g
funToFin-cong {zero}  h = refl
funToFin-cong {suc n} h = cong₂ combine (h Fin.zero) (funToFin-cong (h ∘ Fin.suc))

module _ {G : FinGroup m} (A : Action G n) (k : ℕ) where
  open FinGroup G
  open Action A

  private
    move : Fin m → Fin (k ^ n) → Fin (k ^ n)
    move g c = funToFin (finToFun c ∘ act (g ⁻¹))

    decode : ∀ g c x → finToFun (move g c) x ≡ finToFun c (act (g ⁻¹) x)
    decode g c = finToFun-funToFin (finToFun c ∘ act (g ⁻¹))

    ε⁻¹-acts : ∀ x → act (ε ⁻¹) x ≡ x
    ε⁻¹-acts x = trans (cong (act (ε ⁻¹)) (sym (act-ε x))) (act-inverseˡ ε x)

    inv-∙ : ∀ g h x → act ((g ∙ h) ⁻¹) x ≡ act (h ⁻¹) (act (g ⁻¹) x)
    inv-∙ g h x = act-injective (g ∙ h) (trans (act-inverseʳ (g ∙ h) x) (sym
      (trans (act-∙ g h _) (trans (cong (act g) (act-inverseʳ h _)) (act-inverseʳ g x)))))

  colouringAction : Action G (k ^ n)
  colouringAction = record
    { act   = move
    ; act-ε = λ c → trans (funToFin-cong (λ x → cong (finToFun c) (ε⁻¹-acts x))) (funToFin-finToFin {n} {k} c)
    ; act-∙ = λ g h c → funToFin-cong (λ x → trans (cong (finToFun c) (inv-∙ g h x))
                                                    (sym (decode h c (act (g ⁻¹) x))))
    }

  -- An equivalence relation whose classes are the cycles of the point map of g.
  record CycleRelation (g : Fin m) : Set where
    field
      R       : Fin n → Fin n → Bool
      R-refl  : ∀ x → R x x ≡ true
      R-sym   : ∀ x y → R x y ≡ true → R y x ≡ true
      R-trans : ∀ x y z → R x y ≡ true → R y z ≡ true → R x z ≡ true
      step    : ∀ x → R x (act g x) ≡ true
      closed  : (w : Fin n → Fin k) → (∀ x → w (act g x) ≡ w x) → ∀ x y → R x y ≡ true → w x ≡ w y
    open Classes R R-refl R-sym R-trans public using (Invariant; invariant?; invariant-count) renaming (isRep to cycleRep)
    cycleCount : ℕ
    cycleCount = count cycleRep

  fixedColourings : ∀ g (c : CycleRelation g) → fixedCount colouringAction g ≡ k ^ CycleRelation.cycleCount c
  fixedColourings g c = trans (count-iff to from) (invariant-count k)
    where
    open CycleRelation c
    fixes′ = Action.fixes colouringAction
    to : ∀ w → fixes′ g w ≡ true → does (invariant? {k} w) ≡ true
    to w h = dec-true (invariant? w) (closed (finToFun w) back)
      where
      same : move g w ≡ w
      same = does⁻ (move g w ≟ w) h
      back : ∀ x → finToFun w (act g x) ≡ finToFun w x
      back x = trans (cong (λ d → finToFun {k} {n} d (act g x)) (sym same))
                 (trans (decode g w (act g x)) (cong (finToFun w) (act-inverseˡ g x)))
    from : ∀ w → does (invariant? {k} w) ≡ true → fixes′ g w ≡ true
    from w h = dec-true (move g w ≟ w) (trans (funToFin-cong back) (funToFin-finToFin {n} {k} w))
      where
      inv : Invariant (finToFun {k} {n} w)
      inv = does⁻ (invariant? w) h
      back : ∀ x → finToFun w (act (g ⁻¹) x) ≡ finToFun w x
      back x = inv _ _ (subst (λ y → R (act (g ⁻¹) x) y ≡ true) (act-inverseʳ g x) (step (act (g ⁻¹) x)))

  polya : (c : ∀ g → CycleRelation g) →
          orbits colouringAction * m ≡ Sum m (λ g → k ^ CycleRelation.cycleCount (c g))
  polya c = trans (burnside colouringAction) (Σ-cong (λ g → fixedColourings g (c g)))
