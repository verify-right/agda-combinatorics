{-# OPTIONS --safe --without-K #-}
-- The pair bound for a real state: 2 Er ≤ 12 (Vr + γ).
--
-- A state with padding P (`Combinatorics.ClusterReal.Real`) whose real faces have length at least 3 has
-- Er + 6 ≤ 3 (Vr + 2γ), where Er is the real edge count and Vr the real vertex count; hence 2 Er ≤ 12 (Vr + γ).
-- The face permutation φ = α ∘ σ is injective, hence a permutation of Fin n (`perm-of-inj`: every point of an
-- injective self-map of Fin n is periodic, `Combinatorics.Orbit.periodic`). `three-cycles-fixed≤` bounds its faces.
module Combinatorics.ClusterRealBound where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _+_; _*_; _≤_)
import Data.Nat.Properties as ℕP
open import Data.Nat.Tactic.RingSolver using (solve-∀)
open import Data.Fin.Base using (Fin)
open import Data.Fin.Permutation using (Permutation; permutation; _⟨$⟩ʳ_)
open import Data.Product.Base using (Σ; ∃; _,_; proj₁; proj₂)
open import Data.Empty using (⊥; ⊥-elim)
import Data.Nat.Base
open import Function.Definitions using (Injective)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; cong; sym)
open import Algebra.Properties.CommutativeMonoid.Sum ℕP.+-0-commutativeMonoid using (sum)
open import Combinatorics.Orbit using (iter; periodic)
open import Combinatorics.OrbitCount using (module Count; bit)
open Count using (cycles; sum-≤)
open import Combinatorics.OrbitCountFixed
open import Combinatorics.ShortcutCycles using (cycles-cong)
open import Combinatorics.RotationSystem using (module PairBound)
open import Combinatorics.ClusterContract
open import Combinatorics.ClusterReal
import Data.Fin.Properties as FP
open import Relation.Nullary using (yes; no)
open import Data.Fin.Base using (Fin)

-- An injective self-map of Fin n is a permutation.
perm-of-inj : ∀ {n} (f : Fin n → Fin n) → Injective _≡_ _≡_ f → Σ (Permutation n n) λ p → ∀ x → p ⟨$⟩ʳ x ≡ f x
perm-of-inj {n} f inj = permutation f g rinv linv , λ x → refl
  where
    g : Fin n → Fin n
    g y = iter (proj₁ (periodic inj y)) f y
    rinv : ∀ y → f (g y) ≡ y
    rinv y = proj₂ (proj₂ (periodic inj y))
    linv : ∀ x → g (f x) ≡ x
    linv x = inj (rinv (f x))

private
  arith : ∀ Er P Vr γ cσ cφ n E →
          E ≡ Er + 2 * P → cσ ≡ Vr + P → n + 3 * P ≡ 2 * Er + 4 * P → 3 * cφ ≤ n + 2 * P →
          E + 2 ≤ cσ + cφ + 2 * γ → Er + 6 ≤ 3 * (Vr + 2 * γ)
  arith Er P Vr γ cσ cφ n E hE hσ hn hf eul = ℕP.+-cancelʳ-≤ (2 * Er + 6 * P) (Er + 6) (3 * (Vr + 2 * γ)) step
    where
      lhs : (Er + 6) + (2 * Er + 6 * P) ≡ 3 * (E + 2)
      lhs = trans (solve-∀' Er P) (cong (λ t → 3 * (t + 2)) (sym hE))
        where solve-∀' : ∀ Er P → (Er + 6) + (2 * Er + 6 * P) ≡ 3 * ((Er + 2 * P) + 2)
              solve-∀' = solve-∀
      mid : 3 * (cσ + cφ + 2 * γ) ≤ 3 * (Vr + P) + (n + 2 * P) + 6 * γ
      mid = ℕP.≤-trans (ℕP.≤-reflexive (expand cσ cφ γ))
              (ℕP.≤-trans (ℕP.+-monoˡ-≤ (6 * γ) (ℕP.+-monoʳ-≤ (3 * cσ) hf))
                (ℕP.≤-reflexive (cong (λ t → 3 * t + (n + 2 * P) + 6 * γ) hσ)))
        where
          expand : ∀ a b g → 3 * (a + b + 2 * g) ≡ 3 * a + 3 * b + 6 * g
          expand = solve-∀
      fin : 3 * (Vr + P) + (n + 2 * P) + 6 * γ ≡ (3 * (Vr + 2 * γ)) + (2 * Er + 6 * P)
      fin = trans (reshape Vr P n γ) (trans (cong (λ t → 3 * Vr + 6 * γ + (t + 2 * P)) hn) (final Vr γ Er P))
        where
          reshape : ∀ Vr P n γ → 3 * (Vr + P) + (n + 2 * P) + 6 * γ ≡ 3 * Vr + 6 * γ + ((n + 3 * P) + 2 * P)
          reshape = solve-∀
          final : ∀ Vr γ Er P → 3 * Vr + 6 * γ + ((2 * Er + 4 * P) + 2 * P) ≡ (3 * (Vr + 2 * γ)) + (2 * Er + 6 * P)
          final = solve-∀
      step : (Er + 6) + (2 * Er + 6 * P) ≤ 3 * (Vr + 2 * γ) + (2 * Er + 6 * P)
      step = ℕP.≤-trans (ℕP.≤-reflexive lhs)
               (ℕP.≤-trans (ℕP.*-monoʳ-≤ 3 eul) (ℕP.≤-trans mid (ℕP.≤-reflexive fin)))

fixed-mono : ∀ {n} (f g : Fin n → Fin n) → (∀ x → f x ≡ x → g x ≡ x) → fixed f ≤ fixed g
fixed-mono {n} f g h = sum-≤ _ _ pt
  where
    pt : ∀ x → bit (fixedB f x) ≤ bit (fixedB g x)
    pt x with f x FP.≟ x | g x FP.≟ x
    ... | yes _ | yes _ = ℕP.≤-refl
    ... | yes a | no b = ⊥-elim (b (h x a))
    ... | no _  | _     = Data.Nat.Base.z≤n

-- Real faces have length at least 3: a fixed point of φ is padding (α x = x) and every 2-cycle of φ is a fixed point.
real-pair-bound : ∀ {n γ} (S : State n γ) (R : Real S) →
                  (∀ x → State.α S (State.σ S x) ≡ x → State.α S x ≡ x) →
                  (∀ x → State.α S (State.σ S (State.α S (State.σ S x))) ≡ x → State.α S (State.σ S x) ≡ x) →
                  ∀ Vr Er → cycles (State.σ S) ≡ Vr + Real.P R → State.E S ≡ Er + 2 * Real.P R →
                  2 * Er ≤ 12 * (Vr + γ)
real-pair-bound {n} {γ} S R h1 h2 Vr Er hV hE =
  PairBound.pair-bound Vr Er γ
    (arith Er P Vr γ (cycles σ) (cycles φ) n E hE hV hn hf euler)
  where
    open State S
    open Real R
    φ : Fin n → Fin n
    φ y = α (σ y)
    ainj : Injective _≡_ _≡_ α
    ainj p = trans (sym (α-inv _)) (trans (cong α p) (α-inv _))
    φinj : Injective _≡_ _≡_ φ
    φinj p = σ-inj (ainj p)
    pp : Σ (Permutation n n) λ p → ∀ x → p ⟨$⟩ʳ x ≡ φ x
    pp = perm-of-inj φ φinj
    p = proj₁ pp
    pφ : ∀ x → (p ⟨$⟩ʳ x) ≡ φ x
    pφ = proj₂ pp
    face : 3 * cycles φ ≤ n + 2 * fixed (p ⟨$⟩ʳ_)
    face = ℕP.≤-trans (ℕP.≤-reflexive (cong (3 *_) (sym (cycles-cong pφ)))) (three-cycles-fixed≤ p no2)
      where
        no2 : ∀ x → p ⟨$⟩ʳ (p ⟨$⟩ʳ x) ≡ x → p ⟨$⟩ʳ x ≡ x
        no2 x q = trans (pφ x) (h2 x (trans (sym (cong φ (pφ x))) (trans (sym (pφ (p ⟨$⟩ʳ x))) q)))
    fix≤ : fixed (p ⟨$⟩ʳ_) ≤ P
    fix≤ = ℕP.≤-trans (fixed-mono (p ⟨$⟩ʳ_) α (λ x q → h1 x (trans (sym (pφ x)) q)) ) (ℕP.≤-reflexive (sym P≡))
    hf : 3 * cycles φ ≤ n + 2 * P
    hf = ℕP.≤-trans face (ℕP.+-monoʳ-≤ n (ℕP.*-monoʳ-≤ 2 fix≤))
    hn : n + 3 * P ≡ 2 * Er + 4 * P
    hn = trans (sym bal) (trans (cong (2 *_) hE) (two Er P))
      where two : ∀ a b → 2 * (a + 2 * b) ≡ 2 * a + 4 * b
            two = solve-∀
