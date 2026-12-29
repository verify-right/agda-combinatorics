{-# OPTIONS --safe --without-K #-}
-- The pair bound for a real state with isolated edges: 2 Er ≤ 12 (Vr + γ).
--
-- As `Combinatorics.ClusterRealBound.real-pair-bound`, but real faces of length 2 are allowed provided each of their
-- darts is a fixed point of σ (an isolated edge: both ends have degree one). Such a face costs one extra unit in the
-- face count (`OrbitCountTwo.three-cycles-two≤`), and the number t of its darts is at most Vr, because every
-- such dart is a vertex of its own (`CyclesFixed.fixed≤cycles`). Then Er + 6 ≤ 3 (Vr + 2γ) + t, hence 2 Er ≤ 12 (Vr + γ).
module Combinatorics.ClusterRealBoundTwo where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _+_; _*_; _≤_)
import Data.Nat.Properties as ℕP
open import Data.Nat.Tactic.RingSolver using (solve-∀)
open import Data.Fin.Base using (Fin)
open import Data.Fin.Permutation using (Permutation; permutation; _⟨$⟩ʳ_)
open import Data.Product.Base using (Σ; ∃; _,_; proj₁; proj₂)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Nat.Base using (z≤n)
import Data.Nat.Base
open import Function.Definitions using (Injective)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; cong; sym)
open import Algebra.Properties.CommutativeMonoid.Sum ℕP.+-0-commutativeMonoid using (sum)
open import Combinatorics.Orbit using (iter; periodic)
open import Combinatorics.OrbitCount using (module Count; bit)
open Count using (cycles; sum-≤)
open import Combinatorics.OrbitCount using (bit)
open import Combinatorics.OrbitCountFixed
open import Combinatorics.ShortcutCycles using (cycles-cong)
open import Combinatorics.RotationSystem using (module PairBound)
open import Combinatorics.ClusterContract
open import Combinatorics.ClusterReal
open import Combinatorics.ClusterRealBound using (perm-of-inj; fixed-mono)
open import Combinatorics.OrbitCountTwo using (three-cycles-two≤; two; twoAt)
open import Combinatorics.CyclesFixed using (fixed≤cycles)
import Data.Fin.Properties as FP
open import Relation.Nullary using (Dec; yes; no)
open import Algebra.Properties.CommutativeMonoid.Sum ℕP.+-0-commutativeMonoid using (∑-distrib-+)
open import Data.Fin.Base using (Fin)

private
  arith : ∀ Er P Vr γ cσ cφ n E t →
          E ≡ Er + 2 * P → cσ ≡ Vr + P → n + 3 * P ≡ 2 * Er + 4 * P → 3 * cφ ≤ n + 2 * P + t →
          E + 2 ≤ cσ + cφ + 2 * γ → Er + 6 ≤ 3 * (Vr + 2 * γ) + t
  arith Er P Vr γ cσ cφ n E t hE hσ hn hf eul = ℕP.+-cancelʳ-≤ (2 * Er + 6 * P) (Er + 6) (3 * (Vr + 2 * γ) + t) step
    where
      lhs : (Er + 6) + (2 * Er + 6 * P) ≡ 3 * (E + 2)
      lhs = trans (solve-∀' Er P) (cong (λ t → 3 * (t + 2)) (sym hE))
        where solve-∀' : ∀ Er P → (Er + 6) + (2 * Er + 6 * P) ≡ 3 * ((Er + 2 * P) + 2)
              solve-∀' = solve-∀
      mid : 3 * (cσ + cφ + 2 * γ) ≤ 3 * (Vr + P) + (n + 2 * P + t) + 6 * γ
      mid = ℕP.≤-trans (ℕP.≤-reflexive (expand cσ cφ γ))
              (ℕP.≤-trans (ℕP.+-monoˡ-≤ (6 * γ) (ℕP.+-monoʳ-≤ (3 * cσ) hf))
                (ℕP.≤-reflexive (cong (λ u → 3 * u + (n + 2 * P + t) + 6 * γ) hσ)))
        where
          expand : ∀ a b g → 3 * (a + b + 2 * g) ≡ 3 * a + 3 * b + 6 * g
          expand = solve-∀
      fin : 3 * (Vr + P) + (n + 2 * P + t) + 6 * γ ≡ (3 * (Vr + 2 * γ) + t) + (2 * Er + 6 * P)
      fin = trans (reshape Vr P n γ t) (trans (cong (λ u → 3 * Vr + 6 * γ + (u + 2 * P) + t) hn) (final Vr γ Er P t))
        where
          reshape : ∀ Vr P n γ t → 3 * (Vr + P) + (n + 2 * P + t) + 6 * γ ≡ 3 * Vr + 6 * γ + ((n + 3 * P) + 2 * P) + t
          reshape = solve-∀
          final : ∀ Vr γ Er P t → 3 * Vr + 6 * γ + ((2 * Er + 4 * P) + 2 * P) + t ≡ (3 * (Vr + 2 * γ) + t) + (2 * Er + 6 * P)
          final = solve-∀
      step : (Er + 6) + (2 * Er + 6 * P) ≤ (3 * (Vr + 2 * γ) + t) + (2 * Er + 6 * P)
      step = ℕP.≤-trans (ℕP.≤-reflexive lhs)
               (ℕP.≤-trans (ℕP.*-monoʳ-≤ 3 eul) (ℕP.≤-trans mid (ℕP.≤-reflexive fin)))


final-bound : ∀ Er Vr γ t → Er + 6 ≤ 3 * (Vr + 2 * γ) + t → t ≤ Vr → 2 * Er ≤ 12 * (Vr + γ)
final-bound Er Vr γ t h ht =
  ℕP.≤-trans (ℕP.m≤m+n (2 * Er) 12)
    (ℕP.≤-trans (ℕP.≤-reflexive (eq1 Er))
      (ℕP.≤-trans (ℕP.*-monoʳ-≤ 2 h)
        (ℕP.≤-trans (ℕP.*-monoʳ-≤ 2 (ℕP.+-monoʳ-≤ (3 * (Vr + 2 * γ)) ht))
          (ℕP.≤-trans (ℕP.m≤m+n (2 * (3 * (Vr + 2 * γ) + Vr)) (4 * Vr)) (ℕP.≤-reflexive (eq2 Vr γ))))))
  where
    eq1 : ∀ Er → 2 * Er + 12 ≡ 2 * (Er + 6)
    eq1 = solve-∀
    eq2 : ∀ Vr γ → 2 * (3 * (Vr + 2 * γ) + Vr) + 4 * Vr ≡ 12 * (Vr + γ)
    eq2 = solve-∀

real-pair-bound-two : ∀ {n γ} (S : State n γ) (R : Real S) →
                  (∀ x → State.α S (State.σ S x) ≡ x → State.α S x ≡ x) →
                  (∀ x → State.α S (State.σ S (State.α S (State.σ S x))) ≡ x → (State.α S (State.σ S x) ≡ x → ⊥) → State.σ S x ≡ x) →
                  ∀ Vr Er → cycles (State.σ S) ≡ Vr + Real.P R → State.E S ≡ Er + 2 * Real.P R →
                  2 * Er ≤ 12 * (Vr + γ)
real-pair-bound-two {n} {γ} S R h1 h2 Vr Er hV hE =
  final-bound Er Vr γ t (arith Er P Vr γ (cycles σ) (cycles φ) n E t hE hV hn hf euler) t≤V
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
    f : Fin n → Fin n
    f = p ⟨$⟩ʳ_
    pφ : ∀ x → f x ≡ φ x
    pφ = proj₂ pp
    t : ℕ
    t = two f
    face : 3 * cycles φ ≤ n + 2 * fixed f + t
    face = ℕP.≤-trans (ℕP.≤-reflexive (cong (3 *_) (sym (cycles-cong pφ)))) (three-cycles-two≤ p)
    fix≤ : fixed f ≤ P
    fix≤ = ℕP.≤-trans (fixed-mono f α (λ x q → h1 x (trans (sym (pφ x)) q))) (ℕP.≤-reflexive (sym P≡))
    hf : 3 * cycles φ ≤ n + 2 * P + t
    hf = ℕP.≤-trans face (ℕP.+-monoˡ-≤ t (ℕP.+-monoʳ-≤ n (ℕP.*-monoʳ-≤ 2 fix≤)))
    hn : n + 3 * P ≡ 2 * Er + 4 * P
    hn = trans (sym bal) (trans (cong (2 *_) hE) (two' Er P))
      where two' : ∀ a b → 2 * (a + 2 * b) ≡ 2 * a + 4 * b
            two' = solve-∀
    -- every dart of a face of length 2 is a fixed point of σ other than padding
    σx : ∀ x → (f x ≡ x → ⊥) → f (f x) ≡ x → σ x ≡ x
    σx x nx q = h2 x (trans (cong φ (sym (pφ x))) (trans (sym (pφ (f x))) q)) (λ r → nx (trans (pφ x) r))
    mono : ∀ x → (α x ≡ x → σ x ≡ x) → bit (fixedB α x) ≤ bit (fixedB σ x)
    mono x h with α x FP.≟ x | σ x FP.≟ x
    ... | yes a | yes _ = ℕP.≤-refl
    ... | yes a | no b = ⊥-elim (b (h a))
    ... | no _  | _     = z≤n
    both : ∀ x → (f x ≡ x → ⊥) → σ x ≡ x → 1 + bit (fixedB α x) ≤ bit (fixedB σ x)
    both x nx sx with σ x FP.≟ x | α x FP.≟ x
    ... | yes _ | no _ = ℕP.≤-refl
    ... | yes _ | yes ax = ⊥-elim (nx (trans (pφ x) (trans (cong α sx) ax)))
    ... | no ns | _ = ⊥-elim (ns sx)
    pt : ∀ x → twoAt f x + bit (fixedB α x) ≤ bit (fixedB σ x)
    pt x with f x FP.≟ x | f (f x) FP.≟ x
    ... | yes q | _ = mono x (pad-σ x)
    ... | no nx | no _ = mono x (pad-σ x)
    ... | no nx | yes q = both x nx (σx x nx q)
    t+P≤ : t + P ≤ fixed σ
    t+P≤ = ℕP.≤-trans (ℕP.≤-reflexive (cong (t +_) P≡)) (ℕP.≤-trans (ℕP.≤-reflexive (sym (∑-distrib-+ (twoAt f) (λ x → bit (fixedB α x))))) (sum-≤ _ _ pt))
    t≤V : t ≤ Vr
    t≤V = ℕP.+-cancelʳ-≤ P t Vr (ℕP.≤-trans t+P≤ (ℕP.≤-trans (fixed≤cycles σ) (ℕP.≤-reflexive hV)))
