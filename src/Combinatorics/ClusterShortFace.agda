{-# OPTIONS --safe --without-K #-}
-- Edges of short faces can be deleted.
--
-- With φ = α ∘ σ:
--   * a loop face (σ x = α x ≠ x) whose vertex has degree at least 3 (σ y ≠ x for y = α x) gives the deletable edge {x, α x};
--   * a bigon face (φ (φ x) = x, φ x ≠ x, σ x ≠ x) gives the deletable edge {σ x, φ x}. The edges {σ x, φ x} and
--     {σ (φ x), x} of the bigon join the same two vertices, so deleting one leaves the other.
-- A loop face at a vertex of degree 2 is a one-loop component, removed by `Combinatorics.ClusterComponentRemoval`.
module Combinatorics.ClusterShortFace where

open import Data.Nat.Base as ℕ using (ℕ; _+_; _*_; _<_; _≤_; s≤s; z≤n)
import Data.Nat.Properties as ℕP
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Fin.Base as Fin using (Fin)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; cong; cong₂; sym)
open import Combinatorics.Shortcut
open import Combinatorics.TranspositionCycles using (tr; tr-i)
open import Combinatorics.ClusterComponents
open import Combinatorics.FinSum using (Σ; δ; δ-≡)
open import Combinatorics.ClusterMatrix using (module Deletion; edgeMat)

module _ {n γ c} (S : StateC n γ c) where
  open StateC S

  α-sw : ∀ {z w} → α z ≡ w → z ≡ α w
  α-sw p = trans (sym (α-inv _)) (cong α p)

  loop-deletable : (x y : Fin n) → α x ≡ y → σ x ≡ y → (x ≡ y → ⊥) → (σ y ≡ x → ⊥) → DeletableC S x y
  loop-deletable x y αx σx xy σy = record
    { d≢e = xy ; αd = αx ; n1 = λ p → xy (trans (sym p) σx) ; n2 = n2 ; n3 = n3 }
    where
      yx : y ≡ x → ⊥
      yx p = xy (sym p)
      αy : α y ≡ x
      αy = trans (cong α (sym αx)) (α-inv x)
      n2 : sc σ x y ≡ y → ⊥
      n2 q = yx (σ-inj (trans (trans (sym (sc-miss σ x y yx σy)) q) (sym σx)))
      ψ : Fin n → Fin n
      ψ z = α (σ (tr x y z))
      ψx : ψ x ≡ α (σ y)
      ψx = cong (λ z → α (σ z)) (tr-i x y x refl)
      n3 : sc ψ y x ≡ x → ⊥
      n3 q = yx (σ-inj (trans (trans (α-sw (trans (sym ψx) (trans (sym (sc-miss ψ y x xy ψ≢)) q))) αx) (sym σx)))
        where
          ψ≢ : ψ x ≡ y → ⊥
          ψ≢ p = σy (trans (α-sw (trans (sym ψx) p)) αy)

  bigon-deletable : (x : Fin n) → (σ x ≡ x → ⊥) → (∀ z → α z ≡ z → σ z ≡ z) → (α (σ x) ≡ x → ⊥) →
                    α (σ (α (σ x))) ≡ x → DeletableC S (σ x) (α (σ x))
  bigon-deletable x σx pad hφ b = record
    { d≢e = d≢e ; αd = refl ; n1 = n1 ; n2 = n2 ; n3 = n3 }
    where
      d e : Fin n
      d = σ x
      e = α d
      d≢e : d ≡ e → ⊥
      d≢e p = σx (σ-inj (pad d (sym p)))
      n1 : σ d ≡ d → ⊥
      n1 p = σx (σ-inj p)
      αe : α e ≡ d
      αe = α-inv d
      σe : σ e ≡ d → ⊥
      σe p = hφ (σ-inj p)
      n2 : sc σ d e ≡ e → ⊥
      n2 q = σx (sym (trans (sym b) (trans (cong α (trans (sym (sc-miss σ d e (λ r → d≢e (sym r)) σe)) q)) αe)))
      ψ : Fin n → Fin n
      ψ z = α (σ (tr d e z))
      ψd : ψ d ≡ x
      ψd = trans (cong (λ z → α (σ z)) (tr-i d e d refl)) b
      n3 : sc ψ e d ≡ d → ⊥
      n3 q = σx (sym (trans (sym ψd) (trans (sym (sc-miss ψ e d d≢e ψ≢)) q)))
        where
          ψ≢ : ψ d ≡ e → ⊥
          ψ≢ p = hφ (trans (sym p) ψd)

  -- The bigon's other edge {σ (φ x), x} stays in the padded matrix, so both pairs (cl d, cl e), (cl e, cl d) stay adjacent.

Σ-≥ : ∀ {m} (f : Fin m → ℕ) (z : Fin m) → f z ≤ Σ m f
Σ-≥ {ℕ.suc m} f Fin.zero = ℕP.m≤m+n _ _
Σ-≥ {ℕ.suc m} f (Fin.suc z) = ℕP.≤-trans (Σ-≥ (λ i → f (Fin.suc i)) z) (ℕP.m≤n+m _ _)

module Parallel {n γ c} (nN : ℕ) (S : StateC n γ c) (cl : Fin n → Fin nN) where
  open StateC S
  module _ (cσ : ∀ z → cl (σ z) ≡ cl z) (x : Fin n) (σx : σ x ≡ x → ⊥) (pad : ∀ z → α z ≡ z → σ z ≡ z)
           (hφ : α (σ x) ≡ x → ⊥) (b : α (σ (α (σ x))) ≡ x) where
    D = bigon-deletable S x σx pad hφ b
    d e : Fin n
    d = σ x
    e = α d
    open Deletion nN cl α α-inv d e (DeletableC.d≢e D) refl

    xd : x ≡ d → ⊥
    xd p = σx (sym p)
    xe : x ≡ e → ⊥
    xe p = hφ (sym p)
    σe≡αx : σ e ≡ α x
    σe≡αx = α-sw S b
    σed : σ e ≡ d → ⊥
    σed p = hφ (σ-inj p)
    σee : σ e ≡ e → ⊥
    σee p = σx (sym (trans (sym b) (trans (cong α p) (α-inv d))))

    pos-de : 0 < edgeMat nN cl α' (cl d) (cl e)
    pos-de = ℕP.<-≤-trans (s≤s z≤n) (ℕP.≤-trans (ℕP.≤-reflexive (sym term)) (Σ-≥ _ x))
      where
        term : δ (cl x) (cl d) * δ (cl (α' x)) (cl e) ≡ 1
        term = trans (cong₂ _*_ (δ-≡ (sym (cσ x))) (δ-≡ (trans (cong cl (a'o x xd xe)) (trans (cong cl (sym σe≡αx)) (cσ e))))) refl

    pos-ed : 0 < edgeMat nN cl α' (cl e) (cl d)
    pos-ed = ℕP.<-≤-trans (s≤s z≤n) (ℕP.≤-trans (ℕP.≤-reflexive (sym term)) (Σ-≥ _ (σ e)))
      where
        term : δ (cl (σ e)) (cl e) * δ (cl (α' (σ e))) (cl d) ≡ 1
        term = trans (cong₂ _*_ (δ-≡ (cσ e)) (δ-≡ (trans (cong cl (trans (a'o (σ e) σed' σee) b)) (sym (cσ x))))) refl
          where σed' = σed
