{-# OPTIONS --safe --without-K #-}
-- The weighted pair bound from the pair bound.
--
-- `PairBound γ e`: among the clusters with a property P there are at most 12 (#P + γ) ordered pairs of different
-- clusters joined by a dart (abc-lean `IsMapOfGenus.card_le`). It is the only place where the genus enters.
-- `adm-of-pairs`: it implies the weighted bound `Adm` of `Combinatorics.ClusterDecay` (abc-lean
-- `IsMapOfGenus.sum_min_le` and `mul_dartCount_le`) by the layer cake formula  x = #{t < B : t < x}  for x ≤ B.
-- Source of the weighted form: Chiba–Nishizeki, Arboricity and subgraph listing algorithms (1985), Lemma 2 (arboricity argument).
open import Data.Nat.Base using (ℕ)

module Combinatorics.ClusterPairs (nN : ℕ) where

open import Data.Nat.Base using (zero; suc; _+_; _*_; _≤_; _<_; _<ᵇ_; z≤n; s≤s)
open import Data.Nat.Base using (_<ᵇ_)
open import Data.Nat.Properties as ℕP using (*-monoʳ-≤; +-mono-≤; ≤-refl; ≤-trans; <ᵇ⇒<; <⇒<ᵇ; *-comm)
open import Data.Nat.Solver using (module +-*-Solver)
open import Data.Fin.Base using (Fin; toℕ)
open import Data.Bool.Base using (Bool; true; false; _∧_; not)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; cong₂; sym; trans; subst)
open import Combinatorics.FinSum
open import Data.Bool.Properties using (T-≡)
open import Function.Bundles using (Equivalence)
open Equivalence
open import Combinatorics.ClusterMerge using (module Stage)
open Stage nN
open import Combinatorics.ClusterDecay nN using (Adm; ∧-split; ∧-join)
open +-*-Solver
open ℕP.≤-Reasoning

-- Ordered pairs of different clusters with the property P that are joined by a dart.
Adjacent : Mat → (N → Bool) → N → N → Bool
Adjacent e P m n = neb m n ∧ (P m ∧ (P n ∧ (0 <ᵇ e m n)))

record PairBound (γ : ℕ) (e : Mat) : Set where
  field
    pairs-le : ∀ P → ΣN (λ m → ΣN λ n → b2n (Adjacent e P m n)) ≤ 12 * (ΣN (λ m → b2n (P m)) + γ)

-- Layer cake: a number x ≤ B is the number of t < B with t < x.
layer : ∀ B x → x ≤ B → Σ B (λ t → b2n (toℕ t <ᵇ x)) ≡ x
layer zero zero le = refl
layer zero (suc x) ()
layer (suc B) zero le = trans (Σ-cong {suc B} {λ t → b2n (toℕ t <ᵇ 0)} {λ _ → 0} (λ t → refl)) (Σ-0 {suc B})
layer (suc B) (suc x) (s≤s le) = cong suc (layer B x le)

Σ-const : ∀ B x → Σ B (λ _ → x) ≡ B * x
Σ-const zero x = refl
Σ-const (suc B) x = cong (x +_) (Σ-const B x)

b2n-≤ : ∀ {a b : Bool} → (a ≡ true → b ≡ true) → b2n a ≤ b2n b
b2n-≤ {true} {true} h = ≤-refl
b2n-≤ {true} {false} h with h refl
... | ()
b2n-≤ {false} h = z≤n

ltT : ∀ {a b} → (a <ᵇ b) ≡ true → a < b
ltT h = <ᵇ⇒< _ _ (T-≡ .from h)

ltF : ∀ {a b} → a < b → (a <ᵇ b) ≡ true
ltF h = T-≡ .to (<⇒<ᵇ h)

-- r k ≤ min(wm, wn) and r k ≤ B give  r k ≤ #{t < B : t < wm, t < wn} when k > 0.
pw : (r k wm wn B : ℕ) → r * k ≤ B → r * k ≤ wm → r * k ≤ wn →
     r * k ≤ Σ B (λ t → b2n ((toℕ t <ᵇ wm) ∧ ((toℕ t <ᵇ wn) ∧ (0 <ᵇ k))))
pw r zero wm wn B hB hm hn = ≤-trans (ℕP.≤-reflexive (ℕP.*-zeroʳ r)) z≤n
pw r (suc k) wm wn B hB hm hn = begin
  r * suc k                                          ≡⟨ sym (layer B (r * suc k) hB) ⟩
  Σ B (λ t → b2n (toℕ t <ᵇ r * suc k))               ≤⟨ Σ-mono {B} (λ t → b2n-≤ (λ h →
      ∧-join (ltF (≤-trans (ltT h) hm)) (∧-join (ltF (≤-trans (ltT h) hn)) refl))) ⟩
  Σ B (λ t → b2n ((toℕ t <ᵇ wm) ∧ ((toℕ t <ᵇ wn) ∧ true))) ∎

module _ (γ : ℕ) (e : Mat) (esym : ∀ m n → e m n ≡ e n m) (pb : PairBound γ e) where

  adm-of-pairs : Adm γ e
  adm-of-pairs = record { mul-le = go }
    where
      go : ∀ (P : N → Bool) (w : N → ℕ) (B r : ℕ) → (∀ n → w n ≤ B) →
           (∀ m n → (m ≡ n → ⊥) → P m ≡ true → P n ≡ true → r * e m n ≤ w m) →
           r * cnt e (λ m n → neb m n ∧ (P m ∧ P n)) ≤ 12 * (ΣN w + γ * B)
      go P w B r hB light = begin
        r * cnt e R                                         ≡⟨ sym (Σ-*ᴺ r _) ⟩
        ΣN (λ m → r * ΣN λ n → b2n (R m n) * e m n)        ≡⟨ Σ-cong {nN} (λ m → sym (Σ-* {nN} r (λ n → b2n (R m n) * e m n))) ⟩
        ΣN (λ m → ΣN λ n → r * (b2n (R m n) * e m n))      ≤⟨ Σ-mono {nN} (λ m → Σ-mono {nN} (λ n → pair m n)) ⟩
        ΣN (λ m → ΣN λ n → Σ B (T m n))                    ≡⟨ Σ-cong {nN} (λ m → Σ-swap {nN} {B} (T m)) ⟩
        ΣN (λ m → Σ B λ t → ΣN λ n → T m n t)              ≡⟨ Σ-swap {nN} {B} (λ m t → ΣN λ n → T m n t) ⟩
        Σ B (λ t → ΣN λ m → ΣN λ n → T m n t)              ≤⟨ Σ-mono {B} (λ t → pb-t t) ⟩
        Σ B (λ t → 12 * (ΣN (λ m → b2n (Pt t m)) + γ))     ≡⟨ Σ-cong {B} (λ t → ℕP.*-distribˡ-+ 12 (ΣN (λ m → b2n (Pt t m))) γ) ⟩
        Σ B (λ t → 12 * ΣN (λ m → b2n (Pt t m)) + 12 * γ)  ≡⟨ Σ-+ {B} (λ t → 12 * ΣN (λ m → b2n (Pt t m))) (λ _ → 12 * γ) ⟩
        Σ B (λ t → 12 * ΣN (λ m → b2n (Pt t m))) + Σ B (λ _ → 12 * γ)
                                                            ≡⟨ cong₂ _+_ (Σ-* {B} 12 (λ t → ΣN λ m → b2n (Pt t m))) (Σ-const B (12 * γ)) ⟩
        12 * Σ B (λ t → ΣN λ m → b2n (Pt t m)) + B * (12 * γ)
                                                            ≤⟨ +-mono-≤ (*-monoʳ-≤ 12 (≤-trans (ℕP.≤-reflexive (Σ-swap {B} {nN} (λ t m → b2n (Pt t m)))) (≤-trans (Σ-mono {nN} (λ m → Σ-mono {B} (λ t → b2n-≤ (λ h → proj₂ (∧-split h))))) (≤-trans (Σ-mono {nN} (λ m → ℕP.≤-reflexive (layer B (w m) (hB m)))) ≤-refl)))) ≤-refl ⟩
        12 * ΣN w + B * (12 * γ)                            ≡⟨ solve 4 (λ a b g c → c :* a :+ b :* (c :* g) := c :* (a :+ g :* b)) refl (ΣN w) B γ 12 ⟩
        12 * (ΣN w + γ * B) ∎
        where
          R = λ m n → neb m n ∧ (P m ∧ P n)
          Pt : Fin B → N → Bool
          Pt t m = P m ∧ (toℕ t <ᵇ w m)
          T : N → N → Fin B → ℕ
          T m n t = b2n (Adjacent e (Pt t) m n)
          pair-aux : ∀ (b : Bool) (x S : ℕ) → (b ≡ true → r * x ≤ S) → r * (b2n b * x) ≤ S
          pair-aux true x S h = ≤-trans (ℕP.≤-reflexive (cong (r *_) (ℕP.+-identityʳ x))) (h refl)
          pair-aux false x S h = ≤-trans (ℕP.≤-reflexive (ℕP.*-zeroʳ r)) z≤n
          bad : false ≡ true → ⊥
          bad ()
          pair : ∀ m n → r * (b2n (R m n) * e m n) ≤ Σ B (T m n)
          pair m n = pair-aux (R m n) (e m n) _ λ hR →
            let (nb , h1) = ∧-split hR
                (pm , pn) = ∧-split h1
                ne : m ≡ n → ⊥
                ne p = bad (subst (λ b → not b ≡ true) (eqb-≡ p) nb)
                ne' : n ≡ m → ⊥
                ne' p = ne (sym p)
                hm = light m n ne pm pn
                hn = subst (λ x → r * x ≤ w n) (esym n m) (light n m ne' pn pm)
            in ≤-trans (pw r (e m n) (w m) (w n) B (≤-trans hm (hB m)) hm hn)
                 (Σ-mono {B} (λ t → b2n-≤ (λ h →
                   let (a1 , h2) = ∧-split h
                       (a2 , a3) = ∧-split h2
                   in ∧-join nb (∧-join (∧-join pm a1) (∧-join (∧-join pn a2) a3)))))
          pb-t : ∀ t → ΣN (λ m → ΣN λ n → T m n t) ≤ 12 * (ΣN (λ m → b2n (Pt t m)) + γ)
          pb-t t = PairBound.pairs-le pb (Pt t)
