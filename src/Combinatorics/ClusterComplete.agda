{-# OPTIONS --safe --without-K #-}
-- Contraction keeps the other darts of a cycle together.
--
-- With ρ = σ ∘ tr d e and σ' = sc (sc ρ d) e, let z and w be darts other than d and e.  If w is reached from z
-- along ρ, then it is reached along σ': `reach-contract`.  Together with `Combinatorics.ClusterIdentify.contract-reach`
-- the cycles of σ' are the cycles of ρ with d and e removed.
-- Each σ'-step from z skips at most the two darts d, e, which are the only darts ρ visits between two others
-- (`skip`); `reach-contract` follows by strong induction on the length of the ρ-path.
module Combinatorics.ClusterComplete where

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _<_; s≤s; z≤n)
open import Data.Nat.Induction using (<-rec)
import Data.Nat.Properties as ℕP
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Fin.Base using (Fin)
import Data.Fin.Properties as FP
open import Data.Product.Base using (_,_; _×_; proj₁; proj₂)
open import Function.Definitions using (Injective)
open import Relation.Nullary using (Dec; yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; cong; sym)
open import Combinatorics.Orbit using (iter)
open import Combinatorics.Shortcut
open import Combinatorics.ShortcutCycles using (Reach; reach-trans)
open import Combinatorics.TranspositionCycles using (tr; tr-inj)

module _ {n : ℕ} (σ : Fin n → Fin n) (inj : Injective _≡_ _≡_ σ) (d e : Fin n) (d≢e : d ≡ e → ⊥)
         (c2 : sc (λ y → σ (tr d e y)) d e ≡ e → ⊥) where

  ρ : Fin n → Fin n
  ρ y = σ (tr d e y)

  t1 : Fin n → Fin n
  t1 = sc ρ d

  σ' : Fin n → Fin n
  σ' = sc t1 e

  good : Fin n → Set
  good y = (y ≡ d → ⊥) × (y ≡ e → ⊥)

  bad : Fin n → Set
  bad y = (y ≡ d) ⊎ (y ≡ e)

  ρinj : ∀ {a b} → ρ a ≡ ρ b → a ≡ b
  ρinj p = tr-inj d e d≢e (inj p)

  e≢d : e ≡ d → ⊥
  e≢d p = d≢e (sym p)

  -- The shapes of one σ'-step from a dart z other than d and e.
  data Skip (z : Fin n) : Set where
    sk1 : good (ρ z) → σ' z ≡ ρ z → Skip z
    sk2 : bad (ρ z) → good (σ' z) → σ' z ≡ ρ (ρ z) → Skip z
    sk3 : bad (ρ z) → bad (ρ (ρ z)) → good (σ' z) → σ' z ≡ ρ (ρ (ρ z)) → Skip z

  at-e : ∀ z → (z ≡ e → ⊥) → t1 z ≡ e → σ' z ≡ t1 e
  at-e z ze h = sc-hit t1 e z ze h

  skip : ∀ z → good z → Skip z
  skip z (zd , ze) = go (ρ z FP.≟ d) (ρ z FP.≟ e)
    where
      go : Dec (ρ z ≡ d) → Dec (ρ z ≡ e) → Skip z
      go (no pd) (no pe) = sk1 (pd , pe) (trans (sc-miss t1 e z ze (λ h → pe (trans (sym t1z) h))) t1z)
        where t1z = sc-miss ρ d z zd pd
      go (no pd) (yes pe) = goE (ρ e FP.≟ d)
        where
          s : σ' z ≡ t1 e
          s = at-e z ze (trans (sc-miss ρ d z zd pd) pe)
          goE : Dec (ρ e ≡ d) → Skip z
          goE (yes h) = sk3 (inj₂ pe) (inj₁ (trans (cong ρ pe) h)) (gd , ge) eq
            where
              t1e : t1 e ≡ ρ d
              t1e = sc-hit ρ d e e≢d h
              eq : σ' z ≡ ρ (ρ (ρ z))
              eq = trans s (trans t1e (sym (trans (cong (λ u → ρ (ρ u)) pe) (cong ρ h))))
              gd : σ' z ≡ d → ⊥
              gd q = d≢e (ρinj (trans (trans (sym (trans s t1e)) q) (sym h)))
              ge : σ' z ≡ e → ⊥
              ge q = c2 (trans (sym s) q)
          goE (no h) = sk2 (inj₂ pe) (gd , ge) (trans s (trans t1e (cong ρ (sym pe))))
            where
              t1e : t1 e ≡ ρ e
              t1e = sc-miss ρ d e e≢d h
              gd : σ' z ≡ d → ⊥
              gd q = h (trans (sym t1e) (trans (sym s) q))
              ge : σ' z ≡ e → ⊥
              ge q = c2 (trans (sym s) q)
      go (yes pd) _ = goQ (ρ d FP.≟ e)
        where
          t1z : t1 z ≡ ρ d
          t1z = sc-hit ρ d z zd pd
          goQ : Dec (ρ d ≡ e) → Skip z
          goQ (no qe) = sk2 (inj₁ pd) (gd , ge) (trans s (cong ρ (sym pd)))
            where
              s : σ' z ≡ ρ d
              s = trans (sc-miss t1 e z ze (λ h → qe (trans (sym t1z) h))) t1z
              gd : σ' z ≡ d → ⊥
              gd q = zd (sym (ρinj (trans (trans (sym s) q) (sym pd))))
              ge : σ' z ≡ e → ⊥
              ge q = qe (trans (sym s) q)
          goQ (yes qe) = goH (ρ e FP.≟ d)
            where
              s : σ' z ≡ t1 e
              s = at-e z ze (trans t1z qe)
              goH : Dec (ρ e ≡ d) → Skip z
              goH (yes h) = ⊥-elim (ze (sym (ρinj (trans h (sym pd)))))
              goH (no h) = sk3 (inj₁ pd) (inj₂ (trans (cong ρ pd) qe)) (gd , ge)
                               (trans s (trans t1e (sym (cong ρ (trans (cong ρ pd) qe)))))
                where
                  t1e : t1 e ≡ ρ e
                  t1e = sc-miss ρ d e e≢d h
                  gd : σ' z ≡ d → ⊥
                  gd q = h (trans (sym t1e) (trans (sym s) q))
                  ge : σ' z ≡ e → ⊥
                  ge q = c2 (trans (sym s) q)

  bad⊥ : ∀ {y} → bad y → good y → ⊥
  bad⊥ (inj₁ p) (a , _) = a p
  bad⊥ (inj₂ p) (_ , b) = b p

  iter-front : ∀ k z → iter (suc k) ρ z ≡ iter k ρ (ρ z)
  iter-front zero z = refl
  iter-front (suc k) z = cong ρ (iter-front k z)

  Rec : ℕ → Set
  Rec k = ∀ m → m < k → ∀ z → good z → good (iter m ρ z) → Reach σ' z (iter m ρ z)

  subst-R : ∀ {z a b} → a ≡ b → Reach σ' z a → Reach σ' z b
  subst-R refl r = r

  subst-good : ∀ {a b} → a ≡ b → good a → good b
  subst-good refl g = g

  use : ∀ {k} → Rec k → ∀ z {k1 y} → iter k ρ z ≡ iter k1 ρ y → σ' z ≡ y → good y → k1 < k →
        good (iter k ρ z) → Reach σ' z (iter k ρ z)
  use rec z {k1} {y} wq eq gy lt gw = subst-R (sym wq) (reach-trans (1 , eq) (rec k1 lt y gy (subst-good wq gw)))

  lt1 : ∀ k → k < suc k
  lt1 = ℕP.n<1+n
  lt2 : ∀ k → k < suc (suc k)
  lt2 k = ℕP.<-trans (lt1 k) (lt1 (suc k))
  lt3 : ∀ k → k < suc (suc (suc k))
  lt3 k = ℕP.<-trans (lt2 k) (lt1 (suc (suc k)))

  dispatch : ∀ k0 → Rec (suc k0) → ∀ z → good (iter (suc k0) ρ z) → Skip z → Reach σ' z (iter (suc k0) ρ z)
  dispatch k0 rec z gw (sk1 g eq) = use rec z (iter-front k0 z) eq g (lt1 k0) gw
  dispatch zero rec z gw (sk2 b g eq) = ⊥-elim (bad⊥ b gw)
  dispatch (suc k1) rec z gw (sk2 b g eq) =
    use rec z (trans (trans (iter-front (suc k1) z) (iter-front k1 (ρ z))) (cong (iter k1 ρ) (sym eq))) refl g (lt2 k1) gw
  dispatch zero rec z gw (sk3 b b2 g eq) = ⊥-elim (bad⊥ b gw)
  dispatch (suc zero) rec z gw (sk3 b b2 g eq) = ⊥-elim (bad⊥ b2 gw)
  dispatch (suc (suc k1)) rec z gw (sk3 b b2 g eq) =
    use rec z (trans (trans (trans (iter-front (suc (suc k1)) z) (iter-front (suc k1) (ρ z)))
                            (iter-front k1 (ρ (ρ z)))) (cong (iter k1 ρ) (sym eq))) refl g (lt3 k1) gw

  -- Darts other than d, e joined by a ρ-path are joined by a σ'-path.
  reach-contract : ∀ k z → good z → good (iter k ρ z) → Reach σ' z (iter k ρ z)
  reach-contract k = <-rec (λ k → ∀ z → good z → good (iter k ρ z) → Reach σ' z (iter k ρ z)) (λ k r → step k (λ m lt → r {m} lt)) k
    where
      step : ∀ k → Rec k → ∀ z → good z → good (iter k ρ z) → Reach σ' z (iter k ρ z)
      step zero rec z gz gw = 0 , refl
      step (suc k0) rec z gz gw = dispatch k0 rec z gw (skip z gz)
