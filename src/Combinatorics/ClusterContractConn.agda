{-# OPTIONS --safe --without-K #-}
-- Contracting an edge between two different vertices keeps a rotation system connected.
--
-- Let {d, e} be a contractible edge (`ContractibleC`), ρ = σ ∘ tr d e and σ' = sc (sc ρ d) e. The darts d and e become
-- padding. `contract-conn` lifts walks of S to walks of the contracted state along the dart map π that fixes the other
-- darts, sends d to the first dart outside {d, e} after d along ρ, and sends e likewise. With X = σ e and Y = σ d,
--   π d = π X,   π e = π Y,
-- since σ' skips d and e (`Combinatorics.ClusterComplete.skip`). The σ-cycle of e is a walk from X to e (the vertex
-- of e), and that of d a walk from Y to d; they are walks of σ' ending at π e and π d. Since d and e lie on different
-- σ-cycles (`nr`), the walk never meets the other deleted dart.
module Combinatorics.ClusterContractConn where

open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Fin.Base using (Fin)
import Data.Fin.Properties as FP
open import Data.Product.Base using (_×_; _,_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Nullary using (Dec; yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; cong; sym; subst)
open import Relation.Binary.Construct.Closure.ReflexiveTransitive using (Star; ε; _◅_; _◅◅_)
open import Combinatorics.Orbit using (iter)
open import Combinatorics.Shortcut
open import Combinatorics.ShortcutCycles using (Reach; reach-sym)
open import Combinatorics.TranspositionCycles using (tr; tr-i; tr-j; tr-o)
import Combinatorics.ClusterComplete as CCm
open import Combinatorics.ClusterComponents
open import Combinatorics.ClusterConnected

private variable n : ℕ

iter-front : ∀ {n} (σ : Fin n → Fin n) k z → iter (suc k) σ z ≡ iter k σ (σ z)
iter-front σ zero z = refl
iter-front σ (suc k) z = cong σ (iter-front σ k z)

module ContrConn {γ c} (S : StateC n γ c) (d e : Fin n) (C : ContractibleC S d e) where
  open StateC S
  open ContractibleC C

  ρ σ' α' : Fin n → Fin n
  ρ y = σ (tr d e y)
  σ' = sc (sc ρ d) e
  α' y = tr d e (α y)

  private
    ed : e ≡ d → ⊥
    ed p = d≢e (sym p)
    αe : α e ≡ d
    αe = trans (cong α (sym αd)) (α-inv d)
    ρd : ρ d ≡ σ e
    ρd = cong σ (tr-i d e d refl)
    ρe : ρ e ≡ σ d
    ρe = cong σ (tr-j d e e ed refl)
    ρo : ∀ a → (a ≡ d → ⊥) → (a ≡ e → ⊥) → ρ a ≡ σ a
    ρo a nd ne = cong σ (tr-o d e a nd ne)
    α'o : ∀ a → (a ≡ d → ⊥) → (a ≡ e → ⊥) → α' a ≡ α a
    α'o a nd ne = tr-o d e (α a) (λ p → ne (trans (sym (α-inv a)) (trans (cong α p) αd)))
                    (λ p → nd (trans (sym (α-inv a)) (trans (cong α p) αe)))
    a'd : α' d ≡ d
    a'd = trans (cong (tr d e) αd) (tr-j d e e ed refl)
    a'e : α' e ≡ e
    a'e = trans (cong (tr d e) αe) (tr-i d e d refl)

    both : σ e ≡ e → σ d ≡ d → ⊥
    both se sd = c2 (trans (sc-hit ρ d e ed (trans ρe sd)) (trans ρd se))

    -- The images of d and e.
    chd : Dec (σ e ≡ e) → Fin n
    chd (yes _) = σ d
    chd (no _) = σ e
    che : Dec (σ d ≡ d) → Fin n
    che (yes _) = σ e
    che (no _) = σ d
    πd0 πe0 : Fin n
    πd0 = chd (σ e FP.≟ e)
    πe0 = che (σ d FP.≟ d)
    π : Fin n → Fin n
    π = pick d e πd0 πe0

    πd0-yes : σ e ≡ e → πd0 ≡ σ d
    πd0-yes q with σ e FP.≟ e
    ... | yes _ = refl
    ... | no h = ⊥-elim (h q)
    πd0-no : (σ e ≡ e → ⊥) → πd0 ≡ σ e
    πd0-no q with σ e FP.≟ e
    ... | yes h = ⊥-elim (q h)
    ... | no _ = refl
    πe0-yes : σ d ≡ d → πe0 ≡ σ e
    πe0-yes q with σ d FP.≟ d
    ... | yes _ = refl
    ... | no h = ⊥-elim (h q)
    πe0-no : (σ d ≡ d → ⊥) → πe0 ≡ σ d
    πe0-no q with σ d FP.≟ d
    ... | yes h = ⊥-elim (q h)
    ... | no _ = refl

    πd-eq : π d ≡ π (σ e)
    πd-eq = go (σ e FP.≟ e)
      where
       go : Dec (σ e ≡ e) → π d ≡ π (σ e)
       go (yes q) = trans (pick-d d e πd0 πe0) (trans (πd0-yes q)
                   (sym (trans (cong π q) (trans (pick-e d e πd0 πe0 ed) (πe0-no (λ h → both q h))))))
       go (no q) = trans (pick-d d e πd0 πe0) (trans (πd0-no q) (sym (pick-o d e πd0 πe0 (σ e) c1 q)))

    πe-eq : π e ≡ π (σ d)
    πe-eq = go (σ d FP.≟ d)
      where
       go : Dec (σ d ≡ d) → π e ≡ π (σ d)
       go (yes q) = trans (pick-e d e πd0 πe0 ed) (trans (πe0-yes q)
                   (sym (trans (cong π q) (trans (pick-d d e πd0 πe0) (πd0-no (λ h → both h q))))))
       go (no q) = trans (pick-e d e πd0 πe0 ed) (trans (πe0-no q) (sym (pick-o d e πd0 πe0 (σ d) q c3)))

    stepσo : ∀ a → (a ≡ d → ⊥) → (a ≡ e → ⊥) → Star (Adj σ' α') (π a) (π (σ a))
    stepσo a nd ne = go (CCm.skip σ σ-inj d e d≢e c2 a (nd , ne))
      where
        pa : π a ≡ a
        pa = pick-o d e πd0 πe0 a nd ne
        ra : ρ a ≡ σ a
        ra = ρo a nd ne
        fin : π (σ a) ≡ σ' a → Star (Adj σ' α') (π a) (π (σ a))
        fin β = rew pa β (one (inj₁ refl))
        sd : ρ a ≡ d → σ a ≡ d
        sd p = trans (sym ra) p
        se : ρ a ≡ e → σ a ≡ e
        se p = trans (sym ra) p
        go : CCm.Skip σ σ-inj d e d≢e c2 a → Star (Adj σ' α') (π a) (π (σ a))
        go (CCm.sk1 (gd , ge) eq) =
          fin (trans (pick-o d e πd0 πe0 (σ a) (λ p → gd (trans ra p)) (λ p → ge (trans ra p))) (sym (trans eq ra)))
        go (CCm.sk2 (inj₁ pd) (gd , ge) eq) =
          fin (trans (cong π (sd pd)) (trans (pick-d d e πd0 πe0) (trans (πd0-no q) (sym r))))
          where r : σ' a ≡ σ e
                r = trans eq (trans (cong ρ pd) ρd)
                q : σ e ≡ e → ⊥
                q h = ge (trans r h)
        go (CCm.sk2 (inj₂ pe) (gd , ge) eq) =
          fin (trans (cong π (se pe)) (trans (pick-e d e πd0 πe0 ed) (trans (πe0-no q) (sym r))))
          where r : σ' a ≡ σ d
                r = trans eq (trans (cong ρ pe) ρe)
                q : σ d ≡ d → ⊥
                q h = gd (trans r h)
        go (CCm.sk3 (inj₁ pd) (inj₁ ph) _ eq) = ⊥-elim (c1 (trans (sym ρd) (trans (sym (cong ρ pd)) ph)))
        go (CCm.sk3 (inj₁ pd) (inj₂ ph) _ eq) =
          fin (trans (cong π (sd pd)) (trans (pick-d d e πd0 πe0) (trans (πd0-yes q) (sym r))))
          where q : σ e ≡ e
                q = trans (sym ρd) (trans (sym (cong ρ pd)) ph)
                r : σ' a ≡ σ d
                r = trans eq (trans (cong ρ ph) ρe)
        go (CCm.sk3 (inj₂ pe) (inj₁ ph) _ eq) =
          fin (trans (cong π (se pe)) (trans (pick-e d e πd0 πe0 ed) (trans (πe0-yes q) (sym r))))
          where q : σ d ≡ d
                q = trans (sym ρe) (trans (sym (cong ρ pe)) ph)
                r : σ' a ≡ σ e
                r = trans eq (trans (cong ρ ph) ρd)
        go (CCm.sk3 (inj₂ pe) (inj₂ ph) _ eq) = ⊥-elim (c3 (trans (sym ρe) (trans (sym (cong ρ pe)) ph)))

    stepαo : ∀ a → (a ≡ d → ⊥) → (a ≡ e → ⊥) → Star (Adj σ' α') (π a) (π (α a))
    stepαo a nd ne = rew (pick-o d e πd0 πe0 a nd ne)
                       (pick-o d e πd0 πe0 (α a) (λ p → ne (trans (sym (α-inv a)) (trans (cong α p) αd)))
                                                 (λ p → nd (trans (sym (α-inv a)) (trans (cong α p) αe))))
                       (one (inj₂ (sym (α'o a nd ne))))

    -- Walks along the σ-cycle of e (resp. d) towards e (resp. d).
    Qe : ∀ k y → iter k σ y ≡ e → Star (Adj σ' α') (π y) (π e)
    Qe k y h with y FP.≟ e
    ... | yes p = eqS (cong π p)
    ... | no ne with y FP.≟ d
    ... | yes p = ⊥-elim (nr (k , trans (cong (iter k σ) (sym p)) h))
    ... | no nd = go k h
      where
        go : ∀ k → iter k σ y ≡ e → Star (Adj σ' α') (π y) (π e)
        go zero h0 = ⊥-elim (ne h0)
        go (suc k') h0 = stepσo y nd ne ◅◅ Qe k' (σ y) (trans (sym (iter-front σ k' y)) h0)

    Qd : ∀ k y → iter k σ y ≡ d → Star (Adj σ' α') (π y) (π d)
    Qd k y h with y FP.≟ d
    ... | yes p = eqS (cong π p)
    ... | no nd with y FP.≟ e
    ... | yes p = ⊥-elim (nr (reach-sym σ-inj (k , trans (cong (iter k σ) (sym p)) h)))
    ... | no ne = go k h
      where
        go : ∀ k → iter k σ y ≡ d → Star (Adj σ' α') (π y) (π d)
        go zero h0 = ⊥-elim (nd h0)
        go (suc k') h0 = stepσo y nd ne ◅◅ Qd k' (σ y) (trans (sym (iter-front σ k' y)) h0)

    QE : Star (Adj σ' α') (π (σ e)) (π e)
    QE with reach-sym σ-inj {e} {σ e} (1 , refl)
    ... | k , h = Qe k (σ e) h
    QD : Star (Adj σ' α') (π (σ d)) (π d)
    QD with reach-sym σ-inj {d} {σ d} (1 , refl)
    ... | k , h = Qd k (σ d) h

    stepσ : ∀ a → Star (Adj σ' α') (π a) (π (σ a))
    stepσ a with a FP.≟ d
    ... | yes px = subst (λ t → Star (Adj σ' α') (π t) (π (σ t))) (sym px) (rew πd-eq (sym πe-eq) QE)
    ... | no nd with a FP.≟ e
    ... | yes px = subst (λ t → Star (Adj σ' α') (π t) (π (σ t))) (sym px) (rew πe-eq (sym πd-eq) QD)
    ... | no ne = stepσo a nd ne

    stepα : ∀ a → Star (Adj σ' α') (π a) (π (α a))
    stepα a with a FP.≟ d
    ... | yes px = subst (λ t → Star (Adj σ' α') (π t) (π (α t))) (sym px) (rew πd-eq (cong π αd) QE)
    ... | no nd with a FP.≟ e
    ... | yes px = subst (λ t → Star (Adj σ' α') (π t) (π (α t))) (sym px) (rew πe-eq (cong π αe) QD)
    ... | no ne = stepαo a nd ne

    real : ∀ x → (α' x ≡ x → ⊥) → (π x ≡ x) × (α x ≡ x → ⊥)
    real x r = pick-o d e πd0 πe0 x nd ne , λ q → r (trans (α'o x nd ne) q)
      where
        nd : x ≡ d → ⊥
        nd p = r (trans (cong α' p) (trans a'd (sym p)))
        ne : x ≡ e → ⊥
        ne p = r (trans (cong α' p) (trans a'e (sym p)))

  contract-conn : Conn σ α → Conn σ' α'
  contract-conn = lift-conn σ α σ' α' π stepσ stepα real

  contract-conn-state : Conn σ α → Conn (StateC.σ (contract-stateC S d e C)) (StateC.α (contract-stateC S d e C))
  contract-conn-state = contract-conn
