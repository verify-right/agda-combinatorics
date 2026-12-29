{-# OPTIONS --safe --without-K #-}
-- Cutting a letter out of a word cuts it out of the successor permutation.
--
-- For a word of distinct letters P ++ a ∷ Q over Fin N, short-cutting a in the cyclic successor map `nxt`
-- (`Combinatorics.Shortcut.sc`) gives the successor map of P ++ Q (`nxt-cut`).  Both fix a, and every
-- other letter keeps its successor unless a was the successor, in which case it takes the successor of a.
open import Data.Nat.Base using (ℕ)
module Combinatorics.WordCut {N : ℕ} where

open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Fin.Properties using (_≟_)
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.List.Properties using (++-assoc; ++-identityʳ)
open import Data.List.Membership.Propositional using (_∈_; _∉_)
open import Data.List.Membership.Propositional.Properties using (∈-∃++; ∈-++⁺ˡ; ∈-++⁺ʳ; ∈-++⁻)
open import Data.List.Membership.DecPropositional (_≟_ {N}) using (_∈?_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.List.Relation.Unary.Unique.Propositional using (Unique)
open import Data.List.Relation.Unary.AllPairs using (_∷_; [])
import Data.List.Relation.Unary.All as All
open import Data.Product.Base using (_,_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Nullary using (Dec; yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; subst)
open import Combinatorics.Shortcut using (sc; sc-self; sc-hit; sc-miss)
open import Combinatorics.WordRotation {Fin N} _≟_

private
  variable
    a y : Fin N

miss′ : (π : Fin N → Fin N) (x y v : Fin N) → y ≢ x → π y ≡ v → v ≢ x → sc π x y ≡ v
miss′ π x y v ne e nv = trans (sc-miss π x y ne (λ h → nv (trans (sym e) h))) e

a∉++ : ∀ P a Q → Unique (P ++ a ∷ Q) → a ∉ (P ++ Q)
a∉++ P a Q u h with ∈-++⁻ P h
... | inj₁ hp = uniq-∉pre P a Q u hp
... | inj₂ hq = uniq-∉suf a Q (uniq-sfx P u) hq

∉-ins : ∀ P a Q → y ≢ a → y ∉ (P ++ Q) → y ∉ (P ++ a ∷ Q)
∉-ins {y = y} P a Q ne ny h with ∈-++⁻ P h
... | inj₁ hp = ny (∈-++⁺ˡ hp)
... | inj₂ (here e) = ne e
... | inj₂ (there hq) = ny (∈-++⁺ʳ P hq)

hit′ : (π : Fin N → Fin N) (x y : Fin N) → y ≢ x → π y ≡ x → sc π x y ≡ π x
hit′ = sc-hit

private
  asc : ∀ (P1 : List (Fin N)) y P2 R → (P1 ++ y ∷ P2) ++ R ≡ P1 ++ y ∷ (P2 ++ R)
  asc P1 y P2 R = ++-assoc P1 (y ∷ P2) R

  nxt-in : ∀ (P1 : List (Fin N)) y P2 R → y ∉ P1 → nxt ((P1 ++ y ∷ P2) ++ R) y ≡ hd y ((P2 ++ R) ++ P1)
  nxt-in P1 y P2 R n = trans (cong (λ z → nxt z y) (asc P1 y P2 R)) (nxt-split P1 y (P2 ++ R) n)

  -- y lies in P
  CaseP : ∀ (P1 : List (Fin N)) y P2 a Q → Unique ((P1 ++ y ∷ P2) ++ a ∷ Q) → y ≢ a →
    sc (nxt ((P1 ++ y ∷ P2) ++ a ∷ Q)) a y ≡ nxt ((P1 ++ y ∷ P2) ++ Q) y
  CaseP P1 y P2 a Q u ne = go P2 (nxt-in P1 y P2 (a ∷ Q) yP1) (nxt-in P1 y P2 Q yP1) u aP
    where
      aP : a ∉ (P1 ++ y ∷ P2)
      aP = uniq-∉pre (P1 ++ y ∷ P2) a Q u
      yP1 : y ∉ P1
      yP1 = uniq-∉pre P1 y (P2 ++ a ∷ Q) (subst Unique (asc P1 y P2 (a ∷ Q)) u)
      go : ∀ P2′ → nxt ((P1 ++ y ∷ P2′) ++ a ∷ Q) y ≡ hd y ((P2′ ++ a ∷ Q) ++ P1) →
                   nxt ((P1 ++ y ∷ P2′) ++ Q) y ≡ hd y ((P2′ ++ Q) ++ P1) →
                   Unique ((P1 ++ y ∷ P2′) ++ a ∷ Q) → a ∉ (P1 ++ y ∷ P2′) →
                   sc (nxt ((P1 ++ y ∷ P2′) ++ a ∷ Q)) a y ≡ nxt ((P1 ++ y ∷ P2′) ++ Q) y
      go [] L R u′ aP′ = trans (hit′ _ a y ne L)
        (trans (nxt-split (P1 ++ y ∷ []) a Q aP′)
          (trans (trans (hd-++ a Q (P1 ++ y ∷ [])) (trans (cong (λ z → hd z Q) (hd-++ a P1 (y ∷ []))) (sym (hd-++ y Q P1))))
                 (sym R)))
      go (p ∷ P2′) L R u′ aP′ = trans (miss′ _ a y p ne L pa) (sym R)
        where pa : p ≢ a
              pa e = aP′ (subst (_∈ (P1 ++ y ∷ p ∷ P2′)) e (∈-++⁺ʳ P1 (there (here refl))))
      -- the helper takes the hypotheses at P2, not a fresh P2′; instantiate

  -- y lies in Q
  wq : ∀ (P : List (Fin N)) a Q1 R → P ++ a ∷ Q1 ++ R ≡ (P ++ a ∷ Q1) ++ R
  wq P a Q1 R = sym (++-assoc P (a ∷ Q1) R)
  wq′ : ∀ (P : List (Fin N)) Q1 R → P ++ Q1 ++ R ≡ (P ++ Q1) ++ R
  wq′ P Q1 R = sym (++-assoc P Q1 R)

  yP : ∀ (P : List (Fin N)) a Q1 y Q2 → Unique (P ++ a ∷ Q1 ++ y ∷ Q2) → y ∉ (P ++ a ∷ Q1)
  yP P a Q1 y Q2 u = uniq-∉pre (P ++ a ∷ Q1) y Q2 (subst Unique (wq P a Q1 (y ∷ Q2)) u)

  yP′ : ∀ (P : List (Fin N)) a Q1 y Q2 → Unique (P ++ a ∷ Q1 ++ y ∷ Q2) → y ∉ (P ++ Q1)
  yP′ P a Q1 y Q2 u h with ∈-++⁻ P h
  ... | inj₁ hp = yP P a Q1 y Q2 u (∈-++⁺ˡ hp)
  ... | inj₂ hq = yP P a Q1 y Q2 u (∈-++⁺ʳ P (there hq))

  Lq : ∀ (P : List (Fin N)) a Q1 y Q2 → Unique (P ++ a ∷ Q1 ++ y ∷ Q2) →
       nxt (P ++ a ∷ Q1 ++ y ∷ Q2) y ≡ hd y (Q2 ++ (P ++ a ∷ Q1))
  Lq P a Q1 y Q2 u = trans (cong (λ z → nxt z y) (wq P a Q1 (y ∷ Q2))) (nxt-split (P ++ a ∷ Q1) y Q2 (yP P a Q1 y Q2 u))

  Rq : ∀ (P : List (Fin N)) a Q1 y Q2 → Unique (P ++ a ∷ Q1 ++ y ∷ Q2) →
       nxt (P ++ Q1 ++ y ∷ Q2) y ≡ hd y (Q2 ++ (P ++ Q1))
  Rq P a Q1 y Q2 u = trans (cong (λ z → nxt z y) (wq′ P Q1 (y ∷ Q2))) (nxt-split (P ++ Q1) y Q2 (yP′ P a Q1 y Q2 u))

  CaseQ : ∀ (P : List (Fin N)) a Q1 y Q2 → Unique (P ++ a ∷ Q1 ++ y ∷ Q2) → y ≢ a →
    sc (nxt (P ++ a ∷ Q1 ++ y ∷ Q2)) a y ≡ nxt (P ++ Q1 ++ y ∷ Q2) y
  CaseQ P a Q1 y (q ∷ Q2) u ne = trans (miss′ _ a y q ne (Lq P a Q1 y (q ∷ Q2) u) qa) (sym (Rq P a Q1 y (q ∷ Q2) u))
    where
      qa : q ≢ a
      qa e = uniq-∉suf a (Q1 ++ y ∷ q ∷ Q2) (uniq-sfx P u) (subst (_∈ (Q1 ++ y ∷ q ∷ Q2)) e (∈-++⁺ʳ Q1 (there (here refl))))
  CaseQ (p ∷ P) a Q1 y [] u ne = trans (miss′ _ a y p ne (Lq (p ∷ P) a Q1 y [] u) pa) (sym (Rq (p ∷ P) a Q1 y [] u))
    where
      pa : p ≢ a
      pa e = uniq-∉pre (p ∷ P) a (Q1 ++ y ∷ []) u (here (sym e))
  CaseQ [] a Q1 y [] u ne = trans (hit′ _ a y ne (Lq [] a Q1 y [] u))
    (trans (nxt-split [] a (Q1 ++ y ∷ []) (λ ()))
      (trans (cong (hd a) (++-identityʳ (Q1 ++ y ∷ [])))
        (trans (hd-++ a Q1 (y ∷ []))
          (sym (Rq [] a Q1 y [] u)))))

nxt-cut : ∀ P a Q → Unique (P ++ a ∷ Q) → ∀ y → sc (nxt (P ++ a ∷ Q)) a y ≡ nxt (P ++ Q) y
nxt-cut P a Q u y = go (y ≟ a)
  where
    go : Dec (y ≡ a) → sc (nxt (P ++ a ∷ Q)) a y ≡ nxt (P ++ Q) y
    go (yes e) = trans (sc-self (nxt (P ++ a ∷ Q)) a y e)
                   (sym (trans (cong (nxt (P ++ Q)) e) (nxt-miss (P ++ Q) a (a∉++ P a Q u))))
    go (no ne) = go2 (y ∈? (P ++ Q))
      where
        go2 : Dec (y ∈ (P ++ Q)) → sc (nxt (P ++ a ∷ Q)) a y ≡ nxt (P ++ Q) y
        go2 (no ny) = trans (miss′ (nxt (P ++ a ∷ Q)) a y y ne (nxt-miss (P ++ a ∷ Q) y (∉-ins P a Q ne ny)) ne)
                        (sym (nxt-miss (P ++ Q) y ny))
        go2 (yes h) = go3 (∈-++⁻ P h)
          where
            go3 : y ∈ P ⊎ y ∈ Q → sc (nxt (P ++ a ∷ Q)) a y ≡ nxt (P ++ Q) y
            go3 (inj₁ hp) with ∈-∃++ hp
            ... | P1 , P2 , refl = CaseP P1 y P2 a Q u ne
            go3 (inj₂ hq) with ∈-∃++ hq
            ... | Q1 , Q2 , refl = CaseQ P a Q1 y Q2 u ne
