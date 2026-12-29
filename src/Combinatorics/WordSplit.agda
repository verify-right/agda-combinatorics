{-# OPTIONS --safe --without-K #-}
-- Composing the successor map of a cyclic word with a transposition splits the cycle.
--
-- For distinct letters, the word a ∷ Q ++ b ∷ R is the cycle (a Q b R).  Composing its successor map `nxt` with
-- the transposition of a and b gives the product of the disjoint cycles (a R) and (b Q) (`nxt-split2`).
-- This is the vertex step of an edge contraction in a one-vertex rotation system (`Combinatorics.DartContraction`).
open import Data.Nat.Base using (ℕ)
module Combinatorics.WordSplit {N : ℕ} where

open import Data.Fin.Base using (Fin)
open import Data.Fin.Properties using (_≟_)
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.List.Properties using (++-assoc; ++-identityʳ)
open import Data.List.Membership.Propositional using (_∈_; _∉_)
open import Data.List.Membership.Propositional.Properties using (∈-∃++; ∈-++⁺ˡ; ∈-++⁺ʳ; ∈-++⁻)
open import Data.List.Membership.DecPropositional (_≟_ {N}) using (_∈?_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.List.Relation.Unary.Unique.Propositional using (Unique)
open import Data.List.Relation.Unary.AllPairs using (_∷_)
import Data.List.Relation.Unary.All as All
import Data.List.Relation.Unary.All.Properties as AllP
open import Data.Product.Base using (_×_; _,_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Nullary using (Dec; yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; subst)
open import Combinatorics.TranspositionCycles using (tr; tr-i; tr-j; tr-o; tc; at-i; at-j; other)
open import Combinatorics.WordRotation {Fin N} _≟_
open import Combinatorics.WordKit {N}

-- What distinctness of the letters of a ∷ Q ++ b ∷ R gives.
record Sep (a b : Fin N) (Q R : List (Fin N)) : Set where
  field
    uQ  : Unique (b ∷ Q)
    uR  : Unique (a ∷ R)
    a≢b : a ≢ b
    aQ  : a ∉ Q
    bQ  : b ∉ Q
    bR  : b ∉ R
    QR  : Disj Q R

sep : ∀ a b Q R → Unique (a ∷ Q ++ b ∷ R) → Sep a b Q R
sep a b Q R (p ∷ u) with uniq-++ Q (b ∷ R) u
... | uQ′ , (pb ∷ uR′) , dj = record
  { uQ  = All.tabulate (λ zQ bz → dj zQ (here (sym bz))) ∷ uQ′
  ; uR  = All.tail (AllP.++⁻ʳ Q p) ∷ uR′
  ; a≢b = All.head (AllP.++⁻ʳ Q p)
  ; aQ  = λ h → All.lookup (AllP.++⁻ˡ Q p) h refl
  ; bQ  = λ h → dj h (here refl)
  ; bR  = λ h → All.lookup pb h refl
  ; QR  = λ zQ zR → dj zQ (there zR)
  }

private
  out : ∀ {a b Q R t} → Sep a b Q R → t ≡ b ⊎ t ∈ Q → t ∉ (a ∷ R)
  out s (inj₁ refl) (here e)  = Sep.a≢b s (sym e)
  out s (inj₁ refl) (there h) = Sep.bR s h
  out s (inj₂ tQ)   (here e)  = Sep.aQ s (subst (_∈ _) e tQ)
  out s (inj₂ tQ)   (there h) = Sep.QR s tQ h

  case-a : ∀ a b Q R → Unique (a ∷ Q ++ b ∷ R) →
    nxt (a ∷ Q ++ b ∷ R) (tr a b a) ≡ nxt (a ∷ R) (nxt (b ∷ Q) a)
  case-a a b Q R u = trans (cong (nxt (a ∷ Q ++ b ∷ R)) (tr-i a b a refl))
    (trans (nxt-split (a ∷ Q) b R bn) (trans (hd-ins b a R Q)
      (sym (trans (cong (nxt (a ∷ R)) (nxt-miss (b ∷ Q) a na))
                  (trans (nxt-split [] a R (λ ())) (cong (hd a) (++-identityʳ R)))))))
    where
      s = sep a b Q R u
      bn : b ∉ (a ∷ Q)
      bn (here e)  = Sep.a≢b s (sym e)
      bn (there h) = Sep.bQ s h
      na : a ∉ (b ∷ Q)
      na (here e)  = Sep.a≢b s e
      na (there h) = Sep.aQ s h

  case-b : ∀ a b Q R → Unique (a ∷ Q ++ b ∷ R) →
    nxt (a ∷ Q ++ b ∷ R) (tr a b b) ≡ nxt (a ∷ R) (nxt (b ∷ Q) b)
  case-b a b Q R u = trans (cong (nxt (a ∷ Q ++ b ∷ R)) (tr-j a b b (λ e → Sep.a≢b s (sym e)) refl))
    (trans (nxt-split [] a (Q ++ b ∷ R) (λ ())) (trans (cong (hd a) (++-identityʳ (Q ++ b ∷ R))) (trans (hd-ins a b Q R)
      (sym (trans (cong (nxt (a ∷ R)) (trans (nxt-split [] b Q (λ ())) (cong (hd b) (++-identityʳ Q))))
                  (nxt-miss (a ∷ R) (hd b Q) (out s (hd-∈ b Q))))))))
    where s = sep a b Q R u

  case-Q : ∀ a b Q1 z Q2 R → Unique (a ∷ (Q1 ++ z ∷ Q2) ++ b ∷ R) →
    nxt (a ∷ (Q1 ++ z ∷ Q2) ++ b ∷ R) z ≡ nxt (a ∷ R) (nxt (b ∷ (Q1 ++ z ∷ Q2)) z)
  case-Q a b Q1 z Q2 R u =
    trans (nxt-uq _ (a ∷ Q1) (Q2 ++ b ∷ R) z (cong (a ∷_) (++-assoc Q1 (z ∷ Q2) (b ∷ R))) u)
      (trans (cong (hd z) (++-assoc Q2 (b ∷ R) (a ∷ Q1))) (trans (hd-ins z b Q2 (R ++ a ∷ Q1))
        (sym (trans (cong (nxt (a ∷ R)) (trans (nxt-uq _ (b ∷ Q1) Q2 z refl (Sep.uQ s)) (hd-ins z b Q2 Q1)))
                    (nxt-miss (a ∷ R) (hd b Q2) (out s (mem (hd-∈ b Q2))))))))
    where
      s = sep a b (Q1 ++ z ∷ Q2) R u
      mem : ∀ {t} → t ≡ b ⊎ t ∈ Q2 → t ≡ b ⊎ t ∈ (Q1 ++ z ∷ Q2)
      mem (inj₁ e) = inj₁ e
      mem (inj₂ h) = inj₂ (∈-++⁺ʳ Q1 (there h))

  case-R : ∀ a b Q R1 z R2 → Unique (a ∷ Q ++ b ∷ (R1 ++ z ∷ R2)) →
    nxt (a ∷ Q ++ b ∷ (R1 ++ z ∷ R2)) z ≡ nxt (a ∷ (R1 ++ z ∷ R2)) (nxt (b ∷ Q) z)
  case-R a b Q R1 z R2 u =
    trans (nxt-uq _ (a ∷ Q ++ b ∷ R1) R2 z (cong (a ∷_) (sym (++-assoc Q (b ∷ R1) (z ∷ R2)))) u)
      (trans (hd-ins z a R2 (Q ++ b ∷ R1))
        (sym (trans (cong (nxt (a ∷ (R1 ++ z ∷ R2))) (nxt-miss (b ∷ Q) z zn))
                    (trans (nxt-uq _ (a ∷ R1) R2 z refl (Sep.uR s)) (hd-ins z a R2 R1)))))
    where
      s = sep a b Q (R1 ++ z ∷ R2) u
      zR : z ∈ (R1 ++ z ∷ R2)
      zR = ∈-++⁺ʳ R1 (here refl)
      zn : z ∉ (b ∷ Q)
      zn (here e)  = Sep.bR s (subst (_∈ _) e zR)
      zn (there h) = Sep.QR s h zR

  case-out : ∀ a b Q R z → z ∉ (a ∷ Q ++ b ∷ R) →
    nxt (a ∷ Q ++ b ∷ R) z ≡ nxt (a ∷ R) (nxt (b ∷ Q) z)
  case-out a b Q R z n = trans (nxt-miss _ z n)
    (sym (trans (cong (nxt (a ∷ R)) (nxt-miss (b ∷ Q) z nQ)) (nxt-miss (a ∷ R) z nR)))
    where
      nQ : z ∉ (b ∷ Q)
      nQ (here e)  = n (there (∈-++⁺ʳ Q (here e)))
      nQ (there h) = n (there (∈-++⁺ˡ h))
      nR : z ∉ (a ∷ R)
      nR (here e)  = n (here e)
      nR (there h) = n (there (∈-++⁺ʳ Q (there h)))

private
  rest : ∀ a b Q R z → Unique (a ∷ Q ++ b ∷ R) → z ≢ a → z ≢ b → Dec (z ∈ Q) → Dec (z ∈ R) →
    nxt (a ∷ Q ++ b ∷ R) z ≡ nxt (a ∷ R) (nxt (b ∷ Q) z)
  rest a b Q R z u n1 n2 (yes zQ) _ with ∈-∃++ zQ
  ... | Q1 , Q2 , refl = case-Q a b Q1 z Q2 R u
  rest a b Q R z u n1 n2 (no nQ) (yes zR) with ∈-∃++ zR
  ... | R1 , R2 , refl = case-R a b Q R1 z R2 u
  rest a b Q R z u n1 n2 (no nQ) (no nR) = case-out a b Q R z n
    where
      n : z ∉ (a ∷ Q ++ b ∷ R)
      n (here e)  = n1 e
      n (there h) with ∈-++⁻ Q h
      ... | inj₁ hQ = nQ hQ
      ... | inj₂ (here e) = n2 e
      ... | inj₂ (there hR) = nR hR

nxt-split2 : ∀ a b Q R → Unique (a ∷ Q ++ b ∷ R) → ∀ z →
  nxt (a ∷ Q ++ b ∷ R) (tr a b z) ≡ nxt (a ∷ R) (nxt (b ∷ Q) z)
nxt-split2 a b Q R u z with tc a b z
... | at-i p = trans (cong (λ t → nxt (a ∷ Q ++ b ∷ R) (tr a b t)) p)
                 (trans (case-a a b Q R u) (cong (λ t → nxt (a ∷ R) (nxt (b ∷ Q) t)) (sym p)))
... | at-j np q = trans (cong (λ t → nxt (a ∷ Q ++ b ∷ R) (tr a b t)) q)
                 (trans (case-b a b Q R u) (cong (λ t → nxt (a ∷ R) (nxt (b ∷ Q) t)) (sym q)))
... | other n1 n2 = trans (cong (nxt (a ∷ Q ++ b ∷ R)) (tr-o a b z n1 n2)) (rest a b Q R z u n1 n2 (z ∈? Q) (z ∈? R))
