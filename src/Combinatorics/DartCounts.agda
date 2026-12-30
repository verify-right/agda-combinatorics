{-# OPTIONS --safe --without-K #-}

-- Count darts by their actual partners. An unpaired dart is exposed
-- for every partition. A paired dart is exposed precisely when the
-- two incident rows have different names.
-- See PlaneNet.dartCount_le and the port estimate mul_countP_leavesPatch_le.
-- https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/AbcAndZeta/NonTreeFunctional/VertexReduction/Patches.lean

open import Data.Nat.Base using (ℕ)
open import Relation.Binary using (DecidableEquality)
module Combinatorics.DartCounts (nN : ℕ) {E : Set} (_≟E_ : DecidableEquality E) where

open import Data.Nat.Base using (_+_; _*_; _≤_; suc; z≤n; s≤s)
open import Data.Nat.Properties using (+-identityʳ; *-identityʳ; *-zeroʳ; *-distribˡ-+; ≤-reflexive; ≤-trans; n≤1+n)
open import Data.Bool.Base using (Bool; true; false)
open import Data.List.Base using (List; []; _∷_; length)
open import Data.Maybe.Base using (Maybe; nothing; just)
open import Data.Empty using (⊥-elim)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; sym; trans)
open import Relation.Nullary using (yes; no; does)
open import Combinatorics.ClusterMerge using (module Stage)
open Stage nN using (N; Rel; neb; b2n; cnt; ΣN; out)
open import Combinatorics.FinSum using (Σ-cong; Σ-+; Σ-0; Σ-δ; δ; δ-≡; δ-≢)
open import Combinatorics.CardLe nN _≟E_ using (Dart; Genus; ecount; module Bound; fl; filt; _≟D_)
open import Data.List.Membership.DecPropositional _≟D_ using (_∈?_)

private
  cons : ∀ p d l → length (filt p (d ∷ l)) ≡ b2n (p d) + length (filt p l)
  cons p d l with p d
  ... | true = refl
  ... | false = refl

  short : ∀ p l → length (filt p l) ≤ length l
  short p [] = z≤n
  short p (d ∷ l) with p d
  ... | true = s≤s (short p l)
  ... | false = ≤-trans (short p l) (n≤1+n _)

module Count {M : N → List Dart} {boundary γ} (g : Genus M boundary γ) where
  open Bound g (λ _ → true) using (colour; colour-in; colour-out)

  private
    hit : Dart → N → Bool
    hit d n = does (fl d ∈? M n)

    test : Bool → (N → Bool) → Maybe N → Bool
    test b p nothing = b
    test b p (just k) = p k

    bit : ∀ d p → ΣN (λ n → b2n (p n) * b2n (hit d n)) ≡ b2n (test false p (colour (fl d)))
    bit d p with colour (fl d) in eq
    ... | nothing = trans (Σ-cong vanish) (Σ-0 {nN})
      where
      vanish : ∀ n → b2n (p n) * b2n (hit d n) ≡ 0
      vanish n with fl d ∈? M n
      ... | no _ = *-zeroʳ (b2n (p n))
      ... | yes mem with trans (sym eq) (colour-in mem)
      ... | ()
    ... | just k = trans (Σ-cong single) (Σ-δ (λ n → b2n (p n)) k)
      where
      inj : ∀ {i j : N} → just i ≡ just j → i ≡ j
      inj refl = refl

      single : ∀ n → b2n (p n) * b2n (hit d n) ≡ δ n k * b2n (p n)
      single n with fl d ∈? M n
      ... | yes mem rewrite δ-≡ (inj (trans (sym (colour-in mem)) eq)) =
        trans (*-identityʳ (b2n (p n))) (sym (+-identityʳ (b2n (p n))))
      ... | no ne rewrite δ-≢ {x = n} {y = k} (λ e → ne (colour-out (trans eq (cong just (sym e))))) =
        *-zeroʳ (b2n (p n))

    inner : (N → Bool) → Dart → Bool
    inner p d = test false p (colour (fl d))

    row : ∀ p l → ΣN (λ n → b2n (p n) * length (filt (λ d → hit d n) l)) ≡ length (filt (inner p) l)
    row p [] = trans (Σ-cong λ n → *-zeroʳ (b2n (p n))) (Σ-0 {nN})
    row p (d ∷ l) = trans (Σ-cong λ n → trans
      (cong (b2n (p n) *_) (cons (λ x → hit x n) d l))
      (*-distribˡ-+ (b2n (p n)) (b2n (hit d n)) (length (filt (λ x → hit x n) l))))
      (trans (Σ-+ (λ n → b2n (p n) * b2n (hit d n))
        (λ n → b2n (p n) * length (filt (λ x → hit x n) l)))
        (trans (cong₂ _+_ (bit d p) (row p l)) (sym (cons (inner p) d l))))
      where open import Relation.Binary.PropositionalEquality using (cong₂)

  out-le : ∀ m → out (ecount M) m ≤ length (M m)
  out-le m = ≤-trans (≤-reflexive (row (neb m) (M m))) (short (inner (neb m)) (M m))

  unpaired : Dart → Bool
  unpaired d = test true (λ _ → false) (colour (fl d))

  exposed : (N → N) → N → Dart → Bool
  exposed c m d = test true (λ n → neb (c m) (c n)) (colour (fl d))

  legs : ℕ
  legs = ΣN λ m → length (filt unpaired (M m))

  ports : (N → N) → ℕ
  ports c = ΣN λ m → length (filt (exposed c m) (M m))

  ports-count : ∀ c → ports c ≡ legs + cnt (ecount M) (λ i j → neb (c i) (c j))
  ports-count c = trans (Σ-cong λ m → trans (split (R m) (M m))
    (cong (length (filt unpaired (M m)) +_) (sym (row (R m) (M m)))))
    (Σ-+ (λ m → length (filt unpaired (M m))) (λ m → ΣN λ n → b2n (R m n) * ecount M m n))
    where
    R : Rel
    R i j = neb (c i) (c j)

    split : ∀ p l → length (filt (λ d → test true p (colour (fl d))) l) ≡
                     length (filt unpaired l) + length (filt (inner p) l)
    split p [] = refl
    split p (d ∷ l) with colour (fl d)
    ... | nothing = cong suc (split p l)
    ... | just k with p k
    ...   | false = split p l
    ...   | true = trans (cong suc (split p l)) (sym (+-suc _ _))
      where open import Data.Nat.Properties using (+-suc)
