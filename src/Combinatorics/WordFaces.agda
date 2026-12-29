{-# OPTIONS --safe --without-K #-}
-- Padded partner map and face map of a word.
--
-- Let fl be a fixed-point-free involution on the darts `Fin N`.  For a word w of distinct darts closed under fl,
-- the padded partner `alp w` sends a letter of w to its partner and fixes every other dart.
-- The face map of w is φ_w = alp w ∘ nxt w.  Letters outside w are fixed points of both, so the cycle counts
-- of σ_w = nxt w and φ_w count the vertices and faces of the one-vertex rotation system w, plus N − length w
-- padding fixed points (`Combinatorics.DartDeletion` uses the same convention).
-- `alp-del`: deleting a pair {x, fl x} from w is the same as composing alp w with the transposition of x and fl x.
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)

module Combinatorics.WordFaces {N : ℕ} (fl : Fin N → Fin N) (fl-inv : ∀ d → fl (fl d) ≡ d) (fl-free : ∀ d → fl d ≢ d) where

open import Data.Fin.Properties using (_≟_)
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.List.Membership.Propositional using (_∈_; _∉_)
open import Data.List.Membership.DecPropositional (_≟_ {N}) using (_∈?_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.List.Relation.Binary.Permutation.Propositional using (_↭_; ↭-sym)
open import Data.List.Relation.Binary.Permutation.Propositional.Properties using (∈-resp-↭)
open import Data.List.Relation.Unary.Unique.Propositional using (Unique)
open import Data.List.Relation.Unary.AllPairs using (_∷_)
import Data.List.Relation.Unary.All as All
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Nullary using (Dec; yes; no)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong)
open import Combinatorics.TranspositionCycles using (tr; tr-i; tr-j; tr-o; tc; at-i; at-j; other)
open import Combinatorics.WordRotation {Fin N} _≟_
open import Combinatorics.MatchedReduction {Fin N} _≟_ fl fl-inv fl-free using (Closed; module Closed)

private
  alpF : (w : List (Fin N)) (d : Fin N) → Dec (d ∈ w) → Fin N
  alpF w d (yes _) = fl d
  alpF w d (no _)  = d

-- Partner of a letter of w, identity elsewhere.
alp : List (Fin N) → Fin N → Fin N
alp w d = alpF w d (d ∈? w)

private
  alpF-in : ∀ w d (q : Dec (d ∈ w)) → d ∈ w → alpF w d q ≡ fl d
  alpF-in w d (yes _) _ = refl
  alpF-in w d (no n)  h = ⊥-elim (n h)

  alpF-out : ∀ w d (q : Dec (d ∈ w)) → d ∉ w → alpF w d q ≡ d
  alpF-out w d (yes h) n = ⊥-elim (n h)
  alpF-out w d (no _)  n = refl

alp-in : ∀ {w d} → d ∈ w → alp w d ≡ fl d
alp-in {w} {d} h = alpF-in w d (d ∈? w) h

alp-out : ∀ {w d} → d ∉ w → alp w d ≡ d
alp-out {w} {d} n = alpF-out w d (d ∈? w) n

alp-inv : ∀ {w} → Closed w → ∀ d → alp w (alp w d) ≡ d
alp-inv {w} cw d = go (d ∈? w)
  where
    go : Dec (d ∈ w) → alp w (alp w d) ≡ d
    go (yes h) = trans (cong (alp w) (alp-in h)) (trans (alp-in (Closed.clos cw h)) (fl-inv d))
    go (no n)  = trans (cong (alp w) (alp-out n)) (alp-out n)

-- fl is injective.
fl-inj : ∀ {a b} → fl a ≡ fl b → a ≡ b
fl-inj {a} {b} e = trans (sym (fl-inv a)) (trans (cong fl e) (fl-inv b))

-- Deleting the pair {x, fl x}.
alp-del : ∀ (w w₁ : List (Fin N)) x → w ↭ x ∷ fl x ∷ w₁ → Unique (x ∷ fl x ∷ w₁) → ∀ z →
  tr x (fl x) (alp w z) ≡ alp w₁ z
alp-del w w₁ x p (px ∷ (pf ∷ _)) z with tc x (fl x) z
... | at-i e = trans (cong (tr x (fl x)) (trans (cong (alp w) e) (alp-in (∈-resp-↭ (↭-sym p) (here refl)))))
                 (trans (tr-j x (fl x) (fl x) (fl-free x) refl)
                   (sym (trans (cong (alp w₁) e) (alp-out (λ h → All.lookup px (there h) refl)))))
... | at-j ne e = trans (cong (tr x (fl x)) (trans (cong (alp w) e) (alp-in (∈-resp-↭ (↭-sym p) (there (here refl))))))
                 (trans (cong (tr x (fl x)) (fl-inv x)) (trans (tr-i x (fl x) x refl)
                   (sym (trans (cong (alp w₁) e) (alp-out (λ h → All.lookup pf h refl))))))
... | other n1 n2 = go (z ∈? w₁)
  where
    go : Dec (z ∈ w₁) → tr x (fl x) (alp w z) ≡ alp w₁ z
    go (yes h) = trans (cong (tr x (fl x)) (alp-in (∈-resp-↭ (↭-sym p) (there (there h)))))
                   (trans (tr-o x (fl x) (fl z) (λ q → n2 (fl-inj (trans q (sym (fl-inv x))))) (λ q → n1 (fl-inj q)))
                     (sym (alp-in h)))
    go (no n) = trans (cong (tr x (fl x)) (alp-out nw))
                  (trans (tr-o x (fl x) z n1 n2) (sym (alp-out n)))
      where
        nw : z ∉ w
        nw h with ∈-resp-↭ p h
        ... | here e = n1 e
        ... | there (here e) = n2 e
        ... | there (there h′) = n h′
