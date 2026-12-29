{-# OPTIONS --safe --without-K #-}
-- Faces of a planar step.
--
-- Deleting an adjacent pair d d⁻¹ from a matched word A d d⁻¹ C adds one face to the face permutation
-- φ_w = alp w ∘ nxt w: cycles φ_{AC} = cycles φ_{A d d⁻¹ C} + 1 when AC is nonempty (`faces-adjacent`).
-- The face {d} of length one is deleted (`Combinatorics.DeletionEuler.delete-planar`), and the vertex permutation
-- of AC is the successor map of AC (`Combinatorics.WordCut.nxt-cut`).  For the word d d⁻¹ alone both
-- face permutations are the identity (`faces-pair`).
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)

module Combinatorics.WordAdjacent {N : ℕ} (fl : Fin N → Fin N) (fl-inv : ∀ d → fl (fl d) ≡ d) (fl-free : ∀ d → fl d ≢ d) where

open import Data.Nat.Base using (ℕ; _+_)
open import Data.Nat.Tactic.RingSolver using (solve-∀)
import Data.Nat.Properties as ℕP
open import Data.Fin.Properties using (_≟_)
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.List.Properties using (++-assoc)
open import Data.List.Membership.Propositional using (_∈_; _∉_)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ˡ; ∈-++⁺ʳ)
open import Data.List.Membership.DecPropositional (_≟_ {N}) using (_∈?_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.List.Relation.Unary.Unique.Propositional using (Unique)
open import Data.List.Relation.Binary.Permutation.Propositional using (_↭_; prep; ↭-trans; ↭-sym)
open import Data.List.Relation.Binary.Permutation.Propositional.Properties using (shift; ∈-resp-↭)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Relation.Nullary using (Dec; yes; no)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong; subst)
open import Combinatorics.Shortcut using (sc; sc-hit; sc-miss)
open import Combinatorics.ShortcutCycles using (cycles-cong)
open import Combinatorics.OrbitCount using (module Count)
open Count using (cycles)
open import Combinatorics.TranspositionCycles using (tr; tr-i; tr-j)
open import Combinatorics.DartDeletion using (vertices-delete)
open import Combinatorics.DeletionEuler using (delete-planar)
open import Combinatorics.WordRotation {Fin N} _≟_
open import Combinatorics.WordKit {N} using (uniq-↭; nxt-uq)
open import Combinatorics.WordCut {N} using (nxt-cut)
open import Combinatorics.WordCycles {N} using (cycles-id)
open import Combinatorics.WordContract {N} using (uniq-del)
open import Combinatorics.MatchedReduction {Fin N} _≟_ fl fl-inv fl-free using (Closed; closed-rest; uniq-split; module Closed)
open import Combinatorics.WordFaces fl fl-inv fl-free
open import Combinatorics.WordCross fl fl-inv fl-free using (φ; pair-closed; uq-head; uq-tail)

nonempty : ∀ {A C : List (Fin N)} → (A ++ C ≡ [] → ⊥) → A ≡ [] → C ≡ [] → ⊥
nonempty ne refl refl = ne refl

-- The first letter of the cyclic word C A d is in A C when A C is nonempty.
hdCA : ∀ a (A C : List (Fin N)) d → (A ≡ [] → C ≡ [] → ⊥) → hd a (C ++ A ++ d ∷ []) ∈ A ++ C
hdCA a [] [] d ne = ⊥-elim (ne refl refl)
hdCA a (_ ∷ A) [] d ne = here refl
hdCA a A (_ ∷ C) d ne = ∈-++⁺ʳ A (here refl)

arith : ∀ v f f′ → (v + 2) + f′ + 1 ≡ v + f + 0 + 4 → f′ ≡ f + 1
arith v f f′ h = ℕP.+-cancelʳ-≡ 3 f′ (f + 1) (ℕP.+-cancelˡ-≡ v _ _ (trans (e1 v f′) (trans h (e2 v f))))
  where
    e1 : ∀ v f′ → v + (f′ + 3) ≡ (v + 2) + f′ + 1
    e1 = solve-∀
    e2 : ∀ v f → v + f + 0 + 4 ≡ v + ((f + 1) + 3)
    e2 = solve-∀

module Adj (A : List (Fin N)) (d : Fin N) (C : List (Fin N)) (cw : Closed (A ++ d ∷ fl d ∷ C)) where
  w w′ : List (Fin N)
  w = A ++ d ∷ fl d ∷ C
  w′ = A ++ C

  uw : Unique w
  uw = Closed.uniq cw

  p : w ↭ (d ∷ fl d ∷ []) ++ w′
  p = ↭-trans (shift d A (fl d ∷ C)) (prep d (shift (fl d) A C))

  u₁ : Unique (d ∷ fl d ∷ w′)
  u₁ = uniq-↭ p uw

  cw′ : Closed w′
  cw′ = closed-rest cw p (pair-closed d)

  dd : d ≡ fl d → ⊥
  dd e = fl-free d (sym e)

  inj : ∀ {a b} → nxt w a ≡ nxt w b → a ≡ b
  inj = nxt-inj w uw

  uw₁ : Unique (A ++ fl d ∷ C)
  uw₁ = uniq-del A d (fl d ∷ C) uw

  cut2 : ∀ z → sc (sc (nxt w) d) (fl d) z ≡ nxt w′ z
  cut2 z = trans (sc-cong′ (nxt-cut A d (fl d ∷ C) uw) z) (nxt-cut A (fl d) C uw₁ z)
    where
      open import Combinatorics.ShortcutCompose using (sc-cong)
      sc-cong′ : (∀ y → sc (nxt w) d y ≡ nxt (A ++ fl d ∷ C) y) → ∀ y → sc (sc (nxt w) d) (fl d) y ≡ sc (nxt (A ++ fl d ∷ C)) (fl d) y
      sc-cong′ h y = sc-cong h (fl d) y

  σd : nxt w d ≡ fl d
  σd = nxt-uq w A (fl d ∷ C) d refl uw

  d∈w : d ∈ w
  d∈w = ∈-++⁺ʳ A (here refl)
  fd∈w : fl d ∈ w
  fd∈w = ∈-++⁺ʳ A (there (here refl))

  φd : φ w d ≡ d
  φd = trans (cong (alp w) σd) (trans (alp-in fd∈w) (fl-inv d))

  -- Face permutation after deleting the pair.
  Fm : ∀ z → tr d (fl d) (alp w (sc (sc (nxt w) d) (fl d) z)) ≡ φ w′ z
  Fm z = trans (cong (λ t → tr d (fl d) (alp w t)) (cut2 z)) (alp-del w w′ d p u₁ (nxt w′ z))

  φ-in : ∀ {z} → z ∈ w′ → alp w z ≡ fl z
  φ-in h = alp-in (∈-resp-↭ (↭-sym p) (there (there h)))

  faces-adjacent : (A ++ C ≡ [] → ⊥) → cycles (φ w′) ≡ cycles (φ w) + 1
  faces-adjacent ne = trans (sym (cycles-cong Fm))
    (arith (cycles (nxt w)) (cycles (φ w)) F′ (subst (λ v → v + F′ + 1 ≡ cycles (nxt w) + cycles (φ w) + 0 + 4) V′ dp))
    where
      F′ : ℕ
      F′ = cycles (λ z → tr d (fl d) (alp w (sc (sc (nxt w) d) (fl d) z)))
      s : Fin N
      s = hd (fl d) (C ++ A ++ d ∷ [])
      σe : nxt w (fl d) ≡ s
      σe = nxt-uq w (A ++ d ∷ []) C (fl d) (sym (++-assoc A (d ∷ []) (fl d ∷ C))) uw
      sw′ : s ∈ w′
      sw′ = hdCA (fl d) A C d (nonempty ne)
      d∉w′ : d ∉ w′
      d∉w′ h = uq-head u₁ (there h)
      fd∉w′ : fl d ∉ w′
      fd∉w′ h = uq-head (uq-tail u₁) h
      n1 : nxt w d ≡ d → ⊥
      n1 e = dd (trans (sym e) σd)
      n2 : sc (nxt w) d (fl d) ≡ fl d → ⊥
      n2 e = go (nxt w (fl d) ≟ d)
        where
          go : Dec (nxt w (fl d) ≡ d) → ⊥
          go (yes h) = d∉w′ (subst (_∈ w′) (trans (sym σe) h) sw′)
          go (no h) = fd∉w′ (subst (_∈ w′) (trans (sym σe) (trans (sym (sc-miss (nxt w) d (fl d) (λ z → dd (sym z)) h)) e)) sw′)
      ρd : alp w (nxt w (tr d (fl d) d)) ≡ fl s
      ρd = trans (cong (λ t → alp w (nxt w t)) (tr-i d (fl d) d refl)) (trans (cong (alp w) σe) (φ-in sw′))
      n3 : sc (λ y → alp w (nxt w (tr d (fl d) y))) (fl d) d ≡ d → ⊥
      n3 e = go (alp w (nxt w (tr d (fl d) d)) ≟ fl d)
        where
          go : Dec (alp w (nxt w (tr d (fl d) d)) ≡ fl d) → ⊥
          go (yes h) = d∉w′ (subst (_∈ w′) (fl-inj (trans (sym ρd) h)) sw′)
          go (no h) = fd∉w′ (subst (_∈ w′) (trans (sym (fl-inv s)) (cong fl (trans (sym ρd) (trans (sym (sc-miss (λ y → alp w (nxt w (tr d (fl d) y))) (fl d) d dd h)) e)))) sw′)
      dp : cycles (sc (sc (nxt w) d) (fl d)) + cycles (λ z → tr d (fl d) (alp w (sc (sc (nxt w) d) (fl d) z))) + 1
           ≡ cycles (nxt w) + cycles (φ w) + 0 + 4
      dp = delete-planar (nxt w) (alp w) inj (alp-inv cw) d (fl d) dd (alp-in d∈w) n1 n2 n3 φd 0
      V′ : cycles (sc (sc (nxt w) d) (fl d)) ≡ cycles (nxt w) + 2
      V′ = vertices-delete (nxt w) inj d (fl d) n1 n2

-- The empty word has the identity as face permutation: N faces (padded).
faces-nil : cycles (φ []) ≡ N
faces-nil = trans (cycles-cong (λ z → trans (cong (alp []) (nxt-miss [] z (λ ()))) (alp-out {[]} {z} (λ ())))) cycles-id

-- The word d d⁻¹ has the identity as face permutation.
module Pair (d : Fin N) (cw : Closed (d ∷ fl d ∷ [])) where
  w₀ : List (Fin N)
  w₀ = d ∷ fl d ∷ []

  φ-id : ∀ z → φ w₀ z ≡ z
  φ-id z with z ∈? w₀
  ... | no n = trans (cong (alp w₀) (nxt-miss w₀ z n)) (alp-out n)
  ... | yes (here refl) = trans (cong (alp w₀) (nxt-uq w₀ [] (fl d ∷ []) z refl (Closed.uniq cw)))
                            (trans (alp-in (there (here refl))) (fl-inv z))
  ... | yes (there (here refl)) = trans (cong (alp w₀) (nxt-uq w₀ (d ∷ []) [] z refl (Closed.uniq cw))) (alp-in (here refl))

  faces-pair : cycles (φ w₀) ≡ cycles (φ [])
  faces-pair = trans (trans (cycles-cong φ-id) cycles-id) (sym faces-nil)
