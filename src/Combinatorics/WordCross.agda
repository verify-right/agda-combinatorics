{-# OPTIONS --safe --without-K #-}
-- Faces of a crossing step.
--
-- For a matched word W = x A y B x⁻¹ C y⁻¹ D (x⁻¹ = fl x) and V = C B A D, cutting the four darts
-- x, x⁻¹, y, y⁻¹ out of the face permutation φ_W = alp W ∘ nxt W gives φ_V pointwise (`cut4-faces`).
-- Two contractions do this (`Combinatorics.DartContraction.FaceContract`): the first splits the vertex of W
-- into the cycles A y B and C y⁻¹ D, the second merges them into the vertex of V.
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)

module Combinatorics.WordCross {N : ℕ} (fl : Fin N → Fin N) (fl-inv : ∀ d → fl (fl d) ≡ d) (fl-free : ∀ d → fl d ≢ d) where

open import Data.Fin.Properties using (_≟_)
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.List.Properties using (++-assoc)
open import Data.List.Membership.Propositional using (_∈_; _∉_)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ˡ; ∈-++⁺ʳ)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.List.Relation.Unary.Unique.Propositional using (Unique)
open import Data.List.Relation.Binary.Permutation.Propositional using (_↭_; prep; ↭-trans; ↭-reflexive)
open import Data.List.Relation.Binary.Permutation.Propositional.Properties using (shift; shifts; ++-comm; ++⁺ˡ; ++⁺ʳ)
open import Data.Empty using (⊥)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong; subst)
open import Combinatorics.Shortcut using (sc; shortcut-inj)
open import Combinatorics.ShortcutCompose using (sc-cong)
open import Combinatorics.CutFour using (cut4)
open import Combinatorics.TranspositionCycles using (tr; tr-inj)
open import Combinatorics.DartContraction using (module FaceContract)
open import Combinatorics.WordRotation {Fin N} _≟_
open import Combinatorics.WordKit {N} using (uniq-↭)
open import Combinatorics.WordContract {N} using (cont; cont-nxt; cont2-nxt)
open import Combinatorics.MatchedReduction {Fin N} _≟_ fl fl-inv fl-free using (Closed; closed-rest; module Closed)
open import Combinatorics.WordFaces fl fl-inv fl-free

W : Fin N → List (Fin N) → Fin N → List (Fin N) → List (Fin N) → List (Fin N) → List (Fin N)
W x A y B C D = x ∷ (A ++ y ∷ B) ++ fl x ∷ (C ++ fl y ∷ D)

-- The word after the crossing step.
V : List (Fin N) → List (Fin N) → List (Fin N) → List (Fin N) → List (Fin N)
V A B C D = C ++ B ++ A ++ D

-- Face permutation of a word.
φ : List (Fin N) → Fin N → Fin N
φ w z = alp w (nxt w z)

pair-closed : ∀ x {d} → d ∈ x ∷ fl x ∷ [] → fl d ∈ x ∷ fl x ∷ []
pair-closed x (here refl) = there (here refl)
pair-closed x (there (here refl)) = here (fl-inv x)
pair-closed x (there (there ()))

perm-pair : ∀ x A y B C D → W x A y B C D ↭ x ∷ fl x ∷ ((A ++ y ∷ B) ++ (C ++ fl y ∷ D))
perm-pair x A y B C D = prep x (shift (fl x) (A ++ y ∷ B) (C ++ fl y ∷ D))

perm-blocks : ∀ (A B C D : List (Fin N)) → (A ++ B) ++ C ++ D ↭ C ++ B ++ A ++ D
perm-blocks A B C D =
  ↭-trans (↭-reflexive (++-assoc A B (C ++ D)))
  (↭-trans (shifts A B {C ++ D})
  (↭-trans (↭-reflexive (sym (++-assoc B A (C ++ D))))
  (↭-trans (shifts (B ++ A) C {D})
           (↭-reflexive (cong (C ++_) (++-assoc B A D))))))

perm-pair2 : ∀ A y B C D → (A ++ y ∷ B) ++ (C ++ fl y ∷ D) ↭ y ∷ fl y ∷ V A B C D
perm-pair2 A y B C D =
  ↭-trans (++⁺ʳ (C ++ fl y ∷ D) (shift y A B))
    (prep y (↭-trans (↭-reflexive (sym (++-assoc (A ++ B) C (fl y ∷ D))))
             (↭-trans (shift (fl y) ((A ++ B) ++ C) D)
               (prep (fl y) (↭-trans (↭-reflexive (++-assoc (A ++ B) C D)) (perm-blocks A B C D))))))

module Cross (x : Fin N) (A : List (Fin N)) (y : Fin N) (B C D : List (Fin N)) (cw : Closed (W x A y B C D)) where
  Q R : List (Fin N)
  Q = A ++ y ∷ B
  R = C ++ fl y ∷ D
  w₁ : List (Fin N)
  w₁ = Q ++ R

  uW : Unique (W x A y B C D)
  uW = uniq cw
    where open Closed

  p₁ : W x A y B C D ↭ (x ∷ fl x ∷ []) ++ w₁
  p₁ = perm-pair x A y B C D

  cw₁ : Closed w₁
  cw₁ = closed-rest cw p₁ (pair-closed x)

  p₂ : w₁ ↭ (y ∷ fl y ∷ []) ++ V A B C D
  p₂ = perm-pair2 A y B C D

  cv : Closed (V A B C D)
  cv = closed-rest cw₁ p₂ (pair-closed y)

  u₁ : Unique (x ∷ fl x ∷ w₁)
  u₁ = uniq-↭ p₁ uW

  u₂ : Unique (y ∷ fl y ∷ V A B C D)
  u₂ = uniq-↭ p₂ (Closed.uniq cw₁)

  σ₁ : Fin N → Fin N
  σ₁ = cont (nxt (W x A y B C D)) x (fl x)

  inj₀ : ∀ {a b} → nxt (W x A y B C D) a ≡ nxt (W x A y B C D) b → a ≡ b
  inj₀ = nxt-inj (W x A y B C D) uW

  xx : x ≡ fl x → ⊥
  xx e = fl-free x (sym e)

  yy : y ≡ fl y → ⊥
  yy e = fl-free y (sym e)

  x∈ : x ∈ W x A y B C D
  x∈ = here refl

  y∈ : y ∈ w₁
  y∈ = ∈-++⁺ˡ (∈-++⁺ʳ A (here refl))

  module F₁ = FaceContract (nxt (W x A y B C D)) (alp (W x A y B C D)) inj₀ (alp-inv cw) x (fl x) xx
                (alp-in x∈)

  σ₁-nxt : ∀ z → σ₁ z ≡ nxt R (nxt Q z)
  σ₁-nxt = cont-nxt x (fl x) Q R uW

  -- After the first contraction.
  φ₁ : ∀ z → sc (sc (φ (W x A y B C D)) x) (fl x) z ≡ alp w₁ (σ₁ z)
  φ₁ z = trans (sym (F₁.main z)) (alp-del (W x A y B C D) w₁ x p₁ u₁ (σ₁ z))

  inj₁ : ∀ {a b} → σ₁ a ≡ σ₁ b → a ≡ b
  inj₁ = shortcut-inj (sc (λ u → nxt (W x A y B C D) (tr x (fl x) u)) x)
           (shortcut-inj (λ u → nxt (W x A y B C D) (tr x (fl x) u))
             (λ e → tr-inj x (fl x) xx (inj₀ e)) x) (fl x)

  module F₂ = FaceContract σ₁ (alp w₁) inj₁ (alp-inv cw₁) y (fl y) yy (alp-in y∈)

  φ₁′ : ∀ z → sc (sc (φ (W x A y B C D)) x) (fl x) z ≡ alp w₁ (σ₁ z)
  φ₁′ = φ₁

  cut4-faces : ∀ z → cut4 (φ (W x A y B C D)) x (fl x) y (fl y) z ≡ φ (V A B C D) z
  cut4-faces z =
    trans (sc-cong (λ u → sc-cong (λ t → φ₁ t) y u) (fl y) z)
      (trans (sym (F₂.main z))
        (trans (cong (tr y (fl y) ∘ alp w₁) (cont2-nxt x A y B (fl x) C (fl y) D uW z))
               (alp-del w₁ (V A B C D) y p₂ u₂ (nxt (V A B C D) z))))
    where open import Function.Base using (_∘_)
