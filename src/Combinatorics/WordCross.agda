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
open import Data.List.Relation.Binary.Permutation.Propositional using (_↭_; prep; swap; ↭-refl; ↭-sym; ↭-trans; ↭-reflexive)
open import Data.List.Relation.Binary.Permutation.Propositional.Properties using (shift; shifts; ++-comm; ++⁺ˡ; ++⁺ʳ)
open import Data.Empty using (⊥; ⊥-elim)
import Data.List.Relation.Unary.All as All
open import Data.List.Relation.Unary.AllPairs using (_∷_)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong; subst)
open import Combinatorics.Shortcut using (sc; shortcut-inj; sc-hit; sc-miss)
open import Combinatorics.ShortcutCompose using (sc-cong)
open import Combinatorics.ShortcutCycles using (cycles-cong)
open import Combinatorics.OrbitCount using (module Count)
open Count using (cycles)
open import Data.Nat.Base using (_+_)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Relation.Nullary using (Dec; yes; no)
open import Combinatorics.CutFour using (cut4)
open import Combinatorics.TranspositionCycles using (tr; tr-inj)
open import Combinatorics.DartContraction using (module FaceContract)
open import Combinatorics.WordRotation {Fin N} _≟_
open import Combinatorics.WordKit {N} using (uniq-↭; nxt-uq)
open import Combinatorics.CutFour using (cycles-cut4)
open import Combinatorics.WordCycles {N} using (cycles-nxt; cycles-id)
open import Data.List.Membership.DecPropositional (_≟_ {N}) using (_∈?_)
open import Data.List.Relation.Binary.Permutation.Propositional.Properties using (∈-resp-↭)
open import Data.List.Base using (length)
open import Combinatorics.WordContract {N} using (cont; cont-nxt; cont2-nxt)
open import Combinatorics.MatchedReduction {Fin N} _≟_ fl fl-inv fl-free using (Closed; closed-rest; uniq-split; module Closed)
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

hdQ : ∀ a (A : List (Fin N)) y B T T₂ → hd a (((A ++ y ∷ B) ++ T) ++ T₂) ∈ A ++ y ∷ B
hdQ a [] y B T T₂ = here refl
hdQ a (_ ∷ A) y B T T₂ = here refl

hdR : ∀ a (C : List (Fin N)) fy D T → hd a ((C ++ fy ∷ D) ++ T) ∈ C ++ fy ∷ D
hdR a [] fy D T = here refl
hdR a (_ ∷ C) fy D T = here refl

uq-head : ∀ {a : Fin N} {L} → Unique (a ∷ L) → a ∉ L
uq-head (p ∷ _) h = All.lookup p h refl

uq-tail : ∀ {a : Fin N} {L} → Unique (a ∷ L) → Unique L
uq-tail (_ ∷ u) = u

V-nil : ∀ {A B C D : List (Fin N)} → A ≡ [] → B ≡ [] → C ≡ [] → D ≡ [] → V A B C D ≡ []
V-nil refl refl refl refl = refl

-- A letter alone in its cycle: the word is that letter.
nxt-self : ∀ (L : List (Fin N)) a T → Unique (L ++ a ∷ T) → nxt (L ++ a ∷ T) a ≡ a → L ≡ [] × T ≡ []
nxt-self L a T u e = go L T aL aT (trans (sym (nxt-uq (L ++ a ∷ T) L T a refl u)) e)
  where
    aL : a ∉ L
    aL = uniq-∉pre L a T u
    aT : a ∉ T
    aT with uniq-split L (a ∷ T) u
    ... | _ , (pa ∷ _) , _ = λ h → All.lookup pa h refl
    go : ∀ L′ T′ → a ∉ L′ → a ∉ T′ → hd a (T′ ++ L′) ≡ a → L′ ≡ [] × T′ ≡ []
    go [] [] _ _ h = refl , refl
    go (l ∷ L′) [] n _ h = ⊥-elim (n (here (sym h)))
    go L′ (t ∷ T′) _ n h = ⊥-elim (n (here (sym h)))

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

  ------------------------------------------------------------------
  -- No dart is alone in its cycle at the four cuts

  x∉w₁ : x ∉ w₁
  x∉w₁ h = uq-head u₁ (there h)

  fx∉w₁ : fl x ∉ w₁
  fx∉w₁ = uq-head (uq-tail u₁)

  x∉Q : x ∉ Q
  x∉Q h = x∉w₁ (∈-++⁺ˡ h)
  x∉R : x ∉ R
  x∉R h = x∉w₁ (∈-++⁺ʳ Q h)
  fx∉Q : fl x ∉ Q
  fx∉Q h = fx∉w₁ (∈-++⁺ˡ h)

  uQ : Unique Q
  uQ = proj₁ (uniq-split Q R (Closed.uniq cw₁))
  uR : Unique R
  uR = proj₁ (proj₂ (uniq-split Q R (Closed.uniq cw₁)))
  dj : ∀ {z} → z ∈ Q → z ∈ R → ⊥
  dj = proj₂ (proj₂ (uniq-split Q R (Closed.uniq cw₁)))

  y∈Q : y ∈ Q
  y∈Q = ∈-++⁺ʳ A (here refl)
  fy∈R : fl y ∈ R
  fy∈R = ∈-++⁺ʳ C (here refl)
  y∉R : y ∉ R
  y∉R h = dj y∈Q h
  fy∉Q : fl y ∉ Q
  fy∉Q h = dj h fy∈R

  n₁ : φ (W x A y B C D) x ≡ x → ⊥
  n₁ e = fx∉Q (subst (_∈ Q) (trans (sym (fl-inv q)) (cong fl (trans (sym (φx)) e))) qQ)
    where
      q : Fin N
      q = hd x (((A ++ y ∷ B) ++ fl x ∷ R) ++ [])
      qQ : q ∈ Q
      qQ = hdQ x A y B (fl x ∷ R) []
      φx : φ (W x A y B C D) x ≡ fl q
      φx = trans (cong (alp (W x A y B C D)) (nxt-uq (W x A y B C D) [] ((A ++ y ∷ B) ++ fl x ∷ R) x refl uW))
             (alp-in (there (∈-++⁺ˡ qQ)))

  n₂ : sc (φ (W x A y B C D)) x (fl x) ≡ fl x → ⊥
  n₂ e = go (φ (W x A y B C D) (fl x) ≟ x)
    where
      q r : Fin N
      q = hd x (((A ++ y ∷ B) ++ fl x ∷ R) ++ [])
      r = hd (fl x) ((C ++ fl y ∷ D) ++ x ∷ Q)
      qQ : q ∈ Q
      qQ = hdQ x A y B (fl x ∷ R) []
      rR : r ∈ R
      rR = hdR (fl x) C (fl y) D (x ∷ Q)
      φx : φ (W x A y B C D) x ≡ fl q
      φx = trans (cong (alp (W x A y B C D)) (nxt-uq (W x A y B C D) [] ((A ++ y ∷ B) ++ fl x ∷ R) x refl uW))
             (alp-in (there (∈-++⁺ˡ qQ)))
      φfx : φ (W x A y B C D) (fl x) ≡ fl r
      φfx = trans (cong (alp (W x A y B C D)) (nxt-uq (W x A y B C D) (x ∷ Q) R (fl x) refl uW))
              (alp-in (there (∈-++⁺ʳ Q (there rR))))
      go : Dec (φ (W x A y B C D) (fl x) ≡ x) → ⊥
      go (yes h) = x∉Q (subst (_∈ Q) (fl-inj (trans (sym φx) (trans (sym (sc-hit (φ (W x A y B C D)) x (fl x) (λ z → xx (sym z)) h)) e))) qQ)
      go (no h) = x∉R (subst (_∈ R) (fl-inj (trans (sym φfx) (trans (sym (sc-miss (φ (W x A y B C D)) x (fl x) (λ z → xx (sym z)) h)) e))) rR)

  ψ : Fin N → Fin N
  ψ z = alp w₁ (σ₁ z)

  nxtQ∈ : ∀ {z} → z ∈ Q → σ₁ z ≡ nxt Q z
  nxtQ∈ {z} h = trans (σ₁-nxt z) (nxt-miss R (nxt Q z) (λ m → dj (nxt-∈′ Q z uQ h) m))

  ψy : ψ y ≡ fl (nxt Q y)
  ψy = trans (cong (alp w₁) (nxtQ∈ y∈Q)) (alp-in (∈-++⁺ˡ (nxt-∈′ Q y uQ y∈Q)))

  n₃ : sc (sc (φ (W x A y B C D)) x) (fl x) y ≡ y → ⊥
  n₃ e = fy∉Q (subst (_∈ Q) (trans (sym (fl-inv (nxt Q y))) (cong fl (trans (sym ψy) (trans (sym (φ₁ y)) e)))) (nxt-∈′ Q y uQ y∈Q))

  σ₁fy : σ₁ (fl y) ≡ nxt R (fl y)
  σ₁fy = trans (σ₁-nxt (fl y)) (cong (nxt R) (nxt-miss Q (fl y) fy∉Q))

  ψfy : ψ (fl y) ≡ fl (nxt R (fl y))
  ψfy = trans (cong (alp w₁) σ₁fy) (alp-in (∈-++⁺ʳ Q (nxt-∈′ R (fl y) uR fy∈R)))

  n₄ : (V A B C D ≡ [] → ⊥) → sc (sc (sc (φ (W x A y B C D)) x) (fl x)) y (fl y) ≡ fl y → ⊥
  n₄ ne e = go (ψ (fl y) ≟ y) (trans (sym (sc-cong φ₁ y (fl y))) e)
    where
      go : Dec (ψ (fl y) ≡ y) → sc ψ y (fl y) ≡ fl y → ⊥
      go (no h) e′ = y∉R (subst (_∈ R) (fl-inj (trans (sym ψfy) (trans (sym (sc-miss ψ y (fl y) (λ z → yy (sym z)) h)) e′)))
                        (nxt-∈′ R (fl y) uR fy∈R))
      go (yes h) e′ with nxt-self C (fl y) D uR (trans (sym (fl-inv (nxt R (fl y)))) (trans (cong fl (trans (sym ψfy) h)) refl))
                       | nxt-self A y B uQ (fl-inj (trans (sym ψy) (trans (sym (sc-hit ψ y (fl y) (λ z → yy (sym z)) h)) e′)))
      ... | c , d | a , b = ne (V-nil a b c d)

  φinj : ∀ {a b} → φ (W x A y B C D) a ≡ φ (W x A y B C D) b → a ≡ b
  φinj e = inj₀ (trans (sym (alp-inv cw _)) (trans (cong (alp (W x A y B C D)) e) (alp-inv cw _)))

  -- Each crossing step adds four to the number of faces (padded count).
  faces-cross : (V A B C D ≡ [] → ⊥) → cycles (φ (V A B C D)) ≡ cycles (φ (W x A y B C D)) + 4
  faces-cross ne = trans (sym (cycles-cong cut4-faces))
    (cycles-cut4 (φ (W x A y B C D)) φinj x (fl x) y (fl y) n₁ n₂ n₃ (n₄ ne))

-- The crossing word x y x⁻¹ y⁻¹ of the torus has one vertex and one face.
import Data.Nat.Properties as ℕP

module Torus (x y : Fin N) (cw : Closed (W x [] y [] [] [])) where
  W₀ W₁ : List (Fin N)
  W₀ = W x [] y [] [] []
  W₁ = x ∷ fl y ∷ fl x ∷ y ∷ []

  p : W₀ ↭ W₁
  p = prep x (↭-trans (swap y (fl x) ↭-refl) (↭-trans (prep (fl x) (swap y (fl y) ↭-refl)) (swap (fl x) (fl y) ↭-refl)))

  u₀ : Unique W₀
  u₀ = Closed.uniq cw
  u₁ : Unique W₁
  u₁ = uniq-↭ p u₀

  φ-nxt : ∀ z → φ W₀ z ≡ nxt W₁ z
  φ-nxt z with z ∈? W₀
  ... | no n = trans (cong (alp W₀) (nxt-miss W₀ z n))
                 (trans (alp-out n) (sym (nxt-miss W₁ z (λ h → n (∈-resp-↭ (↭-sym p) h)))))
  ... | yes (here refl) =
    trans (cong (alp W₀) (nxt-uq W₀ [] (y ∷ fl x ∷ fl y ∷ []) z refl u₀))
      (trans (alp-in (there (here refl))) (sym (nxt-uq W₁ [] (fl y ∷ fl x ∷ y ∷ []) z refl u₁)))
  ... | yes (there (here refl)) =
    trans (cong (alp W₀) (nxt-uq W₀ (x ∷ []) (fl x ∷ fl y ∷ []) z refl u₀))
      (trans (alp-in (there (there (here refl)))) (trans (fl-inv x) (sym (nxt-uq W₁ (x ∷ fl y ∷ fl x ∷ []) [] z refl u₁))))
  ... | yes (there (there (here refl))) =
    trans (cong (alp W₀) (nxt-uq W₀ (x ∷ y ∷ []) (fl y ∷ []) (fl x) refl u₀))
      (trans (alp-in (there (there (there (here refl))))) (trans (fl-inv y) (sym (nxt-uq W₁ (x ∷ fl y ∷ []) (y ∷ []) (fl x) refl u₁))))
  ... | yes (there (there (there (here refl)))) =
    trans (cong (alp W₀) (nxt-uq W₀ (x ∷ y ∷ fl x ∷ []) [] (fl y) refl u₀))
      (trans (alp-in (here refl)) (sym (nxt-uq W₁ (x ∷ []) (fl x ∷ y ∷ []) (fl y) refl u₁)))

  -- Faces of the torus word: N − 3.  Faces of the empty word: N.
  faces-torus : cycles (φ W₀) + 3 ≡ cycles (φ [])
  faces-torus = trans (ℕP.+-cancelʳ-≡ 1 _ _ (trans (ℕP.+-assoc (cycles (φ W₀)) 3 1)
                         (trans (cong (_+ 4) (cycles-cong φ-nxt)) (cycles-nxt x (fl y ∷ fl x ∷ y ∷ []) u₁))))
                      (sym φ₀)
    where
      φ₀ : cycles (φ []) ≡ N
      φ₀ = trans (cycles-cong (λ z → trans (cong (alp []) (nxt-miss [] z (λ ()))) (alp-out {[]} {z} (λ ())))) cycles-id
