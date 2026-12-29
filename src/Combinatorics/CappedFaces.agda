{-# OPTIONS --safe --without-K #-}
-- Contracting a non-loop edge between two words keeps the number of faces.
--
-- Let X = x ∷ A and Y = fl x ∷ B be two words of a valid system X ∷ Y ∷ Rest.  The contracted system is
-- (B ++ A) ∷ Rest.  Its face permutation is the face permutation φ of the original system with x and fl x cut out,
--     φS ((B ++ A) ∷ Rest) = sc (sc φ x) (fl x)                                  (`φ-contract`),
-- by `Combinatorics.DartContraction.FaceContract.main` for the vertex permutation `Combinatorics.CappedContract.σ-merge`
-- and `Combinatorics.WordFaces.alp-del` for the partner map.  Each cut adds a cycle unless the dart is fixed.  The only
-- fixed case is A = B = [], the isolated edge: then φ swaps x and fl x, the first cut adds a cycle, the second
-- changes nothing, and the new word B ++ A is empty and carries one face.  In both cases
--     cycles φ' + empties' = cycles φ + empties + 2,       i.e. V, E decrease by one and F is unchanged.
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)

module Combinatorics.CappedFaces {N : ℕ} (fl : Fin N → Fin N) (fl-inv : ∀ d → fl (fl d) ≡ d)
  (fl-free : ∀ d → fl d ≢ d) where

open import Data.Nat.Base using (suc; _+_)
import Data.Nat.Properties as ℕP
open import Data.Nat.Tactic.RingSolver using (solve-∀)
open import Data.Fin.Properties using (_≟_)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List.Base using (List; []; _∷_; _++_; concat)
open import Data.List.Membership.Propositional using (_∈_; _∉_)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ˡ; ∈-++⁺ʳ)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.List.Relation.Unary.Unique.Propositional using (Unique)
open import Data.Product.Base using (_×_; _,_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.List.Properties using (++-identityʳ)
open import Data.List.Relation.Binary.Permutation.Propositional using (_↭_)
open import Function.Definitions using (Injective)
open import Relation.Binary.PropositionalEquality using (refl; sym; cong; cong₂; subst) renaming (trans to ≡-trans)
open import Combinatorics.OrbitCount using (module Count)
open Count using (cycles)
open import Combinatorics.Shortcut using (sc; sc-hit; sc-miss; shortcut-inj)
open import Combinatorics.ShortcutCycles using (cycles-cong; cycles-shortcut; cycles-shortcut-fixed)
open import Combinatorics.TranspositionCycles using (tr)
open import Combinatorics.DartDeletion using (cycles-cut2)
open import Combinatorics.DartContraction using (module FaceContract)
open import Combinatorics.WordRotation {Fin N} _≟_ using (nxt; nxt-miss; nxt-split; nxt-∈′; hd; uniq-∉suf)
open import Combinatorics.WordKit {N} using (uniq-↭)
open import Combinatorics.MatchedReduction {Fin N} _≟_ fl fl-inv fl-free using (Closed; module Closed)
open import Combinatorics.WordFaces fl fl-inv fl-free using (alp; alp-in; alp-inv; alp-del; fl-inj)
open import Combinatorics.CappedPerm {N}
open import Combinatorics.CappedContract {N}
open import Combinatorics.CappedSystem fl fl-inv fl-free using (φS; emp)

hd-cases : ∀ (a : Fin N) L → (L ≡ [] × hd a L ≡ a) ⊎ hd a L ∈ L
hd-cases a [] = inj₁ (refl , refl)
hd-cases a (b ∷ L) = inj₂ (here refl)

module Contract {x : Fin N} {A B : List (Fin N)} {Rest : Sys}
  (cl : ∀ {d} → d ∈ (x ∷ A) ++ fl x ∷ B ++ concat Rest → fl d ∈ (x ∷ A) ++ fl x ∷ B ++ concat Rest)
  (u : Unique ((x ∷ A) ++ fl x ∷ B ++ concat Rest)) where

  y : Fin N
  y = fl x

  S : Split x y A B Rest
  S = split x y A B Rest u

  open Merge S
  open Split S

  w w₁ : List (Fin N)
  w = (x ∷ A) ++ y ∷ B ++ concat Rest
  w₁ = (B ++ A) ++ concat Rest

  cw : Closed w
  cw = record { uniq = u ; clos = cl }

  α σ φ : Fin N → Fin N
  α = alp w
  σ = σS (X ∷ Y ∷ Rest)
  φ z = α (σ z)

  αinj : Injective _≡_ _≡_ α
  αinj {a} {b} e = ≡-trans (sym (alp-inv cw a)) (≡-trans (cong α e) (alp-inv cw b))

  σinj : Injective _≡_ _≡_ σ
  σinj = σS-inj (X ∷ Y ∷ Rest) u

  φinj : Injective _≡_ _≡_ φ
  φinj e = σinj (αinj e)

  αx : α x ≡ y
  αx = alp-in (here refl)

  p-front : w ↭ x ∷ fl x ∷ w₁
  p-front = perm-front x A y B (concat Rest)

  uF : Unique (x ∷ fl x ∷ w₁)
  uF = uniq-↭ p-front u

  φ-contract : ∀ z → φS ((B ++ A) ∷ Rest) z ≡ sc (sc φ x) y z
  φ-contract z =
    ≡-trans (cong (alp w₁) (sym (σ-merge z)))
      (≡-trans (sym (alp-del w w₁ x p-front uF (sc (sc (λ v → σ (tr x y v)) x) y z)))
        (FaceContract.main σ α σinj (alp-inv cw) x y x≢y αx z))

  -- values of σ at the two darts
  xX : ∀ {a} → a ∈ X → a ∈ w
  xX h = ∈-++⁺ˡ h

  yY : ∀ {a} → a ∈ Y → a ∈ w
  yY h = ∈-++⁺ʳ X (∈-++⁺ˡ h)

  a₁ b₁ : Fin N
  a₁ = hd x A
  b₁ = hd y B

  a₁∈ : a₁ ∈ X
  a₁∈ with hd-cases x A
  ... | inj₁ (_ , e) = subst (_∈ X) (sym e) (here refl)
  ... | inj₂ h = there h

  b₁∈ : b₁ ∈ Y
  b₁∈ with hd-cases y B
  ... | inj₁ (_ , e) = subst (_∈ Y) (sym e) (here refl)
  ... | inj₂ h = there h

  nxtX : nxt X x ≡ a₁
  nxtX = ≡-trans (nxt-split [] x A (λ ())) (cong (hd x) (++-identityʳ A))

  nxtY : nxt Y y ≡ b₁
  nxtY = ≡-trans (nxt-split [] y B (λ ())) (cong (hd y) (++-identityʳ B))

  σx : σ x ≡ a₁
  σx = ≡-trans (σ-fact x)
    (≡-trans (cong (λ t → R (nxt X t)) (nxt-miss Y x (λ h → dXY (here refl) h)))
      (≡-trans (cong R nxtX) (σS-miss Rest a₁ (λ h → dXR a₁∈ h))))

  σy : σ y ≡ b₁
  σy = ≡-trans (σ-fact y)
    (≡-trans (cong (λ t → R (nxt X t)) nxtY)
      (≡-trans (cong R (nxt-miss X b₁ (λ h → dXY h b₁∈))) (σS-miss Rest b₁ (λ h → dYR b₁∈ h))))

  φx : φ x ≡ fl a₁
  φx = ≡-trans (cong α σx) (alp-in (xX a₁∈))

  φy : φ y ≡ fl b₁
  φy = ≡-trans (cong α σy) (alp-in (yY b₁∈))

  fl-sw : ∀ {a b} → fl a ≡ b → a ≡ fl b
  fl-sw {a} e = ≡-trans (sym (fl-inv a)) (cong fl e)

  y∉B : y ∉ B
  y∉B = uniq-∉suf y B uY

  x∉A : x ∉ A
  x∉A = uniq-∉suf x A uX

  -- φ moves x
  n3 : φ x ≡ x → ⊥
  n3 e = dXY a₁∈ (subst (_∈ Y) (sym (fl-sw (≡-trans (sym φx) e))) (here refl))

  y≢x : y ≡ x → ⊥
  y≢x q = x≢y (sym q)

  -- a cut at x moves y unless both words are trivial
  n4 : (A ≡ [] → B ≡ [] → ⊥) → sc φ x y ≡ y → ⊥
  n4 ne e with hd-cases y B
  ... | inj₂ hb = dXY (here refl) (there (subst (_∈ B) b₁x hb))
    where
      miss : φ y ≡ x → ⊥
      miss q = y∉B (subst (_∈ B) (fl-sw (≡-trans (sym φy) q)) hb)
      b₁x : b₁ ≡ x
      b₁x = ≡-trans (fl-sw (≡-trans (sym φy) (≡-trans (sym (sc-miss φ x y y≢x miss)) e))) (fl-inv x)
  ... | inj₁ (B0 , b1y) with hd-cases x A
  ...   | inj₁ (A0 , _) = ne A0 B0
  ...   | inj₂ ha = x∉A (subst (_∈ A) a₁x ha)
    where
      φy-x : φ y ≡ x
      φy-x = ≡-trans φy (≡-trans (cong fl b1y) (fl-inv x))
      a₁x : a₁ ≡ x
      a₁x = ≡-trans (fl-sw (≡-trans (sym φx) (≡-trans (sym (sc-hit φ x y y≢x φy-x)) e))) (fl-inv x)

  faces-ne : (A ≡ [] → B ≡ [] → ⊥) → cycles (φS ((B ++ A) ∷ Rest)) ≡ cycles φ + 2
  faces-ne ne = ≡-trans (cycles-cong φ-contract) (cycles-cut2 φ φinj x y n3 (n4 ne))

  -- the isolated edge
  faces-iso : A ≡ [] → B ≡ [] → cycles (φS ((B ++ A) ∷ Rest)) ≡ cycles φ + 1
  faces-iso A0 B0 = ≡-trans (cycles-cong φ-contract) (≡-trans (cycles-shortcut-fixed (sc φ x) y fix (shortcut-inj φ φinj x))
    (cycles-shortcut φ φinj x n3))
    where
      a₁x : a₁ ≡ x
      a₁x = cong (hd x) A0
      b₁y : b₁ ≡ y
      b₁y = cong (hd y) B0
      φx-y : φ x ≡ y
      φx-y = ≡-trans φx (cong fl a₁x)
      φy-x : φ y ≡ x
      φy-x = ≡-trans φy (≡-trans (cong fl b₁y) (fl-inv x))
      fix : sc φ x y ≡ y
      fix = ≡-trans (sc-hit φ x y y≢x φy-x) φx-y

private
  ar-iso : ∀ c e → (c + 1) + suc e ≡ (c + e) + 2
  ar-iso = solve-∀
  ar-ne : ∀ c e → (c + 2) + e ≡ (c + e) + 2
  ar-ne = solve-∀

  emp-nil : ∀ Rest → emp ([] ∷ Rest) ≡ suc (emp Rest)
  emp-nil Rest = refl

  emp-cons : ∀ L Rest → (L ≡ [] → ⊥) → emp (L ∷ Rest) ≡ emp Rest
  emp-cons [] Rest ne = ⊥-elim (ne refl)
  emp-cons (_ ∷ _) Rest ne = refl

  conical : ∀ (B A : List (Fin N)) → B ++ A ≡ [] → B ≡ [] × A ≡ []
  conical [] A e = refl , e
  conical (_ ∷ B) A ()

  nilDec : ∀ (A B : List (Fin N)) → (A ≡ [] × B ≡ []) ⊎ ((A ≡ [] → B ≡ [] → ⊥))
  nilDec [] [] = inj₁ (refl , refl)
  nilDec [] (_ ∷ _) = inj₂ (λ _ ())
  nilDec (_ ∷ _) _ = inj₂ (λ ())

-- Contracting an edge between two words keeps the number of faces, counting an empty word as a face.
faces-contract : ∀ {x A B Rest}
  (cl : ∀ {d} → d ∈ (x ∷ A) ++ fl x ∷ B ++ concat Rest → fl d ∈ (x ∷ A) ++ fl x ∷ B ++ concat Rest)
  (u : Unique ((x ∷ A) ++ fl x ∷ B ++ concat Rest)) →
  cycles (φS ((B ++ A) ∷ Rest)) + emp ((B ++ A) ∷ Rest)
    ≡ cycles (φS ((x ∷ A) ∷ (fl x ∷ B) ∷ Rest)) + emp ((x ∷ A) ∷ (fl x ∷ B) ∷ Rest) + 2
faces-contract {x} {A} {B} {Rest} cl u with nilDec A B
... | inj₁ (A0 , B0) = ≡-trans (cong₂ _+_ e1 e2) (ar-iso (cycles φ₀) (emp Rest))
  where
    φ₀ : Fin N → Fin N
    φ₀ = φS ((x ∷ A) ∷ (fl x ∷ B) ∷ Rest)
    e1 : cycles (φS ((B ++ A) ∷ Rest)) ≡ cycles φ₀ + 1
    e1 = Contract.faces-iso {x} {A} {B} {Rest} cl u A0 B0
    e2 : emp ((B ++ A) ∷ Rest) ≡ suc (emp Rest)
    e2 = ≡-trans (cong (λ L → emp (L ∷ Rest)) (cong₂ _++_ B0 A0)) (emp-nil Rest)
... | inj₂ ne = ≡-trans (cong₂ _+_ e1 e2) (ar-ne (cycles φ₀) (emp Rest))
  where
    φ₀ : Fin N → Fin N
    φ₀ = φS ((x ∷ A) ∷ (fl x ∷ B) ∷ Rest)
    ne′ : B ++ A ≡ [] → ⊥
    ne′ e with conical B A e
    ... | B0 , A0 = ne A0 B0
    e1 : cycles (φS ((B ++ A) ∷ Rest)) ≡ cycles φ₀ + 2
    e1 = Contract.faces-ne {x} {A} {B} {Rest} cl u ne
    e2 : emp ((B ++ A) ∷ Rest) ≡ emp Rest
    e2 = emp-cons (B ++ A) Rest ne′
