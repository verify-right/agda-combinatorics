{-# OPTIONS --safe --without-K #-}
-- Contraction certificates for multi-vertex dart systems.
--
-- `Step Ls Ms` is one of
--   * `perm`: Ls and Ms are permutations of each other (reordering the vertices),
--   * `rot`: one word is rotated, (P ++ Z) ↦ (Z ++ P),
--   * `merge`: an edge {x, fl x} between two words x ∷ A and fl x ∷ B is contracted to the word B ++ A.
-- `Contracts` is the reflexive-transitive closure.  Each step preserves `Valid` (`valid-step`) and the quantity
--     E Ls = 2 V + 2 (cycles φ + empties) + darts
-- (`E-step`; for `merge`, V and darts drop by 1 and 2 and the face count rises by 2, `Combinatorics.CappedFaces`).
-- Hence Euler's formula `Euler Ls γ c` of `Combinatorics.CappedSystem` transfers backwards along a certificate
-- (`euler-contracts`): the component count c and the genus γ of a system are those of any system it contracts to.
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)

module Combinatorics.CappedSteps {N : ℕ} (fl : Fin N → Fin N) (fl-inv : ∀ d → fl (fl d) ≡ d)
  (fl-free : ∀ d → fl d ≢ d) where

open import Data.Nat.Base using (ℕ; suc; _+_; _*_)
open import Data.Nat.Tactic.RingSolver using (solve-∀)
open import Data.Fin.Properties using (_≟_)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List.Base using (List; []; _∷_; _++_; concat; length)
open import Data.List.Properties using (length-++; ++-conicalˡ; ++-conicalʳ)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.DecPropositional (_≟_ {N}) using (_∈?_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.List.Relation.Unary.All as All using (lookup)
open import Data.List.Relation.Unary.AllPairs using (_∷_)
open import Data.List.Relation.Unary.Unique.Propositional using (Unique)
open import Data.List.Relation.Unary.Unique.Propositional.Properties using (++⁺)
open import Data.List.Relation.Binary.Permutation.Propositional using (_↭_; refl; prep; swap; trans; ↭-sym; ↭-reflexive)
open import Data.List.Relation.Binary.Permutation.Propositional.Properties using (++-comm; ++⁺ʳ; ∈-resp-↭; ↭-length)
open import Data.Product.Base using (_×_; _,_; proj₁)
open import Relation.Binary.Construct.Closure.ReflexiveTransitive using (Star; ε; _◅_)
open import Relation.Binary.PropositionalEquality using (refl; sym; cong; cong₂) renaming (trans to ≡-trans)
open import Relation.Nullary using (yes; no; Dec)
open import Combinatorics.OrbitCount using (module Count)
open Count using (cycles)
open import Combinatorics.ShortcutCycles using (cycles-cong)
open import Combinatorics.WordRotation {Fin N} _≟_ using (nxt)
open import Combinatorics.WordKit {N} using (nxt-rot; uniq-++; uniq-↭)
open import Combinatorics.WordFaces fl fl-inv fl-free using (alp; alp-in; alp-out)
open import Combinatorics.CappedPerm {N} using (Sys; σS; σS-↭; concat-↭)
open import Combinatorics.CappedContract {N} using (Split; split; perm-front; module Merge)
open import Combinatorics.CappedSystem fl fl-inv fl-free using (Valid; module Valid; Euler; φS; emp; darts)
open import Combinatorics.CappedFaces fl fl-inv fl-free using (faces-contract)

data Step : Sys → Sys → Set where
  perm  : ∀ {Ls Ms} → Ls ↭ Ms → Step Ls Ms
  rot   : ∀ P Z Rest → Step ((P ++ Z) ∷ Rest) ((Z ++ P) ∷ Rest)
  merge : ∀ x A B Rest → Step ((x ∷ A) ∷ (fl x ∷ B) ∷ Rest) ((B ++ A) ∷ Rest)

Contracts : Sys → Sys → Set
Contracts = Star Step

------------------------------------------------------------------------
-- Reordering

alp-↭ : ∀ {w w′ : List (Fin N)} → w ↭ w′ → ∀ d → alp w d ≡ alp w′ d
alp-↭ {w} {w′} p d = go (d ∈? w)
  where
    go : Dec (d ∈ w) → alp w d ≡ alp w′ d
    go (yes h) = ≡-trans (alp-in h) (sym (alp-in (∈-resp-↭ p h)))
    go (no n) = ≡-trans (alp-out n) (sym (alp-out (λ h → n (∈-resp-↭ (↭-sym p) h))))

emp-↭ : ∀ {Ls Ms : Sys} → Ls ↭ Ms → emp Ls ≡ emp Ms
emp-↭ refl = refl
emp-↭ (prep [] p) = cong suc (emp-↭ p)
emp-↭ (prep (_ ∷ _) p) = emp-↭ p
emp-↭ (swap [] [] p) = cong (λ k → suc (suc k)) (emp-↭ p)
emp-↭ (swap [] (_ ∷ _) p) = cong suc (emp-↭ p)
emp-↭ (swap (_ ∷ _) [] p) = cong suc (emp-↭ p)
emp-↭ (swap (_ ∷ _) (_ ∷ _) p) = emp-↭ p
emp-↭ (trans p q) = ≡-trans (emp-↭ p) (emp-↭ q)

-- the quantity preserved by steps
E : Sys → ℕ
E Ls = 2 * length Ls + 2 * (cycles (φS Ls) + emp Ls) + length (darts Ls)

-- equal vertex permutations on reordered darts: equal face counts
φ-resp : ∀ {Ls Ms : Sys} → darts Ls ↭ darts Ms → (∀ z → σS Ls z ≡ σS Ms z) → cycles (φS Ls) ≡ cycles (φS Ms)
φ-resp {Ls} {Ms} p h = cycles-cong (λ z → ≡-trans (alp-↭ p (σS Ls z)) (cong (alp (darts Ms)) (h z)))

E-resp : ∀ (Ls Ms : Sys) → length Ls ≡ length Ms → darts Ls ↭ darts Ms → (∀ z → σS Ls z ≡ σS Ms z) → emp Ls ≡ emp Ms →
         E Ls ≡ E Ms
E-resp Ls Ms l p h e =
  cong₂ (λ (a b : ℕ) → a + b) (cong₂ (λ (a b : ℕ) → 2 * a + 2 * b) l (cong₂ (λ (a b : ℕ) → a + b) (φ-resp {Ls} {Ms} p h) e)) (↭-length p)

darts-rot : ∀ P Z Rest → darts ((P ++ Z) ∷ Rest) ↭ darts ((Z ++ P) ∷ Rest)
darts-rot P Z Rest = ++⁺ʳ (concat Rest) (++-comm P Z)

emp-rot : ∀ P Z Rest → emp ((P ++ Z) ∷ Rest) ≡ emp ((Z ++ P) ∷ Rest)
emp-rot [] [] Rest = refl
emp-rot [] (_ ∷ _) Rest = refl
emp-rot (_ ∷ _) [] Rest = refl
emp-rot (_ ∷ _) (_ ∷ _) Rest = refl

------------------------------------------------------------------------
-- Validity

valid-↭ : ∀ {Ls Ms : Sys} → darts Ls ↭ darts Ms → Valid Ls → Valid Ms
valid-↭ p V = record { uniq = uniq-↭ p uniq ; clos = λ h → ∈-resp-↭ p (clos (∈-resp-↭ (↭-sym p) h)) }
  where open Valid V

private
  ar-merge : ∀ r f a b d → 2 * suc (suc r) + 2 * f + (suc a + (suc b + d)) ≡ 2 * suc r + 2 * (f + 2) + ((b + a) + d)
  ar-merge = solve-∀

valid-merge : ∀ x A B Rest → Valid ((x ∷ A) ∷ (fl x ∷ B) ∷ Rest) → Valid ((B ++ A) ∷ Rest)
valid-merge x A B Rest V = record { uniq = ++⁺ uBA uR (λ (h , hR) → dBAR h hR) ; clos = c }
  where
    open Valid V
    S : Split x (fl x) A B Rest
    S = split x (fl x) A B Rest uniq
    open Split S
    w₁ : List (Fin N)
    w₁ = (B ++ A) ++ concat Rest
    p : (x ∷ A) ++ fl x ∷ B ++ concat Rest ↭ x ∷ fl x ∷ w₁
    p = perm-front x A (fl x) B (concat Rest)
    uF : Unique (x ∷ fl x ∷ w₁)
    uF = uniq-↭ p uniq
    go : ∀ {d} → d ∈ w₁ → fl d ∈ x ∷ fl x ∷ w₁ → Unique (x ∷ fl x ∷ w₁) → fl d ∈ w₁
    go {d} h (here e) (_ ∷ (py ∷ _)) = ⊥-elim (lookup py h (sym (≡-trans (sym (fl-inv d)) (cong fl e))))
    go {d} h (there (here e)) (px ∷ _) =
      ⊥-elim (lookup px (there h) (sym (≡-trans (sym (fl-inv d)) (≡-trans (cong fl e) (fl-inv x)))))
    go h (there (there q)) _ = q
    c : ∀ {d} → d ∈ w₁ → fl d ∈ w₁
    c {d} h = go h (∈-resp-↭ p (clos (∈-resp-↭ (↭-sym p) (there (there h))))) uF

valid-step : ∀ {Ls Ms} → Step Ls Ms → Valid Ls → Valid Ms
valid-step (perm p) V = valid-↭ (concat-↭ p) V
valid-step (rot P Z Rest) V = valid-↭ (darts-rot P Z Rest) V
valid-step (merge x A B Rest) V = valid-merge x A B Rest V

valid-contracts : ∀ {Ls Ms} → Contracts Ls Ms → Valid Ls → Valid Ms
valid-contracts ε V = V
valid-contracts (s ◅ ss) V = valid-contracts ss (valid-step s V)

------------------------------------------------------------------------
-- The count E

E-step : ∀ {Ls Ms} → Valid Ls → Step Ls Ms → E Ls ≡ E Ms
E-step {Ls} {Ms} V (perm p) =
  E-resp Ls Ms (↭-length p) (concat-↭ p) (σS-↭ p (Valid.uniq V)) (emp-↭ p)
E-step V (rot P Z Rest) =
  E-resp ((P ++ Z) ∷ Rest) ((Z ++ P) ∷ Rest) refl (darts-rot P Z Rest) (λ z → nxt-rot P Z (proj₁ (uniq-++ (P ++ Z) _ (Valid.uniq V))) (σS Rest z)) (emp-rot P Z Rest)
E-step {Ls} V (merge x A B Rest) =
  ≡-trans (cong (λ D → 2 * suc (suc r) + 2 * F0 + D) len0)
    (≡-trans (ar-merge r F0 (length A) (length B) (length (concat Rest)))
      (sym (cong₂ (λ F D → 2 * suc r + 2 * F + D) faces len1)))
  where
    r : ℕ
    r = length Rest
    F0 : ℕ
    F0 = cycles (φS Ls) + emp Ls
    faces : cycles (φS ((B ++ A) ∷ Rest)) + emp ((B ++ A) ∷ Rest) ≡ F0 + 2
    faces = faces-contract {x} {A} {B} {Rest} (Valid.clos V) (Valid.uniq V)
    len0 : length (darts Ls) ≡ suc (length A) + suc (length B + length (concat Rest))
    len0 = ≡-trans (length-++ (x ∷ A)) (cong (suc (length A) +_) (cong suc (length-++ B)))
    len1 : length (darts ((B ++ A) ∷ Rest)) ≡ (length B + length A) + length (concat Rest)
    len1 = ≡-trans (length-++ (B ++ A)) (cong (_+ length (concat Rest)) (length-++ B))

E-contracts : ∀ {Ls Ms} → Contracts Ls Ms → Valid Ls → E Ls ≡ E Ms
E-contracts ε V = refl
E-contracts (s ◅ ss) V = ≡-trans (E-step V s) (E-contracts ss (valid-step s V))

-- Euler's formula transfers backwards along a contraction certificate: the genus and the component count are kept.
euler-contracts : ∀ {Ls Ms γ c} → Contracts Ls Ms → Valid Ls → Euler Ms γ c → Euler Ls γ c
euler-contracts {γ = γ} cs V e = ≡-trans (cong (_+ 4 * γ) (E-contracts cs V)) e
