{-# OPTIONS --safe --without-K #-}
-- Euler's formula for a system of disjoint matched words (the end of a contraction certificate).
--
-- Let Ls be a list of words of pairwise distinct darts, each closed under the partner fl.  Each word w carries a
-- trace `Reduces n w` (`Combinatorics.MatchedReduction.matched-reduces`), and `Traced Ls γ` records the traces with
-- total γ = Σ n.  The face permutation of the system is the product of the face permutations φ_w of the words,
-- which have disjoint supports, so `Combinatorics.DisjointCycles.cycles-disjoint` gives
--     cycles (φS (w ∷ Ws)) + N = cycles φ_w + cycles (φS Ws).
-- With `Combinatorics.WordEuler.faces-trace` for each word (2 cycles φ_w + |w| + 4 n = 2 N + ε w, ε w = 0 or 2) this
-- yields, by induction on Ls,
--     2 cycles (φS Ls) + |darts| + 4 γ = 2 N + Σ ε w                              (`cycles-traced`)
-- and, since ε w + 2 [w empty] = 2, Euler's formula with one component per word (`euler-traced`):
--     Euler Ls γ (length Ls).
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)

module Combinatorics.CappedLoops {N : ℕ} (fl : Fin N → Fin N) (fl-inv : ∀ d → fl (fl d) ≡ d)
  (fl-free : ∀ d → fl d ≢ d) where

open import Data.Nat.Base using (suc; _+_; _*_)
import Data.Nat.Properties as ℕP
open import Data.Nat.Tactic.RingSolver using (solve-∀)
open import Data.Fin.Properties using (_≟_)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List.Base using (List; []; _∷_; _++_; concat; length)
open import Data.List.Properties using (length-++)
open import Data.List.Membership.Propositional using (_∈_; _∉_)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ˡ; ∈-++⁺ʳ; ∈-++⁻)
open import Data.List.Membership.DecPropositional (_≟_ {N}) using (_∈?_)
open import Data.List.Relation.Unary.Unique.Propositional using (Unique)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (inj₁; inj₂)
open import Function.Base using (_∘_)
open import Function.Definitions using (Injective)
open import Relation.Binary.PropositionalEquality using (refl; sym; cong; cong₂; subst) renaming (trans to ≡-trans)
open import Relation.Nullary using (yes; no)
open import Combinatorics.OrbitCount using (module Count)
open Count using (cycles)
open import Combinatorics.ShortcutCycles using (cycles-cong)
open import Combinatorics.DisjointCycles using (cycles-disjoint)
open import Combinatorics.WordCycles {N} using (cycles-id)
open import Combinatorics.WordRotation {Fin N} _≟_ using (nxt; nxt-miss; nxt-inj; nxt-∈′)
open import Combinatorics.WordKit {N} using (uniq-++)
open import Combinatorics.MatchedReduction {Fin N} _≟_ fl fl-inv fl-free using (Closed; module Closed; Reduces; matched-reduces)
open import Combinatorics.WordFaces fl fl-inv fl-free using (alp; alp-in; alp-out; alp-inv)
open import Combinatorics.WordCross fl fl-inv fl-free using (φ)
open import Combinatorics.WordEuler fl fl-inv fl-free using (ε; faces-trace)
open import Combinatorics.CappedPerm {N} using (Sys; σS; σS-miss; σS-inj)
open import Combinatorics.CappedSystem fl fl-inv fl-free using (Euler; φS; emp; darts)

-- words with traces; the total is the genus
data Traced : Sys → ℕ → Set where
  nil  : Traced [] 0
  cons : ∀ {L Ls n m} → Reduces n L → Closed L → Traced Ls m → Traced (L ∷ Ls) (n + m)

-- every closed word has a trace
traced-all : ∀ {Ls} → All Closed Ls → Σ ℕ (Traced Ls)
traced-all [] = 0 , nil
traced-all (c ∷ cs) with matched-reduces _ c | traced-all cs
... | n , r | m , t = n + m , cons r c t

-- Σ ε
εS : Sys → ℕ
εS [] = 0
εS (L ∷ Ls) = ε L + εS Ls

private
  ar-nil : ∀ a e → (0 + a) + 2 * suc e ≡ (a + 2 * e) + 2
  ar-nil = solve-∀
  ar-cons : ∀ a e → (2 + a) + 2 * e ≡ (a + 2 * e) + 2
  ar-cons = solve-∀
  ar-len : ∀ l → 2 * l + 2 ≡ 2 * suc l
  ar-len = solve-∀

ε-emp : ∀ Ls → εS Ls + 2 * emp Ls ≡ 2 * length Ls
ε-emp [] = refl
ε-emp ([] ∷ Ls) = ≡-trans (ar-nil (εS Ls) (emp Ls)) (≡-trans (cong (_+ 2) (ε-emp Ls)) (ar-len (length Ls)))
ε-emp ((_ ∷ _) ∷ Ls) = ≡-trans (ar-cons (εS Ls) (emp Ls)) (≡-trans (cong (_+ 2) (ε-emp Ls)) (ar-len (length Ls)))

------------------------------------------------------------------------
-- Closure and the vertex permutation

traced-clos : ∀ {Ls γ} → Traced Ls γ → ∀ {d} → d ∈ concat Ls → fl d ∈ concat Ls
traced-clos nil ()
traced-clos (cons {L} _ cL t) {d} h with ∈-++⁻ L h
... | inj₁ hL = ∈-++⁺ˡ (Closed.clos cL hL)
... | inj₂ hR = ∈-++⁺ʳ L (traced-clos t hR)

σS-∈ : ∀ Ls → Unique (concat Ls) → ∀ {z} → z ∈ concat Ls → σS Ls z ∈ concat Ls
σS-∈ [] _ ()
σS-∈ (M ∷ Ms) u {z} h with uniq-++ M (concat Ms) u
... | uM , uMs , dj with ∈-++⁻ M h
...   | inj₁ hM = ∈-++⁺ˡ (subst (λ t → nxt M t ∈ M) (sym (σS-miss Ms z (λ hR → dj hM hR))) (nxt-∈′ M z uM hM))
...   | inj₂ hR = ∈-++⁺ʳ M (subst (_∈ concat Ms) (sym (nxt-miss M _ (λ hM → dj hM (σS-∈ Ms uMs hR)))) (σS-∈ Ms uMs hR))

-- alp of a closed word is an involution
alp-inj : ∀ {w} → Closed w → ∀ {a b} → alp w a ≡ alp w b → a ≡ b
alp-inj {w} cw {a} {b} e = ≡-trans (sym (alp-inv cw a)) (≡-trans (cong (alp w) e) (alp-inv cw b))

φ-inj : ∀ {w} → Closed w → Injective _≡_ _≡_ (φ w)
φ-inj cw e = nxt-inj _ (Closed.uniq cw) (alp-inj cw e)

-- outside a word its face permutation is the identity
φ-miss : ∀ {w z} → z ∉ w → φ w z ≡ z
φ-miss {w} {z} n = ≡-trans (cong (alp w) (nxt-miss w z n)) (alp-out n)

module Product {L : List (Fin N)} {Ls : Sys} (cL : Closed L) (cD : Closed (concat Ls)) (σ-in : ∀ {z} → z ∈ concat Ls → σS Ls z ∈ concat Ls)
  (dj : ∀ {z} → z ∈ L → z ∈ concat Ls → ⊥) where
  D : List (Fin N)
  D = concat Ls

  -- the face permutation of the product system
  φ-prod : ∀ z → φS (L ∷ Ls) z ≡ φ L (φS Ls z)
  φ-prod z with z ∈? L
  ... | yes hL = ≡-trans (cong (alp (L ++ D)) (cong (nxt L) (σS-miss Ls z (λ h → dj hL h))))
                   (≡-trans (alp-in (∈-++⁺ˡ (nxt-∈′ L z (Closed.uniq cL) hL)))
                     (≡-trans (sym (alp-in (nxt-∈′ L z (Closed.uniq cL) hL)))
                       (cong (φ L) (sym (≡-trans (cong (alp D) (σS-miss Ls z (λ h → dj hL h))) (alp-out (λ h → dj hL h)))))))
  ... | no nL with z ∈? D
  ...   | yes hD = ≡-trans (cong (alp (L ++ D)) (nxt-miss L _ (λ h → dj h (σ-in hD))))
                    (≡-trans (alp-in (∈-++⁺ʳ L (σ-in hD)))
                      (sym (≡-trans (cong (φ L) (alp-in (σ-in hD)))
                             (φ-miss {L} (λ h → dj h (Closed.clos cD (σ-in hD)))))))
  ...   | no nD = ≡-trans (cong (alp (L ++ D)) (≡-trans (cong (nxt L) σz) (nxt-miss L z nL)))
                    (≡-trans (alp-out nLD)
                      (sym (≡-trans (cong (φ L) (≡-trans (cong (alp D) σz) (alp-out nD))) (φ-miss nL))))
    where
      σz : σS Ls z ≡ z
      σz = σS-miss Ls z nD
      nLD : z ∉ L ++ D
      nLD h with ∈-++⁻ L h
      ... | inj₁ q = nL q
      ... | inj₂ q = nD q

  φ-ms : ∀ x → x ∉ D → φS Ls x ≡ x
  φ-ms x nD = ≡-trans (cong (alp D) (σS-miss Ls x nD)) (alp-out nD)

  gi : Injective _≡_ _≡_ (φS Ls)
  gi e = σS-inj Ls (Closed.uniq cD) (alp-inj cD e)

  cycles-prod : cycles (φS (L ∷ Ls)) + N ≡ cycles (φ L) + cycles (φS Ls)
  cycles-prod = ≡-trans (cong (_+ N) (cycles-cong φ-prod)) (cycles-disjoint (φ-inj cL) gi hf hg)
    where
      hf : ∀ x → (φ L x ≡ x → ⊥) → φS Ls x ≡ x
      hf x ne with x ∈? L
      ... | yes hL = φ-ms x (λ h → dj hL h)
      ... | no nL = ⊥-elim (ne (φ-miss nL))
      hg : ∀ x → (φS Ls x ≡ x → ⊥) → φ L x ≡ x
      hg x ne with x ∈? D
      ... | yes hD = φ-miss (λ h → dj h hD)
      ... | no nD = ⊥-elim (ne (φ-ms x nD))

private
  ar-step : ∀ t n F G l d a b e₁ e₂ → t + n ≡ F + G → 2 * F + l + 4 * a ≡ 2 * n + e₁ → 2 * G + d + 4 * b ≡ 2 * n + e₂ →
            2 * t + (l + d) + 4 * (a + b) ≡ 2 * n + (e₁ + e₂)
  ar-step t n F G l d a b e₁ e₂ tn h₁ h₂ = ℕP.+-cancelʳ-≡ (2 * n) _ _
    (≡-trans (lhs t n l d a b)
      (≡-trans (cong (λ s → 2 * s + (l + d) + 4 * (a + b)) tn)
        (≡-trans (mid F G l d a b)
          (≡-trans (cong₂ _+_ h₁ h₂) (rhs n e₁ e₂)))))
    where
      lhs : ∀ t n l d a b → (2 * t + (l + d) + 4 * (a + b)) + 2 * n ≡ 2 * (t + n) + (l + d) + 4 * (a + b)
      lhs = solve-∀
      mid : ∀ F G l d a b → 2 * (F + G) + (l + d) + 4 * (a + b) ≡ (2 * F + l + 4 * a) + (2 * G + d + 4 * b)
      mid = solve-∀
      rhs : ∀ n e₁ e₂ → (2 * n + e₁) + (2 * n + e₂) ≡ (2 * n + (e₁ + e₂)) + 2 * n
      rhs = solve-∀
  ar-nil₀ : ∀ n → 2 * n + 0 + 4 * 0 ≡ 2 * n + 0
  ar-nil₀ = solve-∀

cycles-traced : ∀ {Ls γ} → Traced Ls γ → Unique (concat Ls) →
                2 * cycles (φS Ls) + length (darts Ls) + 4 * γ ≡ 2 * N + εS Ls
cycles-traced nil _ = ≡-trans (cong (λ c → 2 * c + 0 + 4 * 0) (≡-trans (cycles-cong (λ z → alp-out {[]} {z} (λ ()))) cycles-id)) (ar-nil₀ N)
cycles-traced {L ∷ Ls} (cons {n = a} {m = b} r cL t) u with uniq-++ L (concat Ls) u
... | uL , uD , dj =
  ≡-trans (cong (λ l → 2 * cycles (φS (L ∷ Ls)) + l + 4 * (a + b)) (length-++ L {concat Ls}))
    (ar-step (cycles (φS (L ∷ Ls))) N (cycles (φ L)) (cycles (φS Ls)) (length L) (length (concat Ls)) a b (ε L) (εS Ls)
      cycles-prod (faces-trace r cL) (cycles-traced t uD))
  where open Product {L} {Ls} cL (record { uniq = uD ; clos = traced-clos t }) (σS-∈ Ls uD) dj

-- Euler's formula, one component per word
private
  ar-euler : ∀ n s e v c d g → s + 2 * e ≡ 2 * v → 2 * c + d + 4 * g ≡ 2 * n + s → 2 * v + 2 * (c + e) + d + 4 * g ≡ 2 * n + 4 * v
  ar-euler n s e v c d g h tr = ≡-trans (lhs v c e d g) (≡-trans (cong (2 * v + 2 * e +_) tr) (≡-trans (mid n v e s) (≡-trans (cong (λ q → 2 * v + 2 * n + q) h) (fin n v))))
    where
      lhs : ∀ v c e d g → 2 * v + 2 * (c + e) + d + 4 * g ≡ 2 * v + 2 * e + (2 * c + d + 4 * g)
      lhs = solve-∀
      mid : ∀ n v e s → 2 * v + 2 * e + (2 * n + s) ≡ 2 * v + 2 * n + (s + 2 * e)
      mid = solve-∀
      fin : ∀ n v → 2 * v + 2 * n + 2 * v ≡ 2 * n + 4 * v
      fin = solve-∀

euler-traced : ∀ {Ls γ} → Traced Ls γ → Unique (concat Ls) → Euler Ls γ (length Ls)
euler-traced {Ls} {γ} t u = ar-euler N (εS Ls) (emp Ls) (length Ls) (cycles (φS Ls)) (length (darts Ls)) γ (ε-emp Ls) (cycles-traced t u)
