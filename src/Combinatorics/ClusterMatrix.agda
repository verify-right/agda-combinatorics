{-# OPTIONS --safe --without-K #-}
-- The cluster matrix of a rotation system and its behaviour under edge deletion.
--
-- A clustering cl : Fin n → N assigns each dart its cluster (constant on vertices). The matrix counts the
-- darts x from cluster m whose opposite dart α x lies in cluster n:  e m n = #{x | cl x = m, cl (α x) = n}.
-- Padding d and e = α d (α' = tr d e ∘ α, so α' d = d, α' e = e) moves the two terms of {d, e} from the pair
-- (cl d, cl e) to the diagonal. For m ≠ n this gives  e m n = e' m n + cross m n,  where cross is nonzero only at
-- (cl d, cl e) and (cl e, cl d). Hence deleting an edge keeps every adjacency between different clusters when
-- another edge joins the same two clusters (`adj-preserved`), and loses at most the pairs (cl d, cl e),
-- (cl e, cl d) otherwise (`adj-lost`).
open import Data.Nat.Base using (ℕ)

module Combinatorics.ClusterMatrix (nN : ℕ) where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _+_; _*_; _<_; _≤_)
open import Data.Nat.Tactic.RingSolver using (solve-∀)
import Data.Nat.Properties as ℕP
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Fin.Base using (Fin)
import Data.Fin.Properties as FP
open import Data.Product.Base using (_×_; _,_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Function.Definitions using (Injective)
open import Relation.Nullary using (yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; cong; cong₂; sym; subst; subst₂)
open import Combinatorics.FinSum
open import Combinatorics.TranspositionCycles using (tr; tr-i; tr-j; tr-o)
open import Combinatorics.DartDeletion using (module FaceDelete)
open import Combinatorics.ClusterStage nN using (N; Mat)

-- Number of darts x with cl x = m and cl (α x) = n.
edgeMat : ∀ {n} → (Fin n → N) → (Fin n → Fin n) → Mat
edgeMat {n} cl α m k = Σ n (λ x → δ (cl x) m * δ (cl (α x)) k)

-- Two sums that agree outside {d, e} differ by the exchange of the values at d and e.
Σ-two : ∀ {n} (f g : Fin n → ℕ) (d e : Fin n) → (d ≡ e → ⊥) →
        (∀ x → (x ≡ d → ⊥) → (x ≡ e → ⊥) → f x ≡ g x) →
        Σ n f + g d + g e ≡ Σ n g + f d + f e
Σ-two {n} f g d e de agree = trans (sym (sum3 f (g d) (g e))) (trans (Σ-cong pt) (sum3 g (f d) (f e)))
  where
    sum3 : (h : Fin n → ℕ) (a b : ℕ) → Σ n (λ x → h x + δ x d * a + δ x e * b) ≡ Σ n h + a + b
    sum3 h a b = trans (Σ-+ (λ x → h x + δ x d * a) (λ x → δ x e * b))
      (cong₂ _+_ (trans (Σ-+ h (λ x → δ x d * a)) (cong (Σ n h +_) (Σ-δ (λ _ → a) d))) (Σ-δ (λ _ → b) e))
    r1 : ∀ a b p q → a + 1 * b + 0 * p ≡ b + 1 * a + 0 * q
    r1 = solve-∀
    r2 : ∀ a b p q → a + 0 * p + 1 * b ≡ b + 0 * q + 1 * a
    r2 = solve-∀
    r3 : ∀ a p q p' q' → a + 0 * p + 0 * q ≡ a + 0 * p' + 0 * q'
    r3 = solve-∀
    pt : ∀ x → f x + δ x d * g d + δ x e * g e ≡ g x + δ x d * f d + δ x e * f e
    pt x with x FP.≟ d
    ... | yes px rewrite px | δ-≡ {x = d} {y = d} refl | δ-≢ {x = d} {y = e} de = r1 (f d) (g d) (g e) (f e)
    ... | no nd with x FP.≟ e
    ... | yes px rewrite px | δ-≢ {x = e} {y = d} (λ q → de (sym q)) | δ-≡ {x = e} {y = e} refl = r2 (f e) (g e) (g d) (f d)
    ... | no ne rewrite δ-≢ {x = x} {y = d} nd | δ-≢ {x = x} {y = e} ne | agree x nd ne = r3 (g x) (g d) (g e) (f d) (f e)

-- A product of two indicators is 1 on its support and 0 elsewhere.
term-cases : (a b m k : N) → (a ≡ m × b ≡ k) ⊎ (δ a m * δ b k ≡ 0)
term-cases a b m k with a FP.≟ m | b FP.≟ k
... | yes p | yes q = inj₁ (p , q)
... | yes p | no nq = inj₂ (trans (cong (δ a m *_) (δ-≢ nq)) (ℕP.*-zeroʳ (δ a m)))
... | no np | _     = inj₂ (cong (_* δ b k) (δ-≢ np))

δδ0 : (a m k : N) → (m ≡ k → ⊥) → δ a m * δ a k ≡ 0
δδ0 a m k mk with term-cases a a m k
... | inj₁ (p , q) = ⊥-elim (mk (trans (sym p) q))
... | inj₂ z = z

module Deletion {n} (cl : Fin n → N) (α : Fin n → Fin n) (inv : ∀ x → α (α x) ≡ x)
                (d e : Fin n) (de : d ≡ e → ⊥) (αd : α d ≡ e) where

  αe : α e ≡ d
  αe = trans (cong α (sym αd)) (inv d)

  α' : Fin n → Fin n
  α' y = tr d e (α y)

  a'd : α' d ≡ d
  a'd = trans (cong (tr d e) αd) (tr-j d e e (λ q → de (sym q)) refl)

  a'e : α' e ≡ e
  a'e = trans (cong (tr d e) αe) (tr-i d e d refl)

  a'o : ∀ x → (x ≡ d → ⊥) → (x ≡ e → ⊥) → α' x ≡ α x
  a'o x nd ne = tr-o d e (α x) (λ p → ne (trans (sym (inv x)) (trans (cong α p) αd)))
                                (λ p → nd (trans (sym (inv x)) (trans (cong α p) αe)))

  cross diag : N → N → ℕ
  cross m k = δ (cl d) m * δ (cl e) k + δ (cl e) m * δ (cl d) k
  diag m k = δ (cl d) m * δ (cl d) k + δ (cl e) m * δ (cl e) k

  -- Padding {d, e} exchanges the pairs (cl d, cl e), (cl e, cl d) for the diagonal pairs.
  edge-delete : ∀ m k → edgeMat cl α m k + diag m k ≡ edgeMat cl α' m k + cross m k
  edge-delete m k =
    trans (sym (ℕP.+-assoc (edgeMat cl α m k) _ _)) (trans clean (ℕP.+-assoc (edgeMat cl α' m k) _ _))
    where
      f g : Fin n → ℕ
      f x = δ (cl x) m * δ (cl (α x)) k
      g x = δ (cl x) m * δ (cl (α' x)) k
      raw : Σ n f + g d + g e ≡ Σ n g + f d + f e
      raw = Σ-two f g d e de (λ x nd ne → cong (λ z → δ (cl x) m * δ (cl z) k) (sym (a'o x nd ne)))
      clean : Σ n f + δ (cl d) m * δ (cl d) k + δ (cl e) m * δ (cl e) k
            ≡ Σ n g + δ (cl d) m * δ (cl e) k + δ (cl e) m * δ (cl d) k
      clean = trans (sym (cong₂ _+_ (cong (Σ n f +_) (cong (λ z → δ (cl d) m * δ (cl z) k) a'd))
                                    (cong (λ z → δ (cl e) m * δ (cl z) k) a'e)))
                (trans raw (cong₂ _+_ (cong (Σ n g +_) (cong (λ z → δ (cl d) m * δ (cl z) k) αd))
                                      (cong (λ z → δ (cl e) m * δ (cl z) k) αe)))

  -- Off the diagonal the padded matrix differs only by `cross`.
  cross-split : ∀ m k → (m ≡ k → ⊥) → edgeMat cl α m k ≡ edgeMat cl α' m k + cross m k
  cross-split m k mk = trans (sym (ℕP.+-identityʳ _))
    (trans (cong (edgeMat cl α m k +_) (sym dz)) (edge-delete m k))
    where
      dz : diag m k ≡ 0
      dz = trans (cong₂ _+_ (δδ0 (cl d) m k mk) (δδ0 (cl e) m k mk)) refl

  cross-cases : ∀ m k → (cross m k ≡ 0) ⊎ ((cl d ≡ m × cl e ≡ k) ⊎ (cl e ≡ m × cl d ≡ k))
  cross-cases m k with term-cases (cl d) (cl e) m k | term-cases (cl e) (cl d) m k
  ... | inj₁ p | _ = inj₂ (inj₁ p)
  ... | inj₂ _ | inj₁ q = inj₂ (inj₂ q)
  ... | inj₂ z | inj₂ w = inj₁ (trans (cong₂ _+_ z w) refl)

  -- Deleting {d, e} keeps every adjacency between different clusters if another edge joins cl d and cl e.
  adj-preserved : 0 < edgeMat cl α' (cl d) (cl e) → 0 < edgeMat cl α' (cl e) (cl d) →
                  ∀ m k → (m ≡ k → ⊥) → 0 < edgeMat cl α m k → 0 < edgeMat cl α' m k
  adj-preserved h1 h2 m k mk pos with cross-cases m k
  ... | inj₁ z = subst (0 <_) (trans (cross-split m k mk) (trans (cong (edgeMat cl α' m k +_) z) (ℕP.+-identityʳ _))) pos
  ... | inj₂ (inj₁ (p , q)) = subst₂ (λ a b → 0 < edgeMat cl α' a b) p q h1
  ... | inj₂ (inj₂ (p , q)) = subst₂ (λ a b → 0 < edgeMat cl α' a b) p q h2

  -- Otherwise only the pairs (cl d, cl e) and (cl e, cl d) can lose their adjacency.
  adj-lost : ∀ m k → (m ≡ k → ⊥) → 0 < edgeMat cl α m k → edgeMat cl α' m k ≡ 0 →
             (cl d ≡ m × cl e ≡ k) ⊎ (cl e ≡ m × cl d ≡ k)
  adj-lost m k mk pos z with cross-cases m k
  ... | inj₂ r = r
  ... | inj₁ c0 = ⊥-elim (ℕP.<-irrefl refl (subst (0 <_) (trans (cross-split m k mk) (trans (cong₂ _+_ z c0) refl)) pos))
