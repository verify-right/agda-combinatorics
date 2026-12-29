{-# OPTIONS --safe --without-K #-}

-- Removing two crossing chords costs one commutator.
--
-- In a closed one-vertex map the word around the vertex contains two crossing
-- pairs of letters  x A y B x⁻¹ C y⁻¹ D  (A, B, C, D are the products of the
-- letters in the four segments).  In every group
--
--   x A y B x⁻¹ C y⁻¹ D  =  (C B A D) · [a, b]
--
-- with a = (AD)⁻¹ (x⁻¹CB)⁻¹ (AD) and b = (AD)⁻¹ (A y B) (AD): the two letters
-- disappear, the segments are reordered, and one commutator is paid.  The
-- identity is proved in the free group on six generators by computing
-- reduced words, and transported to G by `Combinatorics.FreeEval`.
-- It is the algebraic step of the classification of one-face surfaces
-- (Massey, Algebraic Topology: An Introduction, Ch. 1; Stillwell, Classical
-- Topology and Combinatorial Group Theory, §1.3).

module Combinatorics.CrossingReduction where

open import Algebra using (Group)
open import Data.Bool.Base using (Bool; true; false; not)
open import Data.Bool.Properties using (not-involutive) renaming (_≟_ to _≟B_)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Fin.Properties using () renaming (_≟_ to _≟F_)
open import Data.List using (List; []; _∷_; _++_)
open import Data.Product.Base using (_×_; _,_; ∃₂)
import Data.Product.Properties as ΣP
import Relation.Binary.PropositionalEquality as ≡
open import Relation.Binary using (DecidableEquality)
open import Combinatorics.Quasimorphism using (comm; conj)

private
  L : Set
  L = Fin 6 × Bool

  _≟L_ : DecidableEquality L
  _≟L_ = ΣP.≡-dec _≟F_ _≟B_

  flipL : L → L
  flipL (i , b) = i , not b

  flipL-flip : ∀ a → flipL (flipL a) ≡.≡ a
  flipL-flip (i , b) = ≡.cong (i ,_) (not-involutive b)

  open import Combinatorics.FreeWord
  open Words _≟L_ flipL flipL-flip using (mulL; invL)

module _ {c ℓ} (G : Group c ℓ) where
  open Group G renaming (Carrier to G₀; _∙_ to _*_; _⁻¹ to inv)
  open import Algebra.Properties.Group G using (⁻¹-involutive)

  private
    -- values of the six generators
    module Eval (x y A B C D : G₀) where
      val : Fin 6 → G₀
      val zero = x
      val (suc zero) = y
      val (suc (suc zero)) = A
      val (suc (suc (suc zero))) = B
      val (suc (suc (suc (suc zero)))) = C
      val (suc (suc (suc (suc (suc zero))))) = D

      f : L → G₀
      f (i , true) = val i
      f (i , false) = inv (val i)

      hf : ∀ a → f (flipL a) ≈ inv (f a)
      hf (i , true) = refl
      hf (i , false) = sym (⁻¹-involutive (val i))

      open import Combinatorics.FreeEval _≟L_ flipL flipL-flip G f hf public

    lx ly lA lB lC lD : L
    lx = zero , true
    ly = suc zero , true
    lA = suc (suc zero) , true
    lB = suc (suc (suc zero)) , true
    lC = suc (suc (suc (suc zero))) , true
    lD = suc (suc (suc (suc (suc zero)))) , true

    inv′ : L → L
    inv′ = flipL

    -- x lA y lB x⁻¹ lC y⁻¹ lD
    lhs : List L
    lhs = lx ∷ lA ∷ ly ∷ lB ∷ inv′ lx ∷ lC ∷ inv′ ly ∷ lD ∷ []

    seg : List L
    seg = lA ∷ lD ∷ []

    -- a = (AD)⁻¹ (x⁻¹CB)⁻¹ (AD),  b = (AD)⁻¹ (lA y lB) (AD)
    wa wb : List L
    wa = invL seg ++ invL (inv′ lx ∷ lC ∷ lB ∷ []) ++ seg
    wb = invL seg ++ (lA ∷ ly ∷ lB ∷ []) ++ seg

    wc : List L
    wc = wa ++ wb ++ invL wa ++ invL wb

    rhs : List L
    rhs = (lC ∷ lB ∷ lA ∷ lD ∷ []) ++ wc

    free-identity : mulL lhs [] ≡.≡ mulL rhs []
    free-identity = ≡.refl

  crossing-reduction : ∀ x y A B C D → ∃₂ λ a b →
    let open Eval x y A B C D in
    eval lhs ≈ eval (lC ∷ lB ∷ lA ∷ lD ∷ []) * comm G a b
  crossing-reduction x y A B C D = eval wa , eval wb , proof
    where
    open Eval x y A B C D
    import Relation.Binary.Reasoning.Setoid setoid as R
    open R

    open import Algebra.Properties.Group G using (⁻¹-anti-homo-∙)

    wc≈ : eval wc ≈ comm G (eval wa) (eval wb)
    wc≈ = begin
      eval wc ≈⟨ eval-++ wa (wb ++ invL wa ++ invL wb) ⟩
      eval wa * eval (wb ++ invL wa ++ invL wb)
        ≈⟨ ∙-congˡ (trans (eval-++ wb (invL wa ++ invL wb)) (∙-congˡ (eval-++ (invL wa) (invL wb)))) ⟩
      eval wa * (eval wb * (eval (invL wa) * eval (invL wb)))
        ≈⟨ ∙-congˡ (∙-congˡ (∙-cong (eval-invL wa) (eval-invL wb))) ⟩
      eval wa * (eval wb * (inv (eval wa) * inv (eval wb)))
        ≈⟨ sym (assoc _ _ _) ⟩
      (eval wa * eval wb) * (inv (eval wa) * inv (eval wb))
        ≈⟨ sym (assoc _ _ _) ⟩
      ((eval wa * eval wb) * inv (eval wa)) * inv (eval wb) ∎

    proof : eval lhs ≈ eval (lC ∷ lB ∷ lA ∷ lD ∷ []) * comm G (eval wa) (eval wb)
    proof = begin
      eval lhs                 ≈⟨ sym (identityʳ _) ⟩
      eval lhs * ε             ≈⟨ sym (eval-mulL lhs []) ⟩
      eval (mulL lhs [])       ≈⟨ eval-cong free-identity ⟩
      eval (mulL rhs [])       ≈⟨ eval-mulL rhs [] ⟩
      eval rhs * ε             ≈⟨ identityʳ _ ⟩
      eval rhs                 ≈⟨ eval-++ (lC ∷ lB ∷ lA ∷ lD ∷ []) wc ⟩
      eval (lC ∷ lB ∷ lA ∷ lD ∷ []) * eval wc ≈⟨ ∙-congˡ wc≈ ⟩
      eval (lC ∷ lB ∷ lA ∷ lD ∷ []) * comm G (eval wa) (eval wb) ∎
