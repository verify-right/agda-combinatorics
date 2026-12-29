{-# OPTIONS --safe --without-K #-}

-- The universal property of the free group on reduced words
-- (`Combinatorics.FreeWord`): a map of letters `f` with f (flip a) = (f a)⁻¹
-- extends to a homomorphism `eval` on words, and `eval` identifies words that
-- reduce to the same normal form.  An identity that holds between two words in
-- the free group therefore holds for the corresponding values in every group.

open import Algebra using (Group)
open import Data.List using (List; []; _∷_; _++_)
open import Level using (Level)
open import Relation.Binary using (DecidableEquality)
import Relation.Binary.PropositionalEquality as ≡
open ≡ using (_≡_)
open import Relation.Nullary using (Dec; yes; no)

module Combinatorics.FreeEval {L : Set} (_≟_ : DecidableEquality L) (flip : L → L)
         (flip-flip : ∀ a → flip (flip a) ≡ a)
         {c ℓ} (G : Group c ℓ)
         (f : L → Group.Carrier G) (hf : ∀ a → Group._≈_ G (f (flip a)) (Group._⁻¹ G (f a))) where

open import Combinatorics.FreeWord
open Words _≟_ flip flip-flip
open Group G renaming (Carrier to G₀; _∙_ to _*_; _⁻¹ to inv)
open import Algebra.Properties.Group G using (⁻¹-anti-homo-∙; ε⁻¹≈ε)
import Relation.Binary.Reasoning.Setoid setoid as R

eval : List L → G₀
eval [] = ε
eval (a ∷ l) = f a * eval l

eval-cong : ∀ {l m} → l ≡ m → eval l ≈ eval m
eval-cong ≡.refl = refl

eval-++ : ∀ l m → eval (l ++ m) ≈ eval l * eval m
eval-++ [] m = sym (identityˡ _)
eval-++ (a ∷ l) m = trans (∙-congˡ (eval-++ l m)) (sym (assoc _ _ _))

private
  cancel-f : ∀ a l → f a * (inv (f a) * l) ≈ l
  cancel-f a l = trans (sym (assoc _ _ _)) (trans (∙-congʳ (inverseʳ (f a))) (identityˡ l))

  eval-pushD : ∀ a b l (d : Dec (b ≡ flip a)) → eval (pushD a b l d) ≈ f a * eval (b ∷ l)
  eval-pushD a b l (yes p) = sym (trans (∙-congˡ (∙-congʳ (trans (reflexive (≡.cong f p)) (hf a)))) (cancel-f a (eval l)))
  eval-pushD a b l (no _) = refl

eval-push : ∀ a l → eval (push a l) ≈ f a * eval l
eval-push a [] = refl
eval-push a (b ∷ l) = eval-pushD a b l (b ≟ flip a)

eval-mulL : ∀ g h → eval (mulL g h) ≈ eval g * eval h
eval-mulL [] h = sym (identityˡ _)
eval-mulL (a ∷ g) h = trans (eval-push a (mulL g h)) (trans (∙-congˡ (eval-mulL g h)) (sym (assoc _ _ _)))

eval-invL : ∀ g → eval (invL g) ≈ inv (eval g)
eval-invL [] = sym ε⁻¹≈ε
eval-invL (a ∷ g) = begin
  eval (invL (a ∷ g))               ≈⟨ eval-cong (invL-cons a g) ⟩
  eval (invL g ++ flip a ∷ [])      ≈⟨ eval-++ (invL g) (flip a ∷ []) ⟩
  eval (invL g) * (f (flip a) * ε)  ≈⟨ ∙-cong (eval-invL g) (trans (identityʳ _) (hf a)) ⟩
  inv (eval g) * inv (f a)          ≈⟨ sym (⁻¹-anti-homo-∙ (f a) (eval g)) ⟩
  inv (f a * eval g)                ∎
  where open R

