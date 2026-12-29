{-# OPTIONS --safe --without-K #-}
-- Short-cutting a point commutes with a composition when one factor fixes the point.
--
-- For π = f ∘ g and a point x:
--   * `sc-cong`: `sc` respects pointwise equality of permutations;
--   * `sc-comp-right`: if g is injective and g x = x, then sc (f ∘ g) x = sc f x ∘ g;
--   * `sc-comp-left`: if f is injective and f x = x, then sc (f ∘ g) x = f ∘ sc g x.
-- For a product of two permutations with disjoint supports, x is cut out of the factor that moves it.
module Combinatorics.ShortcutCompose where

open import Data.Nat.Base using (ℕ)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Fin.Base using (Fin)
open import Function.Definitions using (Injective)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong)
open import Combinatorics.Shortcut

private variable n : ℕ

sc-cong : {f g : Fin n → Fin n} → (∀ y → f y ≡ g y) → ∀ x y → sc f x y ≡ sc g x y
sc-cong {f = f} {g} h x y with classify f x y
... | self p = trans (sc-self f x y p) (sym (sc-self g x y p))
... | hit ne p = trans (sc-hit f x y ne p) (trans (h x) (sym (sc-hit g x y ne (trans (sym (h y)) p))))
... | miss ne p = trans (sc-miss f x y ne p) (trans (h y) (sym (sc-miss g x y ne (λ q → p (trans (h y) q)))))

sc-comp-right : (f g : Fin n → Fin n) → Injective _≡_ _≡_ g → ∀ x → g x ≡ x → ∀ z →
  sc (λ y → f (g y)) x z ≡ sc f x (g z)
sc-comp-right f g inj x gx z with classify (λ y → f (g y)) x z
... | self p = trans (sc-self _ x z p) (sym (sc-self f x (g z) (trans (cong g p) gx)))
... | hit ne p = trans (sc-hit _ x z ne p)
    (trans (cong f gx) (sym (sc-hit f x (g z) (λ q → ne (inj (trans q (sym gx)))) p)))
... | miss ne p = trans (sc-miss _ x z ne p)
    (sym (sc-miss f x (g z) (λ q → ne (inj (trans q (sym gx)))) p))

sc-comp-left : (f g : Fin n → Fin n) → Injective _≡_ _≡_ f → ∀ x → f x ≡ x → ∀ z →
  sc (λ y → f (g y)) x z ≡ f (sc g x z)
sc-comp-left f g inj x fx z with classify (λ y → f (g y)) x z
... | self p = trans (sc-self _ x z p) (sym (trans (cong f (sc-self g x z p)) fx))
... | hit ne p = trans (sc-hit _ x z ne p)
    (sym (cong f (sc-hit g x z ne (inj (trans p (sym fx))))))
... | miss ne p = trans (sc-miss _ x z ne p)
    (sym (cong f (sc-miss g x z ne (λ q → p (trans (cong f q) fx)))))
