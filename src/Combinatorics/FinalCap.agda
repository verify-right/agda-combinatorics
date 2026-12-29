{-# OPTIONS --safe --without-K #-}

-- The last label of an ordered product is the inverse cap.
--
-- Labels are `Maybe (Fin m)`.  `J s` is `s` tagged by `just`, followed by one
-- `nothing`.  `nothing` is sent to `O⁻¹` and `just i` to the vertex value `r i`.
-- A product over `J s` is a product `R` over `s` followed by one conjugate of `O⁻¹`:
--     R · (h · O⁻¹ · h⁻¹) ≈ z.

open import Algebra using (Group)
open import Data.Fin.Base using (Fin)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Nat.Base using (ℕ)

module Combinatorics.FinalCap where

open import Data.List.Base using (List; []; _∷_; _++_; map)
open import Data.Product.Base using (Σ; _×_; _,_)
open import Combinatorics.CappedAssembly using (Prod; nilP; consP; conj-ε-left)
open import Combinatorics.Quasimorphism using (conj)

module _ {m : ℕ} {c ℓ} (G : Group c ℓ) (r : Fin m → Group.Carrier G) (O : Group.Carrier G) where
  open Group G renaming (Carrier to G₀; _∙_ to _*_; _⁻¹ to inv)
  open import Relation.Binary.Reasoning.Setoid setoid

  r′ : Maybe (Fin m) → G₀
  r′ (just i) = r i
  r′ nothing = inv O

  -- vertex labels, then the cap
  J : List (Fin m) → List (Maybe (Fin m))
  J s = map just s ++ nothing ∷ []

  -- drop the final conjugate of `O⁻¹`
  suffix : ∀ {s z} → Prod G r′ (J s) z →
           Σ G₀ (λ R → Σ G₀ (λ h → Prod G r s R × (R * (h * (inv O * inv h)) ≈ z)))
  suffix {[]} (consP {y = y} {w = w} a yr (nilP wε) p) =
    ε , a , nilP refl , eq
    where
    eq : ε * (a * (inv O * inv a)) ≈ _
    eq = begin
      ε * (a * (inv O * inv a))   ≈⟨ identityˡ _ ⟩
      a * (inv O * inv a)         ≈⟨ sym (assoc _ _ _) ⟩
      (a * inv O) * inv a         ≈⟨ ∙-congʳ (∙-congˡ (sym yr)) ⟩
      (a * y) * inv a             ≈⟨ sym (identityʳ _) ⟩
      ((a * y) * inv a) * ε       ≈⟨ ∙-congˡ (sym wε) ⟩
      conj G a y * w              ≈⟨ sym p ⟩
      _ ∎
  suffix {i ∷ s} (consP {y = y} {w = w} a yr tail p) with suffix tail
  ... | R , h , PR , RX =
    conj G a y * R , h , consP a yr PR refl , eq
    where
    X = h * (inv O * inv h)
    eq : (conj G a y * R) * X ≈ _
    eq = begin
      (conj G a y * R) * X ≈⟨ assoc _ _ _ ⟩
      conj G a y * (R * X) ≈⟨ ∙-congˡ RX ⟩
      conj G a y * w       ≈⟨ sym p ⟩
      _ ∎

  -- `conj ε` is not needed by `suffix`; it is the conjugator of a singleton origin word
  singleton : ∀ {i z y} → y ≈ r′ i → z ≈ y → Prod G r′ (i ∷ []) z
  singleton {i} yr zy =
    consP ε yr (nilP refl)
      (trans zy (sym (trans (identityʳ _) (conj-ε-left G _))))
