{-# OPTIONS --safe --without-K #-}

-- Reassembly of a boundary word from vertex words (group algebra only).
--
-- Suppose a boundary value O satisfies  R · (h · O⁻¹ · h⁻¹) = H, where R is a product of
-- conjugates of vertex values (one factor per listed index, `Prod`) and H is a product of γ
-- commutators (`Handles`).  Then O is a product of such conjugates followed by γ commutators:
-- `Decomposes`.  Indeed O = K Z with K = h⁻¹H⁻¹h (γ handles) and Z = h⁻¹Rh (a `Prod`), and
-- K Z = (K Z K⁻¹) K moves the handles to the right.
--
-- This is the group-theoretic last step of "Euler genus implies Genus" for a capped
-- multi-vertex rotation system; the word and Euler bookkeeping live elsewhere.

module Combinatorics.CappedAssembly where

open import Algebra using (Group)
open import Data.List.Base using (List; []; _∷_)
open import Data.Nat.Base using (ℕ; suc)
open import Level using (_⊔_)
open import Combinatorics.Quasimorphism using (comm; conj; Handles; module Handles; Decomposes; module Decomposes)

module _ {c ℓ} (G : Group c ℓ) where
  open Group G renaming (Carrier to G₀; _∙_ to _*_; _⁻¹ to inv)
  open import Algebra.Properties.Group G using (⁻¹-involutive; ⁻¹-anti-homo-∙; ε⁻¹≈ε)
  open import Relation.Binary.Reasoning.Setoid setoid

  ----------------------------------------------------------------------
  -- conjugation is an automorphism

  cancel-mid : ∀ p a q → (p * inv a) * (a * q) ≈ p * q
  cancel-mid p a q = begin
    (p * inv a) * (a * q) ≈⟨ assoc _ _ _ ⟩
    p * (inv a * (a * q)) ≈⟨ ∙-congˡ (sym (assoc _ _ _)) ⟩
    p * ((inv a * a) * q) ≈⟨ ∙-congˡ (∙-congʳ (inverseˡ _)) ⟩
    p * (ε * q)           ≈⟨ ∙-congˡ (identityˡ _) ⟩
    p * q ∎

  conj-cong : ∀ {a a' x x'} → a ≈ a' → x ≈ x' → conj G a x ≈ conj G a' x'
  conj-cong pa px = ∙-cong (∙-cong pa px) (⁻¹-cong pa)

  conj-∙ : ∀ a x y → conj G a (x * y) ≈ conj G a x * conj G a y
  conj-∙ a x y = begin
    (a * (x * y)) * inv a             ≈⟨ ∙-congʳ (sym (assoc _ _ _)) ⟩
    ((a * x) * y) * inv a             ≈⟨ assoc _ _ _ ⟩
    (a * x) * (y * inv a)             ≈⟨ sym (cancel-mid (a * x) a (y * inv a)) ⟩
    ((a * x) * inv a) * (a * (y * inv a)) ≈⟨ ∙-congˡ (sym (assoc _ _ _)) ⟩
    conj G a x * conj G a y ∎

  conj-ε : ∀ a → conj G a ε ≈ ε
  conj-ε a = begin
    (a * ε) * inv a ≈⟨ ∙-congʳ (identityʳ _) ⟩
    a * inv a       ≈⟨ inverseʳ _ ⟩
    ε ∎

  conj-inv : ∀ a x → conj G a (inv x) ≈ inv (conj G a x)
  conj-inv a x = sym (begin
    inv ((a * x) * inv a)      ≈⟨ ⁻¹-anti-homo-∙ _ _ ⟩
    inv (inv a) * inv (a * x)  ≈⟨ ∙-cong (⁻¹-involutive a) (⁻¹-anti-homo-∙ _ _) ⟩
    a * (inv x * inv a)        ≈⟨ sym (assoc _ _ _) ⟩
    (a * inv x) * inv a ∎)

  conj-conj : ∀ a b y → conj G a (conj G b y) ≈ conj G (a * b) y
  conj-conj a b y = begin
    (a * ((b * y) * inv b)) * inv a   ≈⟨ ∙-congʳ (sym (assoc _ _ _)) ⟩
    ((a * (b * y)) * inv b) * inv a   ≈⟨ ∙-congʳ (∙-congʳ (sym (assoc _ _ _))) ⟩
    (((a * b) * y) * inv b) * inv a   ≈⟨ assoc _ _ _ ⟩
    ((a * b) * y) * (inv b * inv a)   ≈⟨ ∙-congˡ (sym (⁻¹-anti-homo-∙ a b)) ⟩
    conj G (a * b) y ∎

  conj-ε-left : ∀ y → conj G ε y ≈ y
  conj-ε-left y = begin
    (ε * y) * inv ε ≈⟨ ∙-cong (identityˡ _) ε⁻¹≈ε ⟩
    y * ε           ≈⟨ identityʳ _ ⟩
    y ∎

  conj-comm : ∀ a b d → conj G a (comm G b d) ≈ comm G (conj G a b) (conj G a d)
  conj-comm a b d = begin
    conj G a (conj G b d * inv d)           ≈⟨ conj-∙ a _ _ ⟩
    conj G a (conj G b d) * conj G a (inv d) ≈⟨ ∙-cong lhs (conj-inv a d) ⟩
    conj G (conj G a b) (conj G a d) * inv (conj G a d) ∎
    where
    lhs : conj G a (conj G b d) ≈ conj G (conj G a b) (conj G a d)
    lhs = begin
      conj G a (conj G b d)
        ≈⟨ conj-∙ a _ _ ⟩
      conj G a (b * d) * conj G a (inv b)
        ≈⟨ ∙-congʳ (conj-∙ a b d) ⟩
      (conj G a b * conj G a d) * conj G a (inv b)
        ≈⟨ ∙-congˡ (conj-inv a b) ⟩
      (conj G a b * conj G a d) * inv (conj G a b) ∎

  inv-comm : ∀ a b → inv (comm G a b) ≈ comm G b a
  inv-comm a b = begin
    inv ((a * b * inv a) * inv b)   ≈⟨ ⁻¹-anti-homo-∙ _ _ ⟩
    inv (inv b) * inv (a * b * inv a) ≈⟨ ∙-cong (⁻¹-involutive b) (⁻¹-anti-homo-∙ _ _) ⟩
    b * (inv (inv a) * inv (a * b))   ≈⟨ ∙-congˡ (∙-cong (⁻¹-involutive a) (⁻¹-anti-homo-∙ _ _)) ⟩
    b * (a * (inv b * inv a))         ≈⟨ ∙-congˡ (sym (assoc _ _ _)) ⟩
    b * ((a * inv b) * inv a)         ≈⟨ sym (assoc _ _ _) ⟩
    (b * (a * inv b)) * inv a         ≈⟨ ∙-congʳ (sym (assoc _ _ _)) ⟩
    comm G b a ∎

  ----------------------------------------------------------------------
  -- products of handles, up to equality of values

  record Hs (n : ℕ) (g : G₀) : Set (c ⊔ ℓ) where
    constructor hs
    field
      {val} : G₀
      handles : Handles G n val
      eq : g ≈ val

  Hs-snoc : ∀ {n g} a b → Hs n g → Hs (suc n) (g * comm G a b)
  Hs-snoc a b (hs h e) = hs (Handles.snoc a b h) (∙-congʳ e)

  Hs-conj : ∀ {n g} k → Handles G n g → Hs n (conj G k g)
  Hs-conj k Handles.nil = hs Handles.nil (conj-ε k)
  Hs-conj k (Handles.snoc {g = g} a b h) with Hs-conj k h
  ... | hs h' e = hs (Handles.snoc (conj G k a) (conj G k b) h')
    (trans (conj-∙ k g _) (∙-cong e (conj-comm k a b)))

  Hs-conj′ : ∀ {n g} k → Hs n g → Hs n (conj G k g)
  Hs-conj′ k (hs h e) with Hs-conj k h
  ... | hs h' e' = hs h' (trans (conj-cong refl e) e')

  swap : ∀ u x → u * x ≈ conj G u x * u
  swap u x = sym (begin
    ((u * x) * inv u) * u ≈⟨ assoc _ _ _ ⟩
    (u * x) * (inv u * u) ≈⟨ ∙-congˡ (inverseˡ _) ⟩
    (u * x) * ε           ≈⟨ identityʳ _ ⟩
    u * x ∎)

  Hs-inv : ∀ {n g} → Handles G n g → Hs n (inv g)
  Hs-inv Handles.nil = hs Handles.nil ε⁻¹≈ε
  Hs-inv (Handles.snoc {g = g} a b h) with Hs-conj′ (comm G b a) (Hs-inv h)
  ... | hs h2 e2 = hs (Handles.snoc b a h2) (begin
      inv (g * comm G a b)       ≈⟨ ⁻¹-anti-homo-∙ _ _ ⟩
      inv (comm G a b) * inv g   ≈⟨ ∙-congʳ (inv-comm a b) ⟩
      comm G b a * inv g         ≈⟨ swap _ _ ⟩
      conj G (comm G b a) (inv g) * comm G b a ≈⟨ ∙-congʳ e2 ⟩
      _ * comm G b a ∎)

  ----------------------------------------------------------------------
  -- labelled products of conjugates

  data Prod {ι : Set} (r : ι → G₀) : List ι → G₀ → Set (c ⊔ ℓ) where
    nilP  : ∀ {z} → z ≈ ε → Prod r [] z
    consP : ∀ {i s z y w} a → y ≈ r i → Prod r s w → z ≈ conj G a y * w → Prod r (i ∷ s) z

  module _ {ι : Set} {r : ι → G₀} where
    Prod-cong : ∀ {s z z'} → z ≈ z' → Prod r s z → Prod r s z'
    Prod-cong e (nilP p) = nilP (trans (sym e) p)
    Prod-cong e (consP a yr P p) = consP a yr P (trans (sym e) p)

    Prod-conj : ∀ {s z} k → Prod r s z → Prod r s (conj G k z)
    Prod-conj k (nilP p) = nilP (trans (conj-cong refl p) (conj-ε k))
    Prod-conj k (consP {z = z} {y = y} a yr P p) =
      consP (k * a) yr (Prod-conj k P)
        (trans (conj-cong refl p)
          (trans (conj-∙ k _ _) (∙-congʳ (conj-conj k a y))))

    Decomposes-cong : ∀ {γ s x x'} → x ≈ x' → Decomposes G r γ s x → Decomposes G r γ s x'
    Decomposes-cong e (Decomposes.base h p) = Decomposes.base h (trans (sym e) p)
    Decomposes-cong e (Decomposes.cons a yr d p) = Decomposes.cons a yr d (trans (sym e) p)

    -- two neighbouring factors may be exchanged, keeping their labels: u v = v (v⁻¹ u v)
    Prod-swap : ∀ {i j s z} → Prod r (i ∷ j ∷ s) z → Prod r (j ∷ i ∷ s) z
    Prod-swap (consP {y = y₁} {w = w₁} a yr₁ (consP {y = y₂} {w = w₂} b yr₂ P p₂) p₁) =
      consP b yr₂ (consP (inv v * a) yr₁ P refl) (begin
        _                          ≈⟨ p₁ ⟩
        u * w₁                     ≈⟨ ∙-congˡ p₂ ⟩
        u * (v * w₂)               ≈⟨ sym (assoc _ _ _) ⟩
        (u * v) * w₂               ≈⟨ ∙-congʳ (comm-lemma u v) ⟩
        (v * conj G (inv v) u) * w₂ ≈⟨ assoc _ _ _ ⟩
        v * (conj G (inv v) u * w₂) ≈⟨ ∙-congˡ (∙-congʳ (conj-conj (inv v) a y₁)) ⟩
        v * (conj G (inv v * a) y₁ * w₂) ∎)
      where
      v = conj G b y₂
      u = conj G a y₁
      comm-lemma : ∀ u v → u * v ≈ v * conj G (inv v) u
      comm-lemma u v = sym (begin
        v * ((inv v * u) * inv (inv v)) ≈⟨ ∙-congˡ (∙-congˡ (⁻¹-involutive v)) ⟩
        v * ((inv v * u) * v)           ≈⟨ sym (assoc _ _ _) ⟩
        (v * (inv v * u)) * v           ≈⟨ ∙-congʳ (sym (assoc _ _ _)) ⟩
        ((v * inv v) * u) * v           ≈⟨ ∙-congʳ (∙-congʳ (inverseʳ _)) ⟩
        (ε * u) * v                     ≈⟨ ∙-congʳ (identityˡ _) ⟩
        u * v ∎)

    -- handles on the right of a product of conjugates
    Prod-Decomposes : ∀ {γ s z K} → Prod r s z → Hs γ K → Decomposes G r γ s (z * K)
    Prod-Decomposes (nilP p) (hs h e) =
      Decomposes.base h (trans (∙-congʳ p) (trans (identityˡ _) e))
    Prod-Decomposes (consP a yr P p) h =
      Decomposes.cons a yr (Prod-Decomposes P h) (trans (∙-congʳ p) (assoc _ _ _))

  ----------------------------------------------------------------------
  -- the assembly

  module _ {ι : Set} {r : ι → G₀} {γ : ℕ} {s : List ι} {R H O h : G₀}
           (P : Prod r s R) (HH : Handles G γ H) (eq : R * (h * (inv O * inv h)) ≈ H) where

    private
      -- H⁻¹ R = h O h⁻¹
      step : inv H * R ≈ h * (O * inv h)
      step = begin
        inv H * R
          ≈⟨ ∙-congʳ (⁻¹-cong (sym eq)) ⟩
        inv (R * X) * R
          ≈⟨ ∙-congʳ (⁻¹-anti-homo-∙ _ _) ⟩
        (inv X * inv R) * R
          ≈⟨ assoc _ _ _ ⟩
        inv X * (inv R * R)
          ≈⟨ ∙-congˡ (inverseˡ _) ⟩
        inv X * ε
          ≈⟨ identityʳ _ ⟩
        inv X
          ≈⟨ ⁻¹-anti-homo-∙ _ _ ⟩
        inv (inv O * inv h) * inv h
          ≈⟨ ∙-cong (⁻¹-anti-homo-∙ _ _) refl ⟩
        (inv (inv h) * inv (inv O)) * inv h
          ≈⟨ ∙-cong (∙-cong (⁻¹-involutive h) (⁻¹-involutive O)) refl ⟩
        (h * O) * inv h
          ≈⟨ assoc _ _ _ ⟩
        h * (O * inv h) ∎
        where X = h * (inv O * inv h)

      K Z : G₀
      K = conj G (inv h) (inv H)
      Z = conj G (inv h) R

      O≈KZ : O ≈ K * Z
      O≈KZ = begin
        O
          ≈⟨ sym (conj-ε-left O) ⟩
        conj G ε O
          ≈⟨ conj-cong (sym (inverseˡ h)) refl ⟩
        conj G (inv h * h) O
          ≈⟨ sym (conj-conj (inv h) h O) ⟩
        conj G (inv h) (conj G h O)
          ≈⟨ conj-cong refl (assoc _ _ _) ⟩
        conj G (inv h) (h * (O * inv h))
          ≈⟨ conj-cong refl (sym step) ⟩
        conj G (inv h) (inv H * R)
          ≈⟨ conj-∙ _ _ _ ⟩
        K * Z ∎

    decomposes-assemble : Decomposes G r γ s O
    decomposes-assemble =
      Decomposes-cong (sym (trans O≈KZ (swap K Z)))
        (Prod-Decomposes (Prod-conj K (Prod-conj (inv h) P)) (Hs-conj′ (inv h) (Hs-inv HH)))
