{-# OPTIONS --safe --without-K #-}

-- Antisymmetric quasimorphisms and the genus estimate behind the easy
-- half of Bavard's duality.
--
-- A quasimorphism of defect D on a group G is an odd function φ : G → ℤ
-- with φ g + φ h ≤ φ (g h) + D.  If g is a product of conjugates of
-- r i (i in a list s) followed by γ commutators, then
--
--   Σ φ (r i) ≤ φ g + (3 |s| + 4 γ) D.
--
-- Port of IsQuasimorphism.sum_le (abc-lean, SurfaceMap/EdgeBound.lean).
-- The membership "g lies in the product of conjugacy classes and
-- commutator sets" is the inductive predicate Decomposes.
--
-- References: R. Brooks, Some remarks on bounded cohomology, Riemann
-- surfaces and related topics, Ann. of Math. Stud. 97 (1981);
-- C. Bavard, Longueur stable des commutateurs, Enseign. Math. 37 (1991);
-- D. Calegari, scl, MSJ Memoirs 20 (2009), ch. 2.

module Combinatorics.Quasimorphism where

open import Algebra using (Group)
open import Level using (_⊔_)
open import Data.Integer as ℤ using (ℤ; _+_; _-_; _*_; -_; +_)
open import Data.Integer.Properties as ℤₚ
open import Data.Integer.Solver using (module +-*-Solver)
open import Data.List using (List; []; _∷_; length)
open import Data.Nat.Base using () renaming (_+_ to _ℕ+_)
open import Data.Bool using (Bool; true; false)
open import Data.List.Relation.Unary.All using (All) renaming (_∷_ to _∷ᵃ_)
open import Data.Nat as ℕ using (ℕ; zero; suc)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; subst; cong)

open +-*-Solver

-- Linear combinations of inequalities: add the nonnegative slacks.
slack : ∀ {a b} → a ℤ.≤ b → + 0 ℤ.≤ b - a
slack = ℤₚ.i≤j⇒0≤j-i

comb2 : ∀ {a₁ b₁ a₂ b₂ a b} → a₁ ℤ.≤ b₁ → a₂ ℤ.≤ b₂ →
        (b₁ - a₁) + (b₂ - a₂) ≡ b - a → a ℤ.≤ b
comb2 h₁ h₂ eq = ℤₚ.0≤i-j⇒j≤i
  (subst (+ 0 ℤ.≤_) eq (ℤₚ.+-mono-≤ (slack h₁) (slack h₂)))

comb3 : ∀ {a₁ b₁ a₂ b₂ a₃ b₃ a b} → a₁ ℤ.≤ b₁ → a₂ ℤ.≤ b₂ → a₃ ℤ.≤ b₃ →
        ((b₁ - a₁) + (b₂ - a₂)) + (b₃ - a₃) ≡ b - a → a ℤ.≤ b
comb3 h₁ h₂ h₃ eq = ℤₚ.0≤i-j⇒j≤i
  (subst (+ 0 ℤ.≤_) eq
    (ℤₚ.+-mono-≤ (ℤₚ.+-mono-≤ (slack h₁) (slack h₂)) (slack h₃)))

private
  odd-zero′ : ∀ x → x ≡ - x → x ≡ + 0
  odd-zero′ (+ zero) _ = refl
  odd-zero′ (+ suc n) ()
  odd-zero′ ℤ.-[1+ n ] ()

  odd-zero : ∀ x → x ≡ - x → + 0 ℤ.≤ x
  odd-zero (+ n) _ = ℤ.+≤+ ℕ.z≤n
  odd-zero ℤ.-[1+ n ] ()

  -- equations behind the estimates; x y z w D are the quantities involved
  eq-conj : ∀ x y z w D → (((z + D) - (x + y)) + ((w + D) - (z + - x))) ≡ (w + (+ 2 * D)) - y
  eq-conj = solve 5 (λ x y z w D → ((z :+ D) :- (x :+ y)) :+ ((w :+ D) :- (z :+ :- x)) := (w :+ (con (+ 2) :* D)) :- y) refl

  eq-comm : ∀ x y z D → ((x + (+ 2 * D)) - y) + ((z + D) - (x + - y)) ≡ (z + (+ 3 * D)) - + 0
  eq-comm = solve 4 (λ x y z D → ((x :+ (con (+ 2) :* D)) :- y) :+ ((z :+ D) :- (x :+ :- y)) := (z :+ (con (+ 3) :* D)) :- con (+ 0)) refl

  eq-zero : ∀ x D → x + (+ 4 * + 0) * D ≡ x
  eq-zero = solve 2 (λ x D → x :+ (con (+ 4) :* con (+ 0)) :* D := x) refl

  eq-snoc : ∀ x y z D N → (((z + D) - (x + y)) + ((x + (+ 4 * N) * D) - + 0)) + ((y + (+ 3 * D)) - + 0)
            ≡ (z + (+ 4 * (+ 1 + N)) * D) - + 0
  eq-snoc = solve 5 (λ x y z D N → (((z :+ D) :- (x :+ y)) :+ ((x :+ (con (+ 4) :* N) :* D) :- con (+ 0))) :+ ((y :+ (con (+ 3) :* D)) :- con (+ 0))
                     := (z :+ (con (+ 4) :* (con (+ 1) :+ N)) :* D) :- con (+ 0)) refl

  eq-base : ∀ x G D → x + ((+ 3 * + 0) + (+ 4 * G)) * D ≡ x + (+ 4 * G) * D
  eq-base = solve 3 (λ x G D → x :+ ((con (+ 3) :* con (+ 0)) :+ (con (+ 4) :* G)) :* D := x :+ (con (+ 4) :* G) :* D) refl

  eq-cons : ∀ r Σ y c cy D L G →
            (((c + (+ 2 * D)) - r) + ((y + ((+ 3 * L) + (+ 4 * G)) * D) - Σ)) + ((cy + D) - (c + y))
            ≡ (cy + ((+ 3 * (+ 1 + L)) + (+ 4 * G)) * D) - (r + Σ)
  eq-cons = solve 8 (λ r Σ y c cy D L G →
            (((c :+ (con (+ 2) :* D)) :- r) :+ ((y :+ ((con (+ 3) :* L) :+ (con (+ 4) :* G)) :* D) :- Σ)) :+ ((cy :+ D) :- (c :+ y))
            := (cy :+ ((con (+ 3) :* (con (+ 1) :+ L)) :+ (con (+ 4) :* G)) :* D) :- (r :+ Σ)) refl

bit : Bool → ℕ
bit true = 1
bit false = 0

module _ {c ℓ} (G : Group c ℓ) where
  open Group G using (_≈_) renaming (Carrier to G₀; _∙_ to _*ᴳ_; ε to e; _⁻¹ to inv)
  open import Algebra.Properties.Group G using (ε⁻¹≈ε)

  conj : G₀ → G₀ → G₀
  conj a b = (a *ᴳ b) *ᴳ inv a

  comm : G₀ → G₀ → G₀
  comm a b = conj a b *ᴳ inv b

  record IsQuasimorphism (φ : G₀ → ℤ) (D : ℤ) : Set (c ⊔ ℓ) where
    field
      φ-cong : ∀ {g h} → g ≈ h → φ g ≡ φ h
      add-le : ∀ g h → φ g + φ h ℤ.≤ φ (g *ᴳ h) + D
      odd    : ∀ g → φ (inv g) ≡ - φ g

  data Handles : ℕ → G₀ → Set (c ⊔ ℓ) where
    nil  : Handles 0 e
    snoc : ∀ {n g} a b → Handles n g → Handles (suc n) (g *ᴳ comm a b)

  -- Decomposes r γ s x: x is equal to a product of conjugates of values
  -- y ≈ r i (one for each i in s) followed by γ commutators.
  data Decomposes {ι : Set} (r : ι → G₀) (γ : ℕ) : List ι → G₀ → Set (c ⊔ ℓ) where
    base : ∀ {g x} → Handles γ g → x ≈ g → Decomposes r γ [] x
    cons : ∀ {i s g x y} a → y ≈ r i → Decomposes r γ s g → x ≈ conj a y *ᴳ g →
           Decomposes r γ (i ∷ s) x

  -- number of the indices in s flagged by T
  cnt : ∀ {ι : Set} → (ι → Bool) → List ι → ℕ
  cnt T [] = 0
  cnt T (i ∷ s) = bit (T i) ℕ+ cnt T s

  module _ {φ : G₀ → ℤ} {D : ℤ} (Q : IsQuasimorphism φ D) where
    open IsQuasimorphism Q

    conj-le : ∀ a b → φ b ℤ.≤ φ (conj a b) + (+ 2 * D)
    conj-le a b = comb2 (add-le a b) h (eq-conj (φ a) (φ b) (φ (a *ᴳ b)) (φ (conj a b)) D)
      where h = subst (λ t → φ (a *ᴳ b) + t ℤ.≤ φ (conj a b) + D) (odd a) (add-le (a *ᴳ b) (inv a))

    comm-le : ∀ a b → + 0 ℤ.≤ φ (comm a b) + (+ 3 * D)
    comm-le a b = comb2 (conj-le a b) h2 (eq-comm (φ (conj a b)) (φ b) (φ (comm a b)) D)

      where h2 = subst (λ t → φ (conj a b) + t ℤ.≤ φ (comm a b) + D) (odd b) (add-le (conj a b) (inv b))

    handles : ∀ {n g} → Handles n g → + 0 ℤ.≤ φ g + (+ 4 * + n) * D
    handles nil = subst (+ 0 ℤ.≤_) (sym (eq-zero (φ e) D)) (odd-zero (φ e) z)
      where z = trans (sym (φ-cong ε⁻¹≈ε)) (odd e)
    handles (snoc {n} {g} a b h) = comb3 (add-le g (comm a b)) (handles h) (comm-le a b)
      (eq-snoc (φ g) (φ (comm a b)) (φ (g *ᴳ comm a b)) D (+ n))

    φ-ε : φ e ≡ + 0
    φ-ε = odd-zero′ (φ e) (trans (sym (φ-cong ε⁻¹≈ε)) (odd e))

    sum-φ : ∀ {ι : Set} → (ι → G₀) → List ι → ℤ
    sum-φ r [] = + 0
    sum-φ r (i ∷ s) = φ (r i) + sum-φ r s

    private
      -- a conjugate of a trivial element is trivial
      conj-triv : ∀ a y g → y ≈ e → (conj a y *ᴳ g) ≈ g
      conj-triv a y g p = begin
        (((a *ᴳ y) *ᴳ inv a) *ᴳ g) ≈⟨ ∙-cong (∙-cong (∙-cong ≈refl p) ≈refl) ≈refl ⟩
        (((a *ᴳ e) *ᴳ inv a) *ᴳ g) ≈⟨ ∙-cong (∙-cong (identityʳ a) ≈refl) ≈refl ⟩
        ((a *ᴳ inv a) *ᴳ g) ≈⟨ ∙-cong (inverseʳ a) ≈refl ⟩
        (e *ᴳ g) ≈⟨ identityˡ g ⟩
        g ∎
        where open import Relation.Binary.Reasoning.Setoid (Group.setoid G)
              open Group G using (∙-cong; identityʳ; identityˡ; inverseʳ)
              open Group G using () renaming (refl to ≈refl)

    -- Brooks: the values of φ on the r i add up to φ x + (3 n + 4γ) D, where
    -- n counts the flagged i; the others have trivial value.
    sum-le : ∀ {ι : Set} {r : ι → G₀} {T : ι → Bool} {γ s x} →
             All (λ i → T i ≡ false → r i ≈ e) s → Decomposes r γ s x →
             sum-φ r s ℤ.≤ φ x + ((+ 3 * + cnt T s) + (+ 4 * + γ)) * D
    sum-le {γ = γ} _ (base {g} {x} h xe) =
      subst (+ 0 ℤ.≤_)
        (sym (trans (cong (λ t → t + ((+ 3 * + 0) + (+ 4 * + γ)) * D) (φ-cong xe)) (eq-base (φ g) (+ γ) D)))
        (handles h)
    sum-le {r = r} {T = T} {γ = γ} (tl ∷ᵃ ps) (cons {i} {s} {g} {x} {y} a yr d xe) =
      step (T i) refl
      where
      ih = sum-le {T = T} ps d
      step : ∀ b → T i ≡ b →
             φ (r i) + sum-φ r s ℤ.≤ φ x + ((+ 3 * + (bit b ℕ+ cnt T s)) + (+ 4 * + γ)) * D
      step true _ =
        subst (λ u → u + sum-φ r s ℤ.≤ φ x + ((+ 3 * + (1 ℕ+ cnt T s)) + (+ 4 * + γ)) * D)
              (φ-cong yr)
          (subst (λ v → φ y + sum-φ r s ℤ.≤ v + ((+ 3 * + (1 ℕ+ cnt T s)) + (+ 4 * + γ)) * D)
                 (φ-cong (Group.sym G xe))
            (comb3 (conj-le a y) ih (add-le (conj a y) g)
              (eq-cons (φ y) (sum-φ r s) (φ g) (φ (conj a y)) (φ (conj a y *ᴳ g)) D (+ cnt T s) (+ γ))))
      step false eq =
        subst (λ u → u + sum-φ r s ℤ.≤ φ x + ((+ 3 * + cnt T s) + (+ 4 * + γ)) * D) (sym p0)
          (subst (λ v → + 0 + sum-φ r s ℤ.≤ v + ((+ 3 * + cnt T s) + (+ 4 * + γ)) * D) (sym pxg)
            (subst (λ u → u ℤ.≤ φ g + ((+ 3 * + cnt T s) + (+ 4 * + γ)) * D)
                   (sym (ℤₚ.+-identityˡ (sum-φ r s))) ih))
        where
        triv = tl eq
        p0 : φ (r i) ≡ + 0
        p0 = trans (φ-cong triv) φ-ε
        pxg : φ x ≡ φ g
        pxg = φ-cong (Group.trans G xe (conj-triv a y g (Group.trans G yr triv)))
