{-# OPTIONS --safe --without-K #-}

-- A denominator-cleared form of PlaneNet.sum_pow_card_le:
-- https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/AbcAndZeta/NonTreeFunctional/VertexReduction/Truncation.lean
-- The proof counts subsets directly. For S sites and 2S ≤ D,
-- D ((D+1)^S - D^S) ≤ S (D+1)^S, so the mass ratio is at most 2.
-- The proof below also bounds arbitrary errors, allowing invalid
-- configurations to contribute zero. A mask consists of I blocks of
-- S bits, flattened to a vector with S · I entries.

module Combinatorics.SubsetError where

open import Data.Bool.Base using (Bool; true; false)
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _^_; _≤_; NonZero)
open import Data.Nat.Properties as N using (≤-refl; ≤-trans; ≤-reflexive; +-mono-≤; +-cancelˡ-≤;
  *-monoʳ-≤; *-monoˡ-≤; *-cancelˡ-≤; *-cancelʳ-≤; *-distribˡ-+; *-distribʳ-+;
  *-assoc; *-comm; *-identityʳ; ^-monoˡ-≤; ^-*-assoc; ^-distribʳ-*; m^n≢0)
open import Data.Nat.Solver using (module +-*-Solver)
open +-*-Solver using (solve; _:*_; _:+_; _:=_; con)
open import Data.Vec.Base using (Vec; []; _∷_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; sym; trans; subst)

private
  step : ∀ D S A B → D * A ≤ D * B + S * A →
    D * (suc D * A) ≤ D * (D * B) + suc S * (suc D * A)
  step D S A B h = ≤-trans (≤-reflexive (start D A))
    (≤-trans (+-mono-≤ (*-monoʳ-≤ D h) (N.m≤n+m (D * A) A)) (end D S A B))
    where
    start : ∀ d a → d * (suc d * a) ≡ d * (d * a) + d * a
    start = solve 2 (λ d a → d :* ((con 1 :+ d) :* a) := d :* (d :* a) :+ d :* a) refl
    end : ∀ d s a b → d * (d * b + s * a) + (a + d * a) ≤ d * (d * b) + suc s * (suc d * a)
    end d s a b = ≤-trans (N.m≤m+n (d * (d * b + s * a) + (a + d * a)) (s * a))
      (≤-reflexive (solve 4 (λ d s a b →
        d :* (d :* b :+ s :* a) :+ (a :+ d :* a) :+ s :* a :=
        d :* (d :* b) :+ (con 1 :+ s) :* ((con 1 :+ d) :* a)) refl d s a b))

  difference : ∀ D S → D * (suc D ^ S) ≤ D * (D ^ S) + S * (suc D ^ S)
  difference D zero = N.m≤m+n _ 0
  difference D (suc S) = step D S _ _ (difference D S)

  halve : ∀ D .{{_ : NonZero D}} S A B → 2 * S ≤ D → D * A ≤ D * B + S * A → A ≤ 2 * B
  halve D S A B bound h = *-cancelˡ-≤ D (+-cancelˡ-≤ (D * A) _ _
    (≤-trans (≤-reflexive (before D A))
      (≤-trans (*-monoʳ-≤ 2 h)
        (≤-trans (≤-reflexive (after D S A B)) (+-mono-≤ (*-monoˡ-≤ A bound) ≤-refl)))))
    where
    before : ∀ d a → d * a + d * a ≡ 2 * (d * a)
    before = solve 2 (λ d a → d :* a :+ d :* a := con 2 :* (d :* a)) refl
    after : ∀ d s a b → 2 * (d * b + s * a) ≡ 2 * s * a + d * (2 * b)
    after = solve 4 (λ d s a b → con 2 :* (d :* b :+ s :* a) :=
      con 2 :* s :* a :+ d :* (con 2 :* b)) refl

one-copy : ∀ D .{{_ : NonZero D}} S → 2 * S ≤ D → suc D ^ S ≤ 2 * D ^ S
one-copy D S h = halve D S _ _ h (difference D S)

Mask : ℕ → Set
Mask n = Vec Bool n

sites : ∀ {n} → Mask n → ℕ
sites [] = 0
sites (false ∷ v) = sites v
sites (true ∷ v) = suc (sites v)

total : ∀ n → (Mask n → ℕ) → ℕ
total zero f = f []
total (suc n) f = total n (λ v → f (false ∷ v)) + total n (λ v → f (true ∷ v))

scale : ∀ n c f → total n (λ v → c * f v) ≡ c * total n f
scale zero c f = refl
scale (suc n) c f rewrite scale n c (λ v → f (false ∷ v)) | scale n c (λ v → f (true ∷ v)) =
  sym (*-distribˡ-+ c _ _)

-- Selecting the head bit multiplies its allowed denominator by D.
weighted : ∀ n D Q f → (∀ v → D ^ sites v * f v ≤ Q) →
           D ^ n * total n f ≤ suc D ^ n * Q
weighted zero D Q f h = ≤-trans (h []) (N.m≤m+n Q 0)
weighted (suc n) D Q f h = ≤-trans (≤-reflexive (split D (D ^ n) (total n off) (total n on)))
  (≤-trans (+-mono-≤ (*-monoʳ-≤ D (weighted n D Q off (λ v → h (false ∷ v))))
    (subst (λ z → D ^ n * z ≤ suc D ^ n * Q) (scale n D on) (weighted n D Q (λ v → D * on v) high)))
    (≤-reflexive (join D (suc D ^ n) Q)))
  where
  off = λ v → f (false ∷ v)
  on = λ v → f (true ∷ v)
  high : ∀ v → D ^ sites v * (D * on v) ≤ Q
  high v = ≤-trans (≤-reflexive (trans (sym (*-assoc (D ^ sites v) D (on v)))
    (cong (_* on v) (*-comm (D ^ sites v) D)))) (h (true ∷ v))
  split : ∀ d x a b → d * x * (a + b) ≡ d * (x * a) + x * (d * b)
  split = solve 4 (λ d x a b → d :* x :* (a :+ b) := d :* (x :* a) :+ x :* (d :* b)) refl
  join : ∀ d x q → d * (x * q) + x * q ≡ (suc d * x) * q
  join = solve 3 (λ d x q → d :* (x :* q) :+ x :* q := (con 1 :+ d) :* x :* q) refl

many : ∀ S I D .{{_ : NonZero D}} Q f → 2 * S ≤ D →
       (∀ v → D ^ sites v * f v ≤ Q) → total (S * I) f ≤ 2 ^ I * Q
many S I D Q f bound h = *-cancelˡ-≤ (D ^ (S * I)) {{m^n≢0 D (S * I)}}
  (≤-trans (weighted (S * I) D Q f h)
    (≤-trans (*-monoˡ-≤ Q power) (≤-reflexive (*-assoc (D ^ (S * I)) (2 ^ I) Q))))
  where
  power : suc D ^ (S * I) ≤ D ^ (S * I) * 2 ^ I
  power = ≤-trans (≤-reflexive (sym (^-*-assoc (suc D) S I)))
    (≤-trans (^-monoˡ-≤ I (one-copy D S bound)) (≤-reflexive
      (trans (^-distribʳ-* I 2 (D ^ S)) (trans (*-comm (2 ^ I) _) (cong (_* 2 ^ I) (^-*-assoc D S I))))))

-- f v is the nonnegative error numerator for mask v at common
-- denominator Q. The estimate reads Σ error ≤ 2^I / 2^V.
dyadic : ∀ S I a V Q f → S ≤ 2 ^ a →
  (∀ v → 2 ^ (suc a * sites v + V) * f v ≤ Q) →
  2 ^ V * total (S * I) f ≤ 2 ^ I * Q
dyadic S I a V Q f room h = subst (_≤ 2 ^ I * Q) (scale (S * I) (2 ^ V) f)
  (many S I (2 ^ suc a) {{m^n≢0 2 (suc a)}} Q (λ v → 2 ^ V * f v)
    (*-monoʳ-≤ 2 room) term)
  where
  term : ∀ v → (2 ^ suc a) ^ sites v * (2 ^ V * f v) ≤ Q
  term v = ≤-trans (≤-reflexive (trans (sym (*-assoc ((2 ^ suc a) ^ sites v) (2 ^ V) (f v)))
    (cong (_* f v) (trans (cong (_* 2 ^ V) (^-*-assoc 2 (suc a) (sites v)))
      (sym (N.^-distribˡ-+-* 2 (suc a * sites v) V)))))) (h v)
