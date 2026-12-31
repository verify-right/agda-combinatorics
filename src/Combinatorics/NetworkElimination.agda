{-# OPTIONS --safe --without-K #-}

-- Finite variable elimination in a commutative semiring.
-- Assign each internal edge to the one factor which reads it. Summing
-- edge labels globally agrees with summing inside each such factor
-- and then summing the remaining shared edge labels. No division,
-- finite function extensionality, or nonempty label alphabet is needed.
-- Fixed-incidence analogue of the partition-function regrouping in
-- PlaneNet.exists_partitionFunction_patchModel_eq:
-- https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/AbcAndZeta/NonTreeFunctional/VertexReduction/Patches.lean

open import Algebra.Bundles using (CommutativeSemiring)
open import Data.Nat.Base using (ℕ)
open import Relation.Binary using (DecidableEquality)
module Combinatorics.NetworkElimination {c ℓ} (R : CommutativeSemiring c ℓ)
  {E : Set} (_≟E_ : DecidableEquality E) (q : ℕ) where

open import Data.Bool.Base using (Bool; true; false; if_then_else_)
open import Data.Empty using (⊥-elim)
open import Data.Nat.Base using (suc)
open import Data.Fin.Base as F using (Fin)
open import Data.Fin.Properties using (_≟_)
open import Data.List.Base using (List; []; _∷_)
open import Data.Maybe.Base using (Maybe; nothing; just)
open import Function.Base using (_∘_)
open import Relation.Nullary using (yes; no; does)
open import Relation.Binary.PropositionalEquality as Eq using (_≡_; _≢_)
open CommutativeSemiring R renaming (Carrier to A)
open import Algebra.Properties.CommutativeMonoid.Sum +-commutativeMonoid using (sum; sum-cong-≋; ∑-comm)
open import Algebra.Properties.Semiring.Sum semiring using (*-distribˡ-sum; *-distribʳ-sum)
import Algebra.Properties.CommutativeMonoid.Sum *-commutativeMonoid as Prod

Assign = E → Fin q
Weight = Assign → A

update : E → Fin q → Assign → Assign
update x d a y = if does (y ≟E x) then d else a y

eval : (E → Bool) → List E → Weight → Weight
eval P [] w a = w a
eval P (x ∷ xs) w a with P x
... | false = eval P xs w a
... | true = sum (λ d → eval P xs w (update x d a))

eval-cong : ∀ P xs {w v} → (∀ a → w a ≈ v a) → ∀ a → eval P xs w a ≈ eval P xs v a
eval-cong P [] eq a = eq a
eval-cong P (x ∷ xs) eq a with P x
... | false = eval-cong P xs eq a
... | true = sum-cong-≋ λ d → eval-cong P xs eq (update x d a)

Respects : Weight → Set ℓ
Respects w = ∀ a b → (∀ x → a x ≡ b x) → w a ≈ w b

eval-resp : ∀ P xs w → Respects w → Respects (eval P xs w)
eval-resp P [] w ext = ext
eval-resp P (x ∷ xs) w ext a b eq with P x
... | false = eval-resp P xs w ext a b eq
... | true = sum-cong-≋ λ d → eval-resp P xs w ext (update x d a) (update x d b) (same d)
  where
  same : ∀ d y → update x d a y ≡ update x d b y
  same d y with y ≟E x
  ... | yes _ = Eq.refl
  ... | no _ = eq y

private
  commute : ∀ {x y} → x ≢ y → ∀ d e a z →
    update y e (update x d a) z ≡ update x d (update y e a) z
  commute {x} {y} ne d e a z with z ≟E x | z ≟E y
  ... | yes zx | yes zy = ⊥-elim (ne (Eq.trans (Eq.sym zx) zy))
  ... | yes _ | no _ = Eq.refl
  ... | no _ | yes _ = Eq.refl
  ... | no _ | no _ = Eq.refl

  -- A sum over a variable ignored by P can cross every P-sum.
  cross : ∀ P xs w → Respects w → ∀ x → P x ≡ false → ∀ a →
    sum (λ d → eval P xs w (update x d a)) ≈ eval P xs (λ b → sum (λ d → w (update x d b))) a
  cross P [] w ext x off a = refl
  cross P (y ∷ xs) w ext x off a with P y in py
  ... | false = cross P xs w ext x off a
  ... | true = trans (∑-comm (λ d e → eval P xs w (update y e (update x d a))))
    (sum-cong-≋ λ e → trans
      (sum-cong-≋ λ d → eval-resp P xs w ext _ _ (commute ne d e a))
      (cross P xs w ext x off (update y e a)))
    where
    ne : x ≢ y
    ne Eq.refl with Eq.trans (Eq.sym off) py
    ... | ()

  -- Every factor except i is constant as the edge label varies.
  one-factor : ∀ {n} (i : Fin n) (p : Fin q → Fin n → A) (v : Fin n → A) →
    sum (λ d → p d i) ≈ v i → (∀ d j → j ≢ i → p d j ≈ v j) →
    sum (λ d → Prod.sum (p d)) ≈ Prod.sum v
  one-factor F.zero p v hit other =
    trans (sum-cong-≋ λ d → *-congˡ (Prod.sum-cong-≋ λ j → other d (F.suc j) (λ ())))
      (trans (sym (*-distribʳ-sum (Prod.sum (v ∘ F.suc)) (λ d → p d F.zero))) (*-congʳ hit))
  one-factor (F.suc i) p v hit other =
    trans (sum-cong-≋ λ d → *-congʳ (other d F.zero (λ ())))
      (trans (sym (*-distribˡ-sum (v F.zero) (λ d → Prod.sum (p d ∘ F.suc))))
        (*-congˡ (one-factor i (λ d → p d ∘ F.suc) (v ∘ F.suc) hit
          (λ d j ne → other d (F.suc j) (λ { Eq.refl → ne Eq.refl })))))

module Eliminate {n : ℕ} (owner : E → Maybe (Fin n)) (w : Fin n → Weight)
  (ext : ∀ k → Respects (w k))
  (off : ∀ x i → owner x ≡ just i → ∀ k → k ≢ i → ∀ a d → w k (update x d a) ≈ w k a) where

  shared : E → Bool
  shared x with owner x
  ... | just _ = false
  ... | nothing = true

  local : Fin n → E → Bool
  local k x with owner x
  ... | just i = does (k ≟ i)
  ... | nothing = false

  entry : List E → Fin n → Weight
  entry xs k = eval (local k) xs (w k)

  grouped : List E → Weight
  grouped xs a = Prod.sum (λ k → entry xs k a)

  private
    resp : ∀ xs → Respects (grouped xs)
    resp xs a b eq = Prod.sum-cong-≋ λ k → eval-resp (local k) xs (w k) (ext k) a b eq

    other : ∀ xs x i → owner x ≡ just i → ∀ k → k ≢ i → ∀ d a →
      entry xs k (update x d a) ≈ entry xs k a
    other [] x i eq k ne d a = off x i eq k ne a d
    other (y ∷ xs) x i eq k ne d a with local k y in py
    ... | false = other xs x i eq k ne d a
    ... | true = sum-cong-≋ λ e → trans
      (eval-resp (local k) xs (w k) (ext k) _ _ (commute xy d e a))
      (other xs x i eq k ne d (update y e a))
      where
      no-eq : false ≡ true → Data.Empty.⊥
      no-eq ()
      xy : x ≢ y
      xy Eq.refl rewrite eq with k ≟ i
      ... | yes p = ne p
      ... | no _ = no-eq py

    taken : ∀ x i → owner x ≡ just i → local i x ≡ true
    taken x i eq rewrite eq with i ≟ i
    ... | yes _ = Eq.refl
    ... | no ne = ⊥-elim (ne Eq.refl)

    ignored : ∀ x i → owner x ≡ just i → ∀ k → k ≢ i → local k x ≡ false
    ignored x i eq k ne rewrite eq with k ≟ i
    ... | yes p = ⊥-elim (ne p)
    ... | no _ = Eq.refl

    absorb : ∀ xs x i → owner x ≡ just i → ∀ a →
      sum (λ d → grouped xs (update x d a)) ≈ grouped (x ∷ xs) a
    absorb xs x i eq a = one-factor i (λ d k → entry xs k (update x d a))
      (λ k → entry (x ∷ xs) k a) here elsewhere
      where
      here : sum (λ d → entry xs i (update x d a)) ≈ entry (x ∷ xs) i a
      here rewrite taken x i eq = refl
      elsewhere : ∀ d k → k ≢ i → entry xs k (update x d a) ≈ entry (x ∷ xs) k a
      elsewhere d k ne rewrite ignored x i eq k ne = other xs x i eq k ne d a

  eliminate : ∀ xs a → eval (λ _ → true) xs (λ b → Prod.sum (λ k → w k b)) a ≈
                       eval shared xs (grouped xs) a
  eliminate [] a = refl

  eliminate (x ∷ xs) a = go (owner x) Eq.refl
    where
    go : ∀ o → owner x ≡ o → eval (λ _ → true) (x ∷ xs) (λ b → Prod.sum (λ k → w k b)) a ≈
                           eval shared (x ∷ xs) (grouped (x ∷ xs)) a
    shown : owner x ≡ nothing → shared x ≡ true
    shown p rewrite p = Eq.refl
    hidden : ∀ i → owner x ≡ just i → shared x ≡ false
    hidden i p rewrite p = Eq.refl
    go nothing eq rewrite shown eq = sum-cong-≋ λ d → trans (eliminate xs (update x d a))
      (eval-cong shared xs unchanged (update x d a))
      where
      unchanged : ∀ b → grouped xs b ≈ grouped (x ∷ xs) b
      unchanged b = Prod.sum-cong-≋ same
        where
        same : ∀ k → entry xs k b ≈ entry (x ∷ xs) k b
        same k rewrite eq = refl
    go (just i) eq rewrite hidden i eq = trans (sum-cong-≋ λ d → eliminate xs (update x d a))
      (trans (cross shared xs (grouped xs) (resp xs) x (hidden i eq) a)
        (eval-cong shared xs (absorb xs x i eq) a))

-- A label overwritten during the finite sum no longer affects its
-- value. For patch factors this leaves only the ordered ports.
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Product.Base using (_×_; _,_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)

module Depends (reads : E → Set) (w : Weight)
  (uses : ∀ a b → (∀ x → reads x → a x ≡ b x) → w a ≈ w b) where

  remaining : ∀ P xs a b →
    (∀ x → reads x → a x ≡ b x ⊎ (x ∈ xs × P x ≡ true)) →
    eval P xs w a ≈ eval P xs w b
  remaining P [] a b cover = uses a b λ x h → extract (cover x h)
    where
    extract : ∀ {x} → a x ≡ b x ⊎ (x ∈ [] × P x ≡ true) → a x ≡ b x
    extract (inj₁ e) = e
    extract (inj₂ (() , _))
  remaining P (y ∷ xs) a b cover with P y in py
  ... | false = remaining P xs a b shrink
    where
    shrink : ∀ x → reads x → a x ≡ b x ⊎ (x ∈ xs × P x ≡ true)
    shrink x h with cover x h
    ... | inj₁ e = inj₁ e
    ... | inj₂ (there m , p) = inj₂ (m , p)
    ... | inj₂ (here Eq.refl , p) with Eq.trans (Eq.sym py) p
    ... | ()
  ... | true = sum-cong-≋ λ d → remaining P xs (update y d a) (update y d b) (shrink d)
    where
    shrink : ∀ d x → reads x → update y d a x ≡ update y d b x ⊎ (x ∈ xs × P x ≡ true)
    shrink d x h with x ≟E y
    ... | yes _ = inj₁ Eq.refl
    ... | no ne with cover x h
    ...   | inj₁ e = inj₁ e
    ...   | inj₂ (there m , p) = inj₂ (m , p)
    ...   | inj₂ (here eq , p) = ⊥-elim (ne eq)
