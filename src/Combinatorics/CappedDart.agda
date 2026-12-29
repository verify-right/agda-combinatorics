{-# OPTIONS --safe --without-K #-}

-- Representative dart of a fixed-point-free involution.
--
-- A capped system has darts `Fin N`.  `CardLe` has darts `E × Bool` and
-- partner `(e , b) ↦ (e , not b)`.  The orbits agree by sending each pair
-- `{d, fl d}` to one name: `E = Fin N`, and the representative is the end
-- with the smaller `toℕ`.  `side` is true on that end.  `toℕ` is injective,
-- so `toℕ d ≡ toℕ (fl d)` contradicts `fl-free`, and exactly one of
-- `toℕ d < toℕ (fl d)` and `toℕ (fl d) < toℕ d` holds.  The order is
-- decidable, so the representative is not chosen by excluded middle.
-- Names in `E` that are not chosen may be unused.  No genus record is built.

open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)

module Combinatorics.CappedDart {N : ℕ} (fl : Fin N → Fin N) (fl-inv : ∀ d → fl (fl d) ≡ d)
  (fl-free : ∀ d → fl d ≢ d) where

open import Data.Bool.Base using (Bool; true; false; not; if_then_else_)
open import Data.Empty using (⊥-elim)
open import Data.Fin.Base using (toℕ)
open import Data.Fin.Properties using (_≟_; _<?_; toℕ-injective)
open import Data.List.Base using (List; length; map; lookup)
open import Data.Nat.Base using (_<_)
open import Data.Nat.Properties using (<-cmp; <-asym)
open import Data.Product.Base using (_×_; _,_)
open import Relation.Binary.Definitions using (DecidableEquality; Tri; tri<; tri≈; tri>)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong; cong₂)
open import Relation.Nullary.Decidable using (dec-true; dec-false)
open import Relation.Nullary.Decidable.Core using (does)

-- edge names; a pair uses only its smaller end
E : Set
E = Fin N

-- decidable equality of `Fin`, as `CardLe` requires on `E`
≟E : DecidableEquality E
≟E = _≟_

-- true on the end with the smaller `toℕ`
side : Fin N → Bool
side d = does (d <? fl d)

-- the end of `{d, fl d}` with the smaller `toℕ`
rep : Fin N → Fin N
rep d = if side d then d else fl d

toDart : Fin N → E × Bool
toDart d = rep d , side d

private
  -- equal `toℕ` would identify the two ends
  toℕ-sep : ∀ d → toℕ d ≢ toℕ (fl d)
  toℕ-sep d eq = fl-free d (sym (toℕ-injective eq))

  -- `<?` does not see a propositional rewrite of the right end
  <?-respʳ : ∀ {i j k : Fin N} → j ≡ k → does (i <? j) ≡ does (i <? k)
  <?-respʳ refl = refl

  if-true : ∀ {A : Set} {b : Bool} {t e : A} → b ≡ true → (if b then t else e) ≡ t
  if-true refl = refl

  if-false : ∀ {A : Set} {b : Bool} {t e : A} → b ≡ false → (if b then t else e) ≡ e
  if-false refl = refl

  side-fl : ∀ d → side (fl d) ≡ not (side d)
  side-fl d = ends (<-cmp (toℕ d) (toℕ (fl d)))
    where
    ends : Tri (toℕ d < toℕ (fl d)) (toℕ d ≡ toℕ (fl d)) (toℕ (fl d) < toℕ d) →
           side (fl d) ≡ not (side d)
    ends (tri< p _ _) =
      trans (trans (<?-respʳ (fl-inv d)) (dec-false (fl d <? d) (<-asym p)))
            (sym (cong not (dec-true (d <? fl d) p)))
    ends (tri≈ _ eq _) = ⊥-elim (toℕ-sep d eq)
    ends (tri> _ _ p) =
      trans (trans (<?-respʳ (fl-inv d)) (dec-true (fl d <? d) p))
            (sym (cong not (dec-false (d <? fl d) (<-asym p))))

  rep-fl : ∀ d → rep (fl d) ≡ rep d
  rep-fl d = ends (<-cmp (toℕ d) (toℕ (fl d)))
    where
    ends : Tri (toℕ d < toℕ (fl d)) (toℕ d ≡ toℕ (fl d)) (toℕ (fl d) < toℕ d) →
           rep (fl d) ≡ rep d
    ends (tri< p _ _) =
      trans (if-false {b = side (fl d)} {t = fl d} {e = fl (fl d)}
              (trans (side-fl d) (cong not (dec-true (d <? fl d) p))))
            (trans (fl-inv d)
              (sym (if-true {b = side d} {t = d} {e = fl d}
                     (dec-true (d <? fl d) p))))
    ends (tri≈ _ eq _) = ⊥-elim (toℕ-sep d eq)
    ends (tri> _ _ p) =
      trans (if-true {b = side (fl d)} {t = fl d} {e = fl (fl d)}
              (trans (side-fl d) (cong not (dec-false (d <? fl d) (<-asym p)))))
            (sym (if-false {b = side d} {t = d} {e = fl d}
                   (dec-false (d <? fl d) (<-asym p))))

-- partner: same representative, boolean flipped
toDart-fl : ∀ d → toDart (fl d) ≡ (rep d , not (side d))
toDart-fl d = cong₂ _,_ (rep-fl d) (side-fl d)

toOut : List (Fin N) → List (E × Bool)
toOut out = map toDart out

toOut-word : ∀ out → toOut out ≡ map toDart out
toOut-word _ = refl

toM : (Ls : List (List (Fin N))) → Fin (length Ls) → List (E × Bool)
toM Ls i = map toDart (lookup Ls i)

toM-word : ∀ Ls i → toM Ls i ≡ map toDart (lookup Ls i)
toM-word _ _ = refl
