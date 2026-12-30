{-# OPTIONS --safe --without-K #-}

-- On an ordinary map, the unpaired darts counted by the separator are
-- exactly the boundary word, up to order. The word occurs only once.
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin; zero; suc)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; _≢_)
module Combinatorics.OrdinaryLegs {N : ℕ} (fl : Fin N → Fin N)
  (inv : ∀ i → fl (fl i) ≡ i) (free : ∀ i → fl i ≢ i) where

open import Data.Bool.Base using (true; false)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List.Base using (List; []; _∷_; _++_; concat; length; map; lookup)
open import Data.List.Properties using (map-++; length-map)
open import Data.List.Relation.Unary.Unique.Propositional.Properties using (map⁺)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-++⁻; ∈-map⁺; ∈-map⁻)
open import Data.Maybe.Base using (just; nothing)
open import Data.Nat.Base using (_+_; suc)
open import Data.Product.Base using (_,_; ∃-syntax)
open import Data.Sum.Base using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (refl; cong; sym; trans; subst)

open import Combinatorics.CappedSystem fl inv free using (Ordinary; darts)
open import Combinatorics.CappedDart fl inv free using (toDart; toDart-fl; toM; toOut; ≟E)
open import Combinatorics.CappedImage fl inv free using (toDart-inj)
open import Combinatorics.FinSum using (Σ)
import Combinatorics.CardLe
import Combinatorics.CardLeSym
import Combinatorics.DartCounts

private
  locate : ∀ ls {d} → d ∈ darts ls → ∃[ i ] d ∈ lookup ls i
  locate [] ()
  locate (l ∷ ls) m with ∈-++⁻ l m
  ... | inj₁ x = zero , x
  ... | inj₂ y with locate ls y
  ...   | i , z = suc i , z

module Boundary {Ls out} (o : Ordinary Ls out) where
  private
    module C = Combinatorics.CardLe (length Ls) ≟E
    module S = Combinatorics.CardLeSym (length Ls) ≟E
    module D = Combinatorics.DartCounts (length Ls) ≟E

    add : ∀ p xs ys → length (C.filt p (xs ++ ys)) ≡ length (C.filt p xs) + length (C.filt p ys)
    add p [] ys = refl
    add p (x ∷ xs) ys with p x
    ... | true = cong suc (add p xs ys)
    ... | false = add p xs ys

    flatten : ∀ p ls → Σ (length ls) (λ i → length (C.filt p (toM ls i))) ≡
                        length (C.filt p (map toDart (darts ls)))
    flatten p [] = refl
    flatten p (l ∷ ls) = trans (cong (length (C.filt p (map toDart l)) +_) (flatten p ls))
      (sym (trans (cong (λ w → length (C.filt p w)) (map-++ toDart l (darts ls)))
        (add p (map toDart l) (map toDart (darts ls)))))

  legs-count : ∀ {γ} (g : C.Genus (toM Ls) (toOut out) γ) → D.Count.legs g ≡ length out
  legs-count g = trans (flatten unpaired Ls) (trans
    (S.length-unique (S.filt-unique unpaired (map⁺ toDart-inj (Ordinary.uniq o)))
      (map⁺ toDart-inj (Ordinary.uniq-o o)) forward backward)
    (length-map toDart out))
    where
    open D.Count g using (unpaired)
    open C.Bound g (λ _ → true) using (colour; colour-in; colour-out)

    absent : ∀ d i → unpaired (toDart d) ≡ true → fl d ∈ lookup Ls i → ⊥
    absent d i h m with colour (C.fl (toDart d)) | colour-in {C.fl (toDart d)} {i}
      (subst (_∈ toM Ls i) (toDart-fl d) (∈-map⁺ toDart m)) | h
    ... | nothing | () | _
    ... | just j | eq | ()

    forward : ∀ {x} → x ∈ C.filt unpaired (map toDart (darts Ls)) → x ∈ toOut out
    forward m with C.filt-mem⁻ unpaired (map toDart (darts Ls)) m
    ... | a , h with ∈-map⁻ toDart a
    ... | d , member , refl with Ordinary.paired o member
    ... | inj₁ leg = ∈-map⁺ toDart leg
    ... | inj₂ pair with locate Ls pair
    ... | i , v = ⊥-elim (absent d i h v)

    leg-test : ∀ {x} → x ∈ toOut out → unpaired x ≡ true
    leg-test {x} m with colour (C.fl x) in eq
    ... | nothing = refl
    ... | just i = ⊥-elim (C.Genus.leg g {v = i} m (colour-out eq))

    backward : ∀ {x} → x ∈ toOut out → x ∈ C.filt unpaired (map toDart (darts Ls))
    backward m with ∈-map⁻ toDart m
    ... | d , l , refl = C.filt-mem⁺ unpaired (map toDart (darts Ls))
      (∈-map⁺ toDart (Ordinary.leg-in o l)) (leg-test m)
