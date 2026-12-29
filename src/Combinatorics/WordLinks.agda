{-# OPTIONS --safe --without-K #-}
-- Successor links of a cyclic word.
--
-- The cyclic successor of a letter in a word w is read from the list of links (a, b), "b follows a".
-- `linksFrom p w` lists the links of w, starting with the link from a given predecessor p to the first letter.
-- Its decomposition of a concatenation, `linksFrom-++`, passes the last letter of the left part to the right part
-- (`lastFrom`), so that empty blocks need no case distinction.  This is the bridge from words to the face
-- permutation of a rotation system (`Combinatorics.RotationSystem`): the face map sends d to the successor of its partner.
module Combinatorics.WordLinks {X : Set} where

open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.Maybe.Base using (Maybe; just; nothing; _<∣>_; fromMaybe)
open import Data.Product.Base using (_×_; _,_)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Nullary using (Dec; yes; no)
open import Relation.Binary.Definitions using (DecidableEquality)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; cong₂; trans)

-- Last letter of p ∷ w (p itself if w is empty).
lastFrom : X → List X → X
lastFrom p []      = p
lastFrom p (a ∷ w) = lastFrom a w

-- Links of the word p ∷ w, except the ones that end in p.
linksFrom : X → List X → List (X × X)
linksFrom p []      = []
linksFrom p (a ∷ w) = (p , a) ∷ linksFrom a w

lastFrom-++ : ∀ p P Q → lastFrom p (P ++ Q) ≡ lastFrom (lastFrom p P) Q
lastFrom-++ p []      Q = refl
lastFrom-++ p (a ∷ P) Q = lastFrom-++ a P Q

linksFrom-++ : ∀ p P Q → linksFrom p (P ++ Q) ≡ linksFrom p P ++ linksFrom (lastFrom p P) Q
linksFrom-++ p []      Q = refl
linksFrom-++ p (a ∷ P) Q = cong ((p , a) ∷_) (linksFrom-++ a P Q)

-- Successor of d among the links, if d has one.
module Lookup (_≟_ : DecidableEquality X) where

  look : X → List (X × X) → Maybe X
  look d []             = nothing
  look d ((a , b) ∷ L)  = go (d ≟ a)
    where
      go : Dec (d ≡ a) → Maybe X
      go (yes _) = just b
      go (no _)  = look d L

  look-++ : ∀ d L M → look d (L ++ M) ≡ look d L <∣> look d M
  look-++ d []            M = refl
  look-++ d ((a , b) ∷ L) M with d ≟ a
  ... | yes _ = refl
  ... | no _  = look-++ d L M

  look-here : ∀ d b L → look d ((d , b) ∷ L) ≡ just b
  look-here d b L with d ≟ d
  ... | yes _ = refl
  ... | no ¬e = ⊥-elim (¬e refl)

  look-skip : ∀ d a b L → (d ≡ a → ⊥) → look d ((a , b) ∷ L) ≡ look d L
  look-skip d a b L ne with d ≟ a
  ... | yes e = ⊥-elim (ne e)
  ... | no _  = refl

  -- The successor map of a link list: letters without a link stay.
  follow : List (X × X) → X → X
  follow L d = fromMaybe d (look d L)
