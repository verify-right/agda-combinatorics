{-# OPTIONS --safe --without-K #-}
-- Cyclic successor of a letter in a word.
--
-- For a word w = P ++ a ∷ Q whose letters are distinct, the letter after a in the cyclic order is the first letter
-- of the rotation Q ++ P, or a itself if that rotation is empty (`nxt-split`).  The successor map `nxt w` is the
-- vertex permutation of a one-vertex rotation system on the letters of w; letters outside w are fixed points.
-- It is injective (`nxt-inj`), and cutting a letter out of the word cuts it out of the permutation
-- (`Combinatorics.Shortcut.sc`), see `Combinatorics.WordCut`.
open import Relation.Binary.Definitions using (DecidableEquality)

module Combinatorics.WordRotation {X : Set} (_≟_ : DecidableEquality X) where

open import Data.List.Base using (List; []; _∷_; _++_; reverse)
open import Data.List.Properties using (++-assoc; ++-identityʳ; reverse-++; unfold-reverse)
open import Data.List.Membership.Propositional using (_∈_; _∉_)
open import Data.List.Membership.Propositional.Properties using (∈-∃++; ∈-++⁺ˡ; ∈-++⁺ʳ; ∈-++⁻)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.List.Relation.Unary.Unique.Propositional using (Unique)
open import Data.List.Relation.Unary.AllPairs using (_∷_; [])
open import Data.List.Relation.Unary.All as All using (All)
import Data.List.Relation.Unary.All.Properties as AllP
open import Data.List.Relation.Unary.Any.Properties using (reverse⁺; reverse⁻)
open import Data.List.Membership.DecPropositional _≟_ using (_∈?_)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Product.Base using (_×_; _,_; ∃)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Nullary using (yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; cong₂)

-- First letter of a list, or the default if the list is empty.
hd : X → List X → X
hd a []      = a
hd a (b ∷ _) = b

hd-++ : ∀ a P Q → hd a (P ++ Q) ≡ hd (hd a Q) P
hd-++ a []      Q = refl
hd-++ a (b ∷ P) Q = refl

hd-∈ : ∀ a Z → hd a Z ≡ a ⊎ hd a Z ∈ Z
hd-∈ a []      = inj₁ refl
hd-∈ a (b ∷ Z) = inj₂ (here refl)

-- The rotation of a word after the first occurrence of a, with the letters already passed collected in pre.
find : X → List X → List X → Maybe (List X)
find a pre []       = nothing
find a pre (b ∷ w)  with a ≟ b
... | yes _ = just (w ++ pre)
... | no _  = find a (pre ++ b ∷ []) w

nxtF : X → Maybe (List X) → X
nxtF a nothing  = a
nxtF a (just r) = hd a r

-- Cyclic successor of a in w; a itself if a is not a letter of w.
nxt : List X → X → X
nxt w a = nxtF a (find a [] w)

find-miss : ∀ a pre w → a ∉ w → find a pre w ≡ nothing
find-miss a pre []      _  = refl
find-miss a pre (b ∷ w) na with a ≟ b
... | yes e = ⊥-elim (na (here e))
... | no _  = find-miss a (pre ++ b ∷ []) w (λ h → na (there h))

find-split : ∀ a pre P Q → a ∉ P → find a pre (P ++ a ∷ Q) ≡ just (Q ++ (pre ++ P))
find-split a pre []      Q _  with a ≟ a
... | yes _ = cong (λ z → just (Q ++ z)) (sym (++-identityʳ pre))
... | no ¬e = ⊥-elim (¬e refl)
find-split a pre (b ∷ P) Q na with a ≟ b
... | yes e = ⊥-elim (na (here e))
... | no _  = trans (find-split a (pre ++ b ∷ []) P Q (λ h → na (there h)))
                    (cong (λ z → just (Q ++ z)) (++-assoc pre (b ∷ []) P))

nxt-miss : ∀ w a → a ∉ w → nxt w a ≡ a
nxt-miss w a na = cong (nxtF a) (find-miss a [] w na)

nxt-split : ∀ P a Q → a ∉ P → nxt (P ++ a ∷ Q) a ≡ hd a (Q ++ P)
nxt-split P a Q na = cong (nxtF a) (find-split a [] P Q na)

-- A letter of w has its successor in w.
nxt-∈ : ∀ P a Q → a ∉ P → nxt (P ++ a ∷ Q) a ∈ (P ++ a ∷ Q)
nxt-∈ P a Q na rewrite nxt-split P a Q na with hd-∈ a (Q ++ P)
... | inj₁ e = subst∈ e (∈-++⁺ʳ P (here refl))
  where subst∈ : ∀ {u v : X} → u ≡ v → v ∈ (P ++ a ∷ Q) → u ∈ (P ++ a ∷ Q)
        subst∈ refl h = h
... | inj₂ h with ∈-++⁻ Q h
...   | inj₁ hq = ∈-++⁺ʳ P (there hq)
...   | inj₂ hp = ∈-++⁺ˡ hp

------------------------------------------------------------------------
-- Distinct letters

¬head : ∀ {b a : X} {Q} → All (b ≢_) (a ∷ Q) → b ≢ a
¬head (x All.∷ _) = x

uniq-∉pre : ∀ (P : List X) a Q → Unique (P ++ a ∷ Q) → a ∉ P
uniq-∉pre []      a Q u ()
uniq-∉pre (b ∷ P) a Q (p ∷ u) (here e)  = ¬head (AllP.++⁻ʳ P p) (sym e)
uniq-∉pre (b ∷ P) a Q (p ∷ u) (there h) = uniq-∉pre P a Q u h

uniq-sfx : ∀ (P : List X) {Z} → Unique (P ++ Z) → Unique Z
uniq-sfx []      u       = u
uniq-sfx (b ∷ P) (_ ∷ u) = uniq-sfx P u

uniq-∉suf : ∀ (a : X) Q → Unique (a ∷ Q) → a ∉ Q
uniq-∉suf a Q (p ∷ _) h = All.lookup p h refl

rev-split : ∀ (P : List X) a Q → reverse (P ++ a ∷ Q) ≡ reverse Q ++ a ∷ reverse P
rev-split P a Q = trans (reverse-++ P (a ∷ Q))
  (trans (cong (_++ reverse P) (reverse-++ (a ∷ []) Q)) (++-assoc (reverse Q) (a ∷ []) (reverse P)))

-- Reading the reversed word undoes the successor.
nxt-prv : ∀ (P : List X) a Q → Unique (P ++ a ∷ Q) → nxt (reverse (P ++ a ∷ Q)) (nxt (P ++ a ∷ Q) a) ≡ a
nxt-prv P a Q u = go P Q u
  where
    go : ∀ (P Q : List X) → Unique (P ++ a ∷ Q) → nxt (reverse (P ++ a ∷ Q)) (nxt (P ++ a ∷ Q) a) ≡ a
    go []      []       u = trans (cong (nxt (a ∷ [])) base) base
      where base : nxt (a ∷ []) a ≡ a
            base = nxt-split [] a [] (λ ())
    go (p ∷ P) []       u = trans (cong₂ nxt rev-eq (nxt-split (p ∷ P) a [] na)) (nxt-split (a ∷ reverse P) p [] pn)
      where
        na : a ∉ (p ∷ P)
        na = uniq-∉pre (p ∷ P) a [] u
        rev-eq : reverse ((p ∷ P) ++ a ∷ []) ≡ (a ∷ reverse P) ++ p ∷ []
        rev-eq = trans (rev-split (p ∷ P) a []) (cong (a ∷_) (unfold-reverse p P))
        pP : p ∉ P
        pP h = All.lookup (headAll u) (∈-++⁺ˡ h) refl
          where headAll : Unique ((p ∷ P) ++ a ∷ []) → All (p ≢_) (P ++ a ∷ [])
                headAll (x ∷ _) = x
        pn : p ∉ (a ∷ reverse P)
        pn (here e)  = na (here (sym e))
        pn (there h) = pP (reverse⁻ h)
    go P (q ∷ Q) u = trans (cong₂ nxt rev-eq (nxt-split P a (q ∷ Q) na)) (nxt-split (reverse Q) q (a ∷ reverse P) qn)
      where
        na : a ∉ P
        na = uniq-∉pre P a (q ∷ Q) u
        rev-eq : reverse (P ++ a ∷ q ∷ Q) ≡ reverse Q ++ q ∷ a ∷ reverse P
        rev-eq = trans (rev-split P a (q ∷ Q))
                   (trans (cong (_++ a ∷ reverse P) (unfold-reverse q Q)) (++-assoc (reverse Q) (q ∷ []) (a ∷ reverse P)))
        qn : q ∉ reverse Q
        qn h = uniq-∉suf q Q (tailU (uniq-sfx P u)) (reverse⁻ h)
          where tailU : Unique (a ∷ q ∷ Q) → Unique (q ∷ Q)
                tailU (_ ∷ v) = v

nxt-prv-∈ : ∀ (w : List X) a → Unique w → a ∈ w → nxt (reverse w) (nxt w a) ≡ a
nxt-prv-∈ w a u h with ∈-∃++ h
... | P , Q , refl = nxt-prv P a Q u

nxt-∈′ : ∀ (w : List X) a → Unique w → a ∈ w → nxt w a ∈ w
nxt-∈′ w a u h with ∈-∃++ h
... | P , Q , refl = nxt-∈ P a Q (uniq-∉pre P a Q u)

nxt-inj : ∀ (w : List X) → Unique w → ∀ {a b} → nxt w a ≡ nxt w b → a ≡ b
nxt-inj w u {a} {b} e with a ∈? w | b ∈? w
... | yes ha | yes hb = trans (sym (nxt-prv-∈ w a u ha)) (trans (cong (nxt (reverse w)) e) (nxt-prv-∈ w b u hb))
... | yes ha | no nb  = ⊥-elim (nb (subst-∈ (trans e (nxt-miss w b nb)) (nxt-∈′ w a u ha)))
  where subst-∈ : ∀ {x y : X} → x ≡ y → x ∈ w → y ∈ w
        subst-∈ refl h = h
... | no na  | yes hb = ⊥-elim (na (subst-∈ (trans (sym e) (nxt-miss w a na)) (nxt-∈′ w b u hb)))
  where subst-∈ : ∀ {x y : X} → x ≡ y → x ∈ w → y ∈ w
        subst-∈ refl h = h
... | no na  | no nb  = trans (sym (nxt-miss w a na)) (trans e (nxt-miss w b nb))
