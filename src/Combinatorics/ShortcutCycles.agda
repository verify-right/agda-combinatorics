{-# OPTIONS --safe --without-K #-}
-- Short-cutting a point of a permutation adds one cycle.
--
-- Result (`cycles-shortcut`): for injective π : Fin n → Fin n and x with πx ≠ x,
--     cycles (sc π x) = cycles π + 1,
-- where `sc π x` (`Combinatorics.Shortcut`) fixes x and sends the preimage of x to πx. When πx = x, the map `sc π x`
-- agrees with π (`cycles-shortcut-fixed`).
--
-- Proof. Write C for the π-orbit of x. For y ∉ C the two maps have the same iterates at y. For y ≠ x the `sc π x`-orbit
-- of y is the π-orbit of y without x (`fwd`, `bwd`). So, for y ≠ x, y is least for π implies y is least for `sc π x`, and
-- conversely unless y ∈ C and x is below y. Counting the least points then gives, for a point t depending on x
--   * x is not least in C: t = x (the new fixed point x is the only new least point),
--   * x is least in C: t = the least point of C ∖ {x} (it replaces x as the least point of C, and x stays least),
-- the pointwise identity  [y least for sc π x] = [y least for π] + [y = t], which sums to the claim.
-- The proof uses the least point of an orbit (`Combinatorics.OrbitRep.orbit-rep`) and uniqueness of least points
-- (`Combinatorics.Orbit.least-unique`).
module Combinatorics.ShortcutCycles where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _+_; _≤_; _<_)
import Data.Nat.Properties as ℕP
open import Data.Fin.Base as F using (Fin; toℕ)
import Data.Fin.Properties as FP
open import Data.Bool.Base using (Bool; true; false; _∧_)
open import Data.Product.Base using (∃; _×_; _,_; proj₁; proj₂)
open import Data.Empty using (⊥; ⊥-elim)
open import Function.Definitions using (Injective)
open import Relation.Nullary using (Dec; yes; no)
open import Relation.Nullary.Decidable using (does)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; cong₂; sym; trans; subst)
open import Algebra.Properties.CommutativeMonoid.Sum ℕP.+-0-commutativeMonoid using (sum; ∑-distrib-+)
open import Combinatorics.Orbit
open import Combinatorics.OrbitRep using (orbit-rep)
open import Combinatorics.OrbitCount using (bit; leastB; leastUpTo; testB; leastB-sound; leastB-complete; module Count)
open Count using (cycles)
open import Combinatorics.Shortcut

private variable n : ℕ

-- Counting lemmas.

sum-cong : ∀ {m} {f g : Fin m → ℕ} → (∀ i → f i ≡ g i) → sum {m} f ≡ sum {m} g
sum-cong {zero}  h = refl
sum-cong {suc m} h = cong₂ _+_ (h F.zero) (sum-cong (λ i → h (F.suc i)))

sum-zero : ∀ m → sum {m} (λ _ → 0) ≡ 0
sum-zero zero    = refl
sum-zero (suc m) = sum-zero m

-- Indicator of a point.
ind : Fin n → Fin n → ℕ
ind t y = bit (does (y FP.≟ t))

ind-≡ : ∀ {t y : Fin n} → y ≡ t → ind t y ≡ 1
ind-≡ {t = t} {y} e with y FP.≟ t
... | yes _ = refl
... | no ¬e = ⊥-elim (¬e e)

ind-≢ : ∀ {t y : Fin n} → (y ≡ t → ⊥) → ind t y ≡ 0
ind-≢ {t = t} {y} ne with y FP.≟ t
... | yes e = ⊥-elim (ne e)
... | no _  = refl

ind-suc : ∀ {m} (t y : Fin m) → ind (F.suc t) (F.suc y) ≡ ind t y
ind-suc t y = go (y FP.≟ t)
  where
    go : Dec (y ≡ t) → ind (F.suc t) (F.suc y) ≡ ind t y
    go (yes e) = trans (ind-≡ (cong F.suc e)) (sym (ind-≡ e))
    go (no ne) = trans (ind-≢ (λ e → ne (FP.suc-injective e))) (sym (ind-≢ ne))

sum-ind : ∀ {m} (t : Fin m) → sum {m} (ind t) ≡ 1
sum-ind {suc m} F.zero    =
  cong₂ _+_ (ind-≡ {n = suc m} {t = F.zero} {F.zero} refl)
            (trans (sum-cong (λ y → ind-≢ {n = suc m} {t = F.zero {m}} {F.suc y} (λ ()))) (sum-zero m))
sum-ind {suc m} (F.suc t) =
  cong₂ _+_ (ind-≢ {t = F.suc t} {F.zero} (λ ()))
            (trans (sum-cong (ind-suc t)) (sum-ind t))

-- Bits of the leastness test.

bit-true : ∀ {b} → b ≡ true → bit b ≡ 1
bit-true refl = refl

bit-false : ∀ {b} → (b ≡ true → ⊥) → bit b ≡ 0
bit-false {true}  h = ⊥-elim (h refl)
bit-false {false} h = refl

bit-yes : {f : Fin n → Fin n} (y : Fin n) → Least f y → bit (leastB f y) ≡ 1
bit-yes y l = bit-true (leastB-complete y l)

bit-no : {f : Fin n → Fin n} → Injective _≡_ _≡_ f → (y : Fin n) → (Least f y → ⊥) → bit (leastB f y) ≡ 0
bit-no inj y nl = bit-false (λ h → nl (leastB-sound inj y h))

private
  bad : false ≡ true → ⊥
  bad ()

  lb : ∀ b c → (b ≡ true → c ≡ true) → (c ≡ true → b ≡ true) → bit b ≡ bit c
  lb true  true  _ _ = refl
  lb true  false h _ = ⊥-elim (bad (h refl))
  lb false true  _ h = ⊥-elim (bad (h refl))
  lb false false _ _ = refl

bit-iff : {f g : Fin n → Fin n} → Injective _≡_ _≡_ f → Injective _≡_ _≡_ g → (y : Fin n) →
          (Least f y → Least g y) → (Least g y → Least f y) → bit (leastB f y) ≡ bit (leastB g y)
bit-iff {f = f} {g} injf injg y a b =
  lb (leastB f y) (leastB g y) (λ h → leastB-complete y (a (leastB-sound injf y h)))
                               (λ h → leastB-complete y (b (leastB-sound injg y h)))

-- Reachability within an orbit.

Reach : (Fin n → Fin n) → Fin n → Fin n → Set
Reach π y z = ∃ λ j → iter j π y ≡ z

reach-trans : {π : Fin n → Fin n} {y z w : Fin n} → Reach π y z → Reach π z w → Reach π y w
reach-trans {π = π} {y} (j , e) (k , e') = k + j , trans (iter-+ k j π y) (trans (cong (iter k π) e) e')

reach-sym : {π : Fin n → Fin n} → Injective _≡_ _≡_ π → ∀ {y z} → Reach π y z → Reach π z y
reach-sym {π = π} inj {y} {z} (j , e) with periodic inj y
... | d , _ , per with le-gap j (j ℕ.* suc d) (ℕP.m≤m*n j (suc d))
... | m , jm = m , trans (cong (iter m π) (sym e))
                      (trans (sym (iter-+ m j π y))
                        (trans (cong (λ t → iter t π y) (trans (ℕP.+-comm m j) (sym jm)))
                               (iter-mult per j)))

reach? : {π : Fin n → Fin n} → Injective _≡_ _≡_ π → (x y : Fin n) → Dec (Reach π y x)
reach? {n} {π} inj x y with FP.any? {n} (λ r → iter (toℕ r) π y FP.≟ x)
... | yes (r , e) = yes (toℕ r , e)
... | no ¬p = no no-reach
  where
    no-reach : Reach π y x → ⊥
    no-reach (j , e) with iter-reduce inj y j
    ... | r' , lt , e' = ¬p (F.fromℕ< lt , trans (cong (λ t → iter t π y) (FP.toℕ-fromℕ< lt)) (trans (sym e') e))

-- Fixed point case.

iter-cong : {f g : Fin n → Fin n} → (∀ y → f y ≡ g y) → ∀ k y → iter k f y ≡ iter k g y
iter-cong h zero    y = refl
iter-cong {f = f} {g} h (suc k) y = trans (h (iter k f y)) (cong g (iter-cong h k y))

leastUpTo-cong : {f g : Fin n → Fin n} → (∀ y → f y ≡ g y) → ∀ x m → leastUpTo f x m ≡ leastUpTo g x m
leastUpTo-cong h x zero    = refl
leastUpTo-cong {f = f} {g} h x (suc m) =
  cong₂ _∧_ (cong (testB x) (iter-cong h m x)) (leastUpTo-cong h x m)

cycles-cong : {f g : Fin n → Fin n} → (∀ y → f y ≡ g y) → cycles f ≡ cycles g
cycles-cong {n} h = sum-cong (λ y → cong bit (leastUpTo-cong h y n))

-- The orbit of y under `sc π x`.

module Setup {n : ℕ} (π : Fin n → Fin n) (inj : Injective _≡_ _≡_ π) (x : Fin n) (nfx : π x ≡ x → ⊥) where

  s : Fin n → Fin n
  s = sc π x

  sinj : Injective _≡_ _≡_ s
  sinj = shortcut-inj π inj x

  s-fix : ∀ k → iter k s x ≡ x
  s-fix zero    = refl
  s-fix (suc k) = trans (cong s (s-fix k)) (sc-x π x)

  least-s-x : Least s x
  least-s-x k = subst (λ t → toℕ x ≤ toℕ t) (sym (s-fix k)) ℕP.≤-refl

  s-ne : ∀ w → (w ≡ x → ⊥) → s w ≡ x → ⊥
  s-ne w nw e with classify π x w
  ... | self p     = nw p
  ... | hit q h    = nfx (trans (sym (sc-hit π x w q h)) e)
  ... | miss q h   = h (trans (sym (sc-miss π x w q h)) e)

  iter-ne : ∀ y → (y ≡ x → ⊥) → ∀ k → iter k s y ≡ x → ⊥
  iter-ne y ny zero    = ny
  iter-ne y ny (suc k) = s-ne _ (iter-ne y ny k)

  s-orb : ∀ {w y j} → (w ≡ x → ⊥) → w ≡ iter j π y → ∃ λ j' → s w ≡ iter j' π y
  s-orb {w} {y} {j} nw e with classify π x w
  ... | self p   = ⊥-elim (nw p)
  ... | hit q h  = suc (suc j) , trans (sc-hit π x w q h) (trans (cong π (sym h)) (cong (λ t → π (π t)) e))
  ... | miss q h = suc j , trans (sc-miss π x w q h) (cong π e)

  -- Every point of the `s`-orbit of y ≠ x lies in the π-orbit of y.
  fwd : ∀ y → (y ≡ x → ⊥) → ∀ k → ∃ λ j → iter k s y ≡ iter j π y
  fwd y ny zero    = 0 , refl
  fwd y ny (suc k) with fwd y ny k
  ... | j , e = s-orb {iter k s y} {y} {j} (iter-ne y ny k) e

  -- Every point of the π-orbit of y ≠ x other than x lies in the `s`-orbit of y.
  P : Fin n → ℕ → Set
  P y j = (iter j π y ≡ x → ⊥) → ∃ λ k → iter k s y ≡ iter j π y

  bwd-step : ∀ y j → (y ≡ x → ⊥) → P y j → P y (suc j) → Dec (iter (suc j) π y ≡ x) → P y (suc (suc j))
  bwd-step y j ny pj psj (no nw) h with psj nw
  ... | k , ek = suc k , trans (cong s ek) (sc-miss π x (iter (suc j) π y) nw h)
  bwd-step y j ny pj psj (yes ew) h with pj nv
    where
      nv : iter j π y ≡ x → ⊥
      nv ev = nfx (trans (cong π (sym ev)) ew)
  ... | k , ek = suc k , trans (cong s ek) (trans (sc-hit π x (iter j π y) nv ew) (cong π (sym ew)))
    where
      nv : iter j π y ≡ x → ⊥
      nv ev = nfx (trans (cong π (sym ev)) ew)

  bwd : ∀ y → (y ≡ x → ⊥) → ∀ j → P y j × P y (suc j)
  bwd y ny zero    = (λ _ → 0 , refl) , (λ h → 1 , sc-miss π x y ny h)
  bwd y ny (suc j) with bwd y ny j
  ... | pj , psj = psj , bwd-step y j ny pj psj (iter (suc j) π y FP.≟ x)

  s-reach : ∀ y → (y ≡ x → ⊥) → ∀ {z} → Reach π y z → (z ≡ x → ⊥) → Reach s y z
  s-reach y ny (j , e) nz with proj₁ (bwd y ny j) (λ h → nz (trans (sym e) h))
  ... | k , ek = k , trans ek e

  least-π→s : ∀ y → (y ≡ x → ⊥) → Least π y → Least s y
  least-π→s y ny l k with fwd y ny k
  ... | j , e = subst (λ t → toℕ y ≤ toℕ t) (sym e) (l j)

  least-s→π : ∀ y → (y ≡ x → ⊥) → Least s y → (∀ j → iter j π y ≡ x → toℕ y ≤ toℕ x) → Least π y
  least-s→π y ny ls ex j with iter j π y FP.≟ x
  ... | yes e = subst (λ t → toℕ y ≤ toℕ t) (sym e) (ex j e)
  ... | no ne with proj₁ (bwd y ny j) ne
  ...   | k , ek = subst (λ t → toℕ y ≤ toℕ t) ek (ls k)

  off-orbit : ∀ y → (∀ j → iter j π y ≡ x → ⊥) → ∀ k → iter k s y ≡ iter k π y
  off-orbit y nr zero    = refl
  off-orbit y nr (suc k) =
    trans (cong s (off-orbit y nr k)) (sc-miss π x (iter k π y) (nr k) (nr (suc k)))

  -- x is least in its orbit or not: the two cases of the pointwise count.

  caseA : ∀ z → Reach π x z → toℕ z < toℕ x → ∀ y → bit (leastB s y) ≡ bit (leastB π y) + ind x y
  caseA z rz@(jz , ez) lt y = go (y FP.≟ x)
    where
      notLeast : Least π x → ⊥
      notLeast l = ℕP.<⇒≱ lt (subst (λ t → toℕ x ≤ toℕ t) ez (l jz))
      atx : bit (leastB s x) ≡ bit (leastB π x) + ind x x
      atx = trans (bit-yes x least-s-x) (sym (cong₂ _+_ (bit-no inj x notLeast) (ind-≡ {t = x} {x} refl)))
      nzx : z ≡ x → ⊥
      nzx e = ℕP.<-irrefl (cong toℕ e) lt
      other : (y ≡ x → ⊥) → bit (leastB s y) ≡ bit (leastB π y) + ind x y
      other ny = trans (bit-iff sinj inj y (λ ls → least-s→π y ny ls (ex ls)) (least-π→s y ny))
                       (sym (trans (cong (bit (leastB π y) +_) (ind-≢ ny)) (ℕP.+-identityʳ _)))
        where
          ex : Least s y → ∀ j → iter j π y ≡ x → toℕ y ≤ toℕ x
          ex ls j e with s-reach y ny (reach-trans (j , e) rz) nzx
          ... | k , ek = ℕP.≤-trans (subst (λ t → toℕ y ≤ toℕ t) ek (ls k)) (ℕP.<⇒≤ lt)
      go : Dec (y ≡ x) → bit (leastB s y) ≡ bit (leastB π y) + ind x y
      go (yes e) = subst (λ t → bit (leastB s t) ≡ bit (leastB π t) + ind x t) (sym e) atx
      go (no ny) = other ny

  module CaseB (lx : Least π x) where
    pr : ∃ λ r → Least s (iter r s (π x))
    pr = orbit-rep sinj (π x)

    m : Fin n
    m = iter (proj₁ pr) s (π x)

    lm : Least s m
    lm = proj₂ pr

    nmx : m ≡ x → ⊥
    nmx = iter-ne (π x) nfx (proj₁ pr)

    x→m : Reach π x m
    x→m with fwd (π x) nfx (proj₁ pr)
    ... | j , e = suc j , trans (cong (λ t → iter t π x) (ℕP.+-comm 1 j)) (trans (iter-+ j 1 π x) (sym e))

    m→x : Reach π m x
    m→x = reach-sym inj x→m

    atx : bit (leastB s x) ≡ bit (leastB π x) + ind m x
    atx = trans (bit-yes x least-s-x)
            (sym (cong₂ _+_ (bit-yes x lx) (ind-≢ {t = m} {x} (λ e' → nmx (sym e')))))

    inC : ∀ y → (y ≡ x → ⊥) → Reach π y x → bit (leastB s y) ≡ bit (leastB π y) + ind m y
    inC y ny ryx@(jy , ey) = go (y FP.≟ m)
      where
        notL : Least π y → ⊥
        notL ly with reach-sym inj ryx
        ... | a , ea = ny (FP.toℕ-injective (ℕP.≤-antisym
                            (subst (λ t → toℕ y ≤ toℕ t) ey (ly jy))
                            (subst (λ t → toℕ x ≤ toℕ t) ea (lx a))))
        go : Dec (y ≡ m) → bit (leastB s y) ≡ bit (leastB π y) + ind m y
        go (yes e) = trans (bit-yes y (subst (Least s) (sym e) lm))
                           (sym (cong₂ _+_ (bit-no inj y notL) (ind-≡ {t = m} {y} e)))
        go (no ne) with s-reach y ny (reach-trans ryx x→m) nmx
        ... | k , ek = trans (bit-no sinj y (λ ly → ne (least-unique sinj ly lm k ek)))
                             (sym (cong₂ _+_ (bit-no inj y notL) (ind-≢ {t = m} {y} ne)))

    offC : ∀ y → (y ≡ x → ⊥) → (Reach π y x → ⊥) → bit (leastB s y) ≡ bit (leastB π y) + ind m y
    offC y ny nr = trans (bit-iff sinj inj y eqL (λ l → least-π→s y ny l))
                         (sym (trans (cong (bit (leastB π y) +_) (ind-≢ nym)) (ℕP.+-identityʳ _)))
      where
        nym : y ≡ m → ⊥
        nym e = nr (subst (λ t → Reach π t x) (sym e) m→x)
        offo : ∀ k → iter k s y ≡ iter k π y
        offo = off-orbit y (λ j e → nr (j , e))
        eqL : Least s y → Least π y
        eqL ls k = subst (λ t → toℕ y ≤ toℕ t) (offo k) (ls k)

    pointB : ∀ y → bit (leastB s y) ≡ bit (leastB π y) + ind m y
    pointB y = go0 (y FP.≟ x)
      where
        go0 : Dec (y ≡ x) → bit (leastB s y) ≡ bit (leastB π y) + ind m y
        go0 (yes e) = subst (λ t → bit (leastB s t) ≡ bit (leastB π t) + ind m t) (sym e) atx
        go0 (no ny) = go1 ny (reach? inj x y)
          where
            go1 : (y ≡ x → ⊥) → Dec (Reach π y x) → bit (leastB s y) ≡ bit (leastB π y) + ind m y
            go1 ny (yes r) = inC y ny r
            go1 ny (no nr) = offC y ny nr

  pointwise : ∃ λ t → ∀ y → bit (leastB s y) ≡ bit (leastB π y) + ind t y
  pointwise with orbit-rep inj x
  ... | r , lμ with reach-sym inj {x} {iter r π x} (r , refl)
  ...   | a , ea with iter r π x FP.≟ x
  ...     | yes e = let lx = subst (Least π) e lμ in CaseB.m lx , CaseB.pointB lx
  ...     | no ne = x , caseA (iter r π x) (r , refl) lt
    where
      lt : toℕ (iter r π x) < toℕ x
      lt = ℕP.≤∧≢⇒< (subst (toℕ (iter r π x) ≤_) (cong toℕ ea) (lμ a)) (λ e → ne (FP.toℕ-injective e))

cycles-shortcut : (π : Fin n → Fin n) → Injective _≡_ _≡_ π → (x : Fin n) → (π x ≡ x → ⊥) →
                  cycles (sc π x) ≡ cycles π + 1
cycles-shortcut π inj x nfx with Setup.pointwise π inj x nfx
... | t , h = trans (sum-cong h) (trans (∑-distrib-+ (λ y → bit (leastB π y)) (ind t)) (cong (cycles π +_) (sum-ind t)))

cycles-shortcut-fixed : (π : Fin n → Fin n) (x : Fin n) → π x ≡ x → Injective _≡_ _≡_ π → cycles (sc π x) ≡ cycles π
cycles-shortcut-fixed π x fx inj = cycles-cong pt
  where
    pt : ∀ y → sc π x y ≡ π y
    pt y with classify π x y
    ... | self p = trans (sc-self π x y p) (trans (sym fx) (cong π (sym p)))
    ... | hit q h = ⊥-elim (q (inj (trans h (sym fx))))
    ... | miss q h = sc-miss π x y q h
