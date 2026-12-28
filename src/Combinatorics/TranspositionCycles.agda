{-# OPTIONS --safe --without-K #-}
-- Multiplying a permutation by a transposition splits or merges one cycle.
--
-- Let tr i j swap the points i ≠ j and let π : Fin n → Fin n be injective. Then
--   * if j lies in the π-orbit of i:   cycles (tr i j ∘ π) = cycles π + 1      (`cycles-tr-split`),
--   * otherwise:                       cycles (tr i j ∘ π) + 1 = cycles π      (`cycles-tr-merge`).
-- Here `cycles` counts the least points of orbits (`Combinatorics.OrbitCount.Count.cycles`).
--
-- Proof. The adjacent case j = πi is `Combinatorics.ShortcutCycles.cycles-shortcut`, because
-- `sc π i = tr i (πi) ∘ π` (`sc-swap`). If j = πᵏ i with k ≥ 2 and no earlier return to i, put a = πᵏ⁻¹ i and
-- ρ₁ = sc π a. In ρ₁ the point j is k − 1 steps from i, so induction gives cycles (tr i j ∘ ρ₁) = cycles ρ₁ + 1 =
-- cycles π + 2. Writing ρ = tr i j ∘ π, the conjugation identity tr a i (tr i j w) = tr i j (tr a j w) shows
-- tr i j ∘ ρ₁ = sc ρ a, so cycles ρ + 1 = cycles π + 2. The merge case follows from the split case applied to
-- tr i j ∘ π, in whose orbit of i the point j appears.
--
-- Compare the inequalities for `Equiv.swap p q * f` in the Lean file openai_math `OAI/Algebra/GroupRing/ClosedWords.lean`
-- (`SwapCycles.count_le`, `count_reverse`, `adjacent_count`); the equalities here are constructive.
module Combinatorics.TranspositionCycles where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _+_; _<_; _≤_; z≤n; s≤s)
import Data.Nat.Properties as ℕP
open import Data.Fin.Base as F using (Fin)
import Data.Fin.Properties as FP
open import Data.Product.Base using (∃; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥; ⊥-elim)
open import Function.Definitions using (Injective)
open import Relation.Nullary using (Dec; yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; sym; trans; subst)
open import Data.Nat.Induction using (<-rec)
open import Combinatorics.Orbit
open import Combinatorics.OrbitCount using (module Count)
open Count using (cycles)
open import Combinatorics.Shortcut
open import Combinatorics.ShortcutCycles

private variable n : ℕ

-- The transposition.
tr : Fin n → Fin n → Fin n → Fin n
tr i j y = go (y FP.≟ i) (y FP.≟ j)
  where
    go : Dec (y ≡ i) → Dec (y ≡ j) → Fin _
    go (yes _) _       = j
    go (no _)  (yes _) = i
    go (no _)  (no _)  = y

tr-i : (i j y : Fin n) → y ≡ i → tr i j y ≡ j
tr-i i j y p with y FP.≟ i
... | yes _ = refl
... | no ¬e = ⊥-elim (¬e p)

tr-j : (i j y : Fin n) → (y ≡ i → ⊥) → y ≡ j → tr i j y ≡ i
tr-j i j y ne p with y FP.≟ i
... | yes e = ⊥-elim (ne e)
... | no _ with y FP.≟ j
...   | yes _ = refl
...   | no ¬e = ⊥-elim (¬e p)

tr-o : (i j y : Fin n) → (y ≡ i → ⊥) → (y ≡ j → ⊥) → tr i j y ≡ y
tr-o i j y ni nj with y FP.≟ i
... | yes e = ⊥-elim (ni e)
... | no _ with y FP.≟ j
...   | yes e = ⊥-elim (nj e)
...   | no _ = refl

data TC (i j y : Fin n) : Set where
  at-i  : y ≡ i → TC i j y
  at-j  : (y ≡ i → ⊥) → y ≡ j → TC i j y
  other : (y ≡ i → ⊥) → (y ≡ j → ⊥) → TC i j y

tc : (i j y : Fin n) → TC i j y
tc i j y with y FP.≟ i
... | yes p = at-i p
... | no p with y FP.≟ j
...   | yes q = at-j p q
...   | no q = other p q

private
  sy : {A : Set} {a b : A} → (a ≡ b → ⊥) → b ≡ a → ⊥
  sy h e = h (sym e)

tr-inv : (i j : Fin n) → (i ≡ j → ⊥) → ∀ y → tr i j (tr i j y) ≡ y
tr-inv i j ne y with tc i j y
... | at-i p = trans (cong (tr i j) (tr-i i j y p)) (trans (tr-j i j j (sy ne) refl) (sym p))
... | at-j p q = trans (cong (tr i j) (tr-j i j y p q)) (trans (tr-i i j i refl) (sym q))
... | other p q = trans (cong (tr i j) (tr-o i j y p q)) (tr-o i j y p q)

tr-inj : (i j : Fin n) → (i ≡ j → ⊥) → Injective _≡_ _≡_ (tr i j)
tr-inj i j ne {y} {z} e = trans (sym (tr-inv i j ne y)) (trans (cong (tr i j) e) (tr-inv i j ne z))

-- Conjugating the transposition (a j) by (i j) gives (a i).
tr-conj : (a i j : Fin n) → (a ≡ i → ⊥) → (a ≡ j → ⊥) → (i ≡ j → ⊥) → ∀ w →
          tr a i (tr i j w) ≡ tr i j (tr a j w)
tr-conj a i j ai aj ij w = go (w FP.≟ a) (w FP.≟ i) (w FP.≟ j)
  where
    go : Dec (w ≡ a) → Dec (w ≡ i) → Dec (w ≡ j) → tr a i (tr i j w) ≡ tr i j (tr a j w)
    go (yes p) _ _ =
      trans (cong (tr a i) (tr-o i j w (λ e → ai (trans (sym p) e)) (λ e → aj (trans (sym p) e))))
        (trans (tr-i a i w p)
          (sym (trans (cong (tr i j) (tr-i a j w p)) (tr-j i j j (sy ij) refl))))
    go (no na) (yes q) _ =
      trans (cong (tr a i) (tr-i i j w q))
        (trans (tr-o a i j (sy aj) (sy ij))
          (sym (trans (cong (tr i j) (tr-o a j w na (λ e → ij (trans (sym q) e)))) (tr-i i j w q))))
    go (no na) (no ni) (yes r) =
      trans (cong (tr a i) (tr-j i j w ni r))
        (trans (tr-j a i i (sy ai) refl)
          (sym (trans (cong (tr i j) (tr-j a j w na r)) (tr-o i j a ai aj))))
    go (no na) (no ni) (no nj) =
      trans (cong (tr a i) (tr-o i j w ni nj))
        (trans (tr-o a i w na ni)
          (sym (trans (cong (tr i j) (tr-o a j w na nj)) (tr-o i j w ni nj))))

-- Short-cutting is a product with a transposition.
sc-swap : (π : Fin n → Fin n) → Injective _≡_ _≡_ π → (a : Fin n) → (π a ≡ a → ⊥) → ∀ y →
          sc π a y ≡ tr a (π a) (π y)
sc-swap π inj a nfa y with classify π a y
... | self p = trans (sc-self π a y p)
                 (sym (trans (cong (λ t → tr a (π a) (π t)) p) (tr-j a (π a) (π a) nfa refl)))
... | hit q h = trans (sc-hit π a y q h) (sym (tr-i a (π a) (π y) h))
... | miss q h = trans (sc-miss π a y q h) (sym (tr-o a (π a) (π y) h (λ e → q (inj e))))

-- No return to i before step k.
NR : (Fin n → Fin n) → Fin n → ℕ → Set
NR π i k = ∀ m → suc m < k → iter (suc m) π i ≡ i → ⊥

inj-gap : {π : Fin n → Fin n} {i : Fin n} {k : ℕ} → Injective _≡_ _≡_ π → NR π i k →
          ∀ p q → p < q → q < k → iter p π i ≡ iter q π i → ⊥
inj-gap {π = π} {i} inj nr p q lt qk e with gap p q lt
... | d , qd = nr d (ℕP.≤-<-trans (subst (suc d ≤_) (sym qd) (ℕP.m≤n+m (suc d) p)) qk) (sym (iter-inj inj p e'))
  where
    e' : iter p π i ≡ iter p π (iter (suc d) π i)
    e' = trans e (trans (cong (λ t → iter t π i) qd) (iter-+ p (suc d) π i))

iter-comm : (π : Fin n → Fin n) (d m : ℕ) (i : Fin n) → iter d π (iter m π i) ≡ iter m π (iter d π i)
iter-comm π d m i = trans (sym (iter-+ d m π i)) (trans (cong (λ t → iter t π i) (ℕP.+-comm d m)) (iter-+ m d π i))

split-step : ∀ k {π : Fin n → Fin n} → Injective _≡_ _≡_ π → (i j : Fin n) → (i ≡ j → ⊥) →
             iter (suc k) π i ≡ j → NR π i (suc k) → cycles (λ y → tr i j (π y)) ≡ cycles π + 1
split-step zero {π = π} inj i j ij e nr = trans (sym (cycles-cong pt)) (cycles-shortcut π inj i nfa)
  where
    nfa : π i ≡ i → ⊥
    nfa h = ij (trans (sym h) e)
    pt : ∀ y → sc π i y ≡ tr i j (π y)
    pt y = trans (sc-swap π inj i nfa y) (cong (λ t → tr i t (π y)) e)
split-step (suc k') {π = π} inj i j ij e nr = ℕP.+-cancelʳ-≡ 1 _ _ total
  where
    a : Fin _
    a = iter (suc k') π i
    hk : π a ≡ j
    hk = e
    nai : a ≡ i → ⊥
    nai = nr k' (ℕP.n<1+n _)
    nfa : π a ≡ a → ⊥
    nfa h = nr 0 (s≤s (s≤s z≤n)) (iter-inj inj (suc k')
              (trans (iter-comm π (suc k') 1 i) (trans h refl)))
    naj : a ≡ j → ⊥
    naj h = nfa (trans hk (sym h))
    ρ₁ : Fin _ → Fin _
    ρ₁ = sc π a
    ρ₁inj : Injective _≡_ _≡_ ρ₁
    ρ₁inj = shortcut-inj π inj a
    ρ : Fin _ → Fin _
    ρ y = tr i j (π y)
    ρinj : Injective _≡_ _≡_ ρ
    ρinj e' = inj (tr-inj i j ij e')
    gapa : ∀ p → p < suc k' → iter p π i ≡ a → ⊥
    gapa p lt = inj-gap inj nr p (suc k') lt (ℕP.n<1+n _)
    agree : ∀ m → m ≤ k' → iter m ρ₁ i ≡ iter m π i
    agree zero    _ = refl
    agree (suc m) h =
      trans (cong ρ₁ (agree m (ℕP.≤-trans (ℕP.n≤1+n m) h)))
            (sc-miss π a (iter m π i) (gapa m (s≤s (ℕP.≤-trans (ℕP.n≤1+n m) h)))
                                      (gapa (suc m) (s≤s h)))
    reachj : iter (suc k') ρ₁ i ≡ j
    reachj = trans (cong ρ₁ (agree k' ℕP.≤-refl))
               (trans (sc-hit π a (iter k' π i) (gapa k' (ℕP.n<1+n _)) refl) hk)
    nr1 : NR ρ₁ i (suc k')
    nr1 m lt e' = nr m (ℕP.m<n⇒m<1+n lt) (trans (sym (agree (suc m) (ℕP.≤-pred lt))) e')
    IH : cycles (λ y → tr i j (ρ₁ y)) ≡ cycles ρ₁ + 1
    IH = split-step k' ρ₁inj i j ij reachj nr1
    c1 : cycles ρ₁ ≡ cycles π + 1
    c1 = cycles-shortcut π inj a nfa
    ρa : ρ a ≡ i
    ρa = trans (cong (tr i j) hk) (tr-j i j j (sy ij) refl)
    nρa : ρ a ≡ a → ⊥
    nρa h = nai (trans (sym h) ρa)
    pt2 : ∀ y → tr i j (ρ₁ y) ≡ sc ρ a y
    pt2 y = trans (cong (tr i j) (trans (sc-swap π inj a nfa y) (cong (λ t → tr a t (π y)) hk)))
              (trans (sym (tr-conj a i j nai naj ij (π y)))
                (sym (trans (sc-swap ρ ρinj a nρa y) (cong (λ t → tr a t (tr i j (π y))) ρa))))
    total : cycles ρ + 1 ≡ (cycles π + 1) + 1
    total = trans (sym (cycles-shortcut ρ ρinj a nρa))
              (trans (sym (cycles-cong pt2)) (trans IH (cong (_+ 1) c1)))

-- A first return to i, or none.
find-return : (π : Fin n → Fin n) (i : Fin n) (m : ℕ) → (∃ λ d → suc d < m × iter (suc d) π i ≡ i) ⊎ NR π i m
find-return π i zero = inj₂ (λ d lt → ⊥-elim (ℕP.n≮0 lt))
find-return π i (suc zero) = inj₂ (λ d lt → ⊥-elim (ℕP.n≮0 (ℕP.≤-pred lt)))
find-return π i (suc (suc m)) with find-return π i (suc m)
... | inj₁ (d , lt , e) = inj₁ (d , ℕP.m<n⇒m<1+n lt , e)
... | inj₂ nr = go (iter (suc m) π i FP.≟ i)
  where
    go : Dec (iter (suc m) π i ≡ i) → _
    go (yes e) = inj₁ (m , ℕP.n<1+n _ , e)
    go (no ne) = inj₂ (λ d lt e' → step d (ℕP.m<1+n⇒m<n∨m≡n lt) e')
      where
        step : ∀ d → suc d < suc m ⊎ suc d ≡ suc m → iter (suc d) π i ≡ i → ⊥
        step d (inj₁ lt') e' = nr d lt' e'
        step d (inj₂ eq) e' = ne (subst (λ t → iter t π i ≡ i) eq e')

minimal : (π : Fin n → Fin n) (i j : Fin n) → (i ≡ j → ⊥) → Reach π i j →
          ∃ λ k → iter (suc k) π i ≡ j × NR π i (suc k)
minimal {n} π i j ij (m₀ , e₀) = <-rec P step m₀ e₀
  where
    P : ℕ → Set
    P m = iter m π i ≡ j → ∃ λ k → iter (suc k) π i ≡ j × NR π i (suc k)
    step : ∀ m → (∀ {m'} → m' < m → P m') → P m
    step zero    ih e = ⊥-elim (ij e)
    step (suc m') ih e with find-return π i (suc m')
    ... | inj₂ nr = m' , e , nr
    ... | inj₁ (d , lt , er) with le-gap (suc d) m' (ℕP.≤-pred lt)
    ...   | r' , mp = ih {suc r'} lt' chain
      where
        lt' : suc r' < suc m'
        lt' = s≤s (subst (r' <_) (sym mp) (ℕP.m<n+m r' (s≤s z≤n)))
        eqn : suc m' ≡ suc r' + suc d
        eqn = cong suc (trans mp (ℕP.+-comm (suc d) r'))
        chain : iter (suc r') π i ≡ j
        chain = trans (sym (cong (iter (suc r') π) er))
                  (trans (sym (iter-+ (suc r') (suc d) π i))
                    (trans (cong (λ t → iter t π i) (sym eqn)) e))

cycles-tr-split : (π : Fin n → Fin n) → Injective _≡_ _≡_ π → (i j : Fin n) → (i ≡ j → ⊥) → Reach π i j →
                  cycles (λ y → tr i j (π y)) ≡ cycles π + 1
cycles-tr-split π inj i j ij r with minimal π i j ij r
... | k , e , nr = split-step k inj i j ij e nr

-- If j is outside the orbit of i, the orbit of i under tr i j ∘ π contains j.
reach-merged : (π : Fin n → Fin n) → Injective _≡_ _≡_ π → (i j : Fin n) → (Reach π i j → ⊥) →
               Reach (λ y → tr i j (π y)) i j
reach-merged {n} π inj i j nr with periodic inj i
... | d , _ , per with agree-or d
  where
    ρ : Fin n → Fin n
    ρ y = tr i j (π y)
    agree-or : ∀ k → iter k ρ i ≡ iter k π i ⊎ Reach ρ i j
    agree-or zero = inj₁ refl
    agree-or (suc k) with agree-or k
    ... | inj₂ r = inj₂ r
    ... | inj₁ e with tc i j (iter (suc k) π i)
    ...   | at-i p = inj₂ (suc k , trans (cong (λ t → tr i j (π t)) e) (tr-i i j _ p))
    ...   | at-j _ q = ⊥-elim (nr (suc k , q))
    ...   | other p q = inj₁ (trans (cong (λ t → tr i j (π t)) e) (tr-o i j _ p q))
... | inj₂ r = r
... | inj₁ e = suc d , trans (cong (λ t → tr i j (π t)) e) (tr-i i j _ per)

cycles-tr-merge : (π : Fin n → Fin n) → Injective _≡_ _≡_ π → (i j : Fin n) → (i ≡ j → ⊥) → (Reach π i j → ⊥) →
                  cycles (λ y → tr i j (π y)) + 1 ≡ cycles π
cycles-tr-merge π inj i j ij nr =
  trans (sym (cycles-tr-split ρ ρinj i j ij (reach-merged π inj i j nr))) (cycles-cong (λ y → tr-inv i j ij (π y)))
  where
    ρ : _ → _
    ρ y = tr i j (π y)
    ρinj : Injective _≡_ _≡_ ρ
    ρinj e = inj (tr-inj i j ij e)

------------------------------------------------------------------------
-- Multiplication on the right: π ∘ tr i j = tr (π i) (π j) ∘ π.

tr-nat : (π : Fin n → Fin n) → Injective _≡_ _≡_ π → (i j : Fin n) → ∀ y →
         π (tr i j y) ≡ tr (π i) (π j) (π y)
tr-nat π inj i j y with tc i j y
... | at-i p = trans (cong π (tr-i i j y p))
                 (sym (tr-i (π i) (π j) (π y) (cong π p)))
... | at-j p q = trans (cong π (tr-j i j y p q))
                   (sym (tr-j (π i) (π j) (π y) (λ e → p (inj e)) (cong π q)))
... | other p q = trans (cong π (tr-o i j y p q))
                    (sym (tr-o (π i) (π j) (π y) (λ e → p (inj e)) (λ e → q (inj e))))

reach-shift : (π : Fin n → Fin n) → Injective _≡_ _≡_ π → (i j : Fin n) →
              Reach π (π i) (π j) → Reach π i j
reach-shift π inj i j (m , e) = m , inj (trans (iter-comm π 1 m i) e)

reach-unshift : (π : Fin n → Fin n) (i j : Fin n) → Reach π i j → Reach π (π i) (π j)
reach-unshift π i j (m , e) = m , trans (sym (iter-comm π 1 m i)) (cong π e)

cycles-tr-split-right : (π : Fin n → Fin n) → Injective _≡_ _≡_ π → (i j : Fin n) → (i ≡ j → ⊥) → Reach π i j →
                        cycles (λ y → π (tr i j y)) ≡ cycles π + 1
cycles-tr-split-right π inj i j ij r =
  trans (cycles-cong (tr-nat π inj i j))
        (cycles-tr-split π inj (π i) (π j) (λ e → ij (inj e)) (reach-unshift π i j r))

cycles-tr-merge-right : (π : Fin n → Fin n) → Injective _≡_ _≡_ π → (i j : Fin n) → (i ≡ j → ⊥) → (Reach π i j → ⊥) →
                        cycles (λ y → π (tr i j y)) + 1 ≡ cycles π
cycles-tr-merge-right π inj i j ij nr =
  trans (cong (_+ 1) (cycles-cong (tr-nat π inj i j)))
        (cycles-tr-merge π inj (π i) (π j) (λ e → ij (inj e)) (λ r → nr (reach-shift π inj i j r)))
