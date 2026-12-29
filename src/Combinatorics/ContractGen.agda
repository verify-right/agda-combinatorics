{-# OPTIONS --safe --without-K #-}

-- A contraction to closed words, read off a valid system.
--
-- Scan for a dart whose partner is absent from its word.  If there is none, every
-- word is closed and `CappedLoops.traced-all` supplies the trace; the certificate
-- is reflexive.  Otherwise closure of the system puts the partner on a different
-- word.  Permute the two words to the front, rotate each dart to the front (the
-- second rotation swaps the words out and back), and merge to `B ++ A`.  Each
-- `CappedSteps.valid-step` keeps validity.  The dart count drops by two, so
-- recursion on that count reaches a closed system.  The component count `c` is
-- the length of the terminal word list.

open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)

module Combinatorics.ContractGen {N : ℕ} (fl : Fin N → Fin N)
  (fl-inv : ∀ d → fl (fl d) ≡ d) (fl-free : ∀ d → fl d ≢ d) where

open import Data.Empty using (⊥; ⊥-elim)
open import Data.Fin.Properties using (_≟_)
open import Data.List.Base using (List; []; _∷_; _++_; length)
open import Data.List.Membership.Propositional using (_∈_; _∉_)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ˡ; ∈-++⁺ʳ; ∈-++⁻; ∈-∃++)
open import Data.List.Membership.DecPropositional (_≟_ {N}) using (_∈?_)
open import Data.List.Properties using (length-++)
open import Data.List.Relation.Unary.All using (All; lookup) renaming ([] to []ᵃ; _∷_ to _∷ᵃ_)
open import Data.List.Relation.Unary.Any using (Any; here; there)
open import Data.List.Relation.Unary.Unique.Propositional using (Unique)
open import Data.List.Relation.Binary.Permutation.Propositional
  using (_↭_)
  renaming (refl to ↭refl; prep to ↭prep; swap to ↭swap; trans to ↭trans)
open import Data.List.Relation.Binary.Permutation.Propositional.Properties
  using (↭-length)
open import Data.Nat.Base using (_+_; _<_; _≤_; zero; suc; s≤s)
open import Data.Nat.Induction using (<-wellFounded)
open import Data.Nat.Properties using (+-comm; +-assoc; +-suc; +-identityʳ; n≤1+n)
open import Data.Nat.Tactic.RingSolver using (solve-∀)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Induction.WellFounded using (Acc; acc)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong; subst)
import Relation.Binary.PropositionalEquality as ≡
open ≡.≡-Reasoning
open import Relation.Binary.Construct.Closure.ReflexiveTransitive using (ε; _◅_; _◅◅_)
open import Relation.Nullary using (¬_; Dec; yes; no)
open import Combinatorics.CappedPerm {N} using (Sys; concat-↭)
open import Combinatorics.CappedSteps fl fl-inv fl-free
  using (Step; Contracts; perm; rot; merge; valid-step)
open import Combinatorics.CappedSystem fl fl-inv fl-free using (Valid; module Valid; darts)
open import Combinatorics.CappedLoops fl fl-inv fl-free using (Traced; traced-all)
open import Combinatorics.MatchedReduction {Fin N} _≟_ fl fl-inv fl-free using (Closed)
open import Combinatorics.WordKit {N} using (uniq-++)

------------------------------------------------------------------------
-- One open dart, or local closure of every word

scan : ∀ full w → Dec (Any (λ d → fl d ∉ full) w)
scan full [] = no (λ ())
scan full (d ∷ w) with fl d ∈? full
... | no ¬h = yes (here ¬h)
... | yes hd with scan full w
...   | yes a = yes (there a)
...   | no ¬a = no λ where
          (here ¬h) → ¬h hd
          (there a) → ¬a a

closed-of : ∀ full w → ¬ Any (λ d → fl d ∉ full) w → All (λ d → fl d ∈ full) w
closed-of full [] ¬a = []ᵃ
closed-of full (d ∷ w) ¬a with fl d ∈? full
... | yes h = h ∷ᵃ closed-of full w (λ q → ¬a (there q))
... | no ¬h = ⊥-elim (¬a (here ¬h))

to-mem : ∀ {w} {P : Fin N → Set} → Any P w → Σ (Fin N) (λ d → d ∈ w × P d)
to-mem (here p) = _ , here refl , p
to-mem (there a) with to-mem a
... | d , h , p = d , there h , p

-- the open word is brought to the front
Found : Sys → Set
Found Ls = Σ (List (Fin N)) (λ w → Σ Sys (λ rest → Σ (Fin N) (λ d →
           Ls ↭ w ∷ rest × d ∈ w × fl d ∉ w)))

find : ∀ Ls → All (λ w → All (λ d → fl d ∈ w) w) Ls ⊎ Found Ls
find [] = inj₁ []ᵃ
find (w ∷ Ls) with scan w w
... | yes a = inj₂ (front a)
  where
  front : Any (λ d → fl d ∉ w) w → Found (w ∷ Ls)
  front a with to-mem a
  ... | d , h , ¬f = w , Ls , d , ↭refl , h , ¬f
... | no ¬a = extend (find Ls)
  where
  extend : All (λ w → All (λ d → fl d ∈ w) w) Ls ⊎ Found Ls →
           All (λ w → All (λ d → fl d ∈ w) w) (w ∷ Ls) ⊎ Found (w ∷ Ls)
  extend (inj₁ cs) = inj₁ (closed-of w w ¬a ∷ᵃ cs)
  extend (inj₂ (w2 , rest , d , p , h , ¬f)) =
    inj₂ (w2 , w ∷ rest , d , ↭trans (↭prep w p) (↭swap w w2 ↭refl) , h , ¬f)

-- the word containing a dart, brought to the front
row-of : ∀ {d} (Ls : Sys) → d ∈ darts Ls →
         Σ (List (Fin N)) (λ w → Σ Sys (λ rest → Ls ↭ w ∷ rest × d ∈ w))
row-of [] ()
row-of (w ∷ Ls) h with ∈-++⁻ w h
... | inj₁ hw = w , Ls , ↭refl , hw
... | inj₂ hL with row-of Ls hL
... | w2 , rest , p , hw =
    w2 , w ∷ rest , ↭trans (↭prep w p) (↭swap w w2 ↭refl) , hw

------------------------------------------------------------------------
-- Length: rotation and permutation keep the dart count; merge drops two

len-≡ : ∀ {As Bs} → As ≡ Bs → length (darts As) ≡ length (darts Bs)
len-≡ refl = refl

len-↭ : ∀ {As Bs} → As ↭ Bs → length (darts As) ≡ length (darts Bs)
len-↭ p = ↭-length (concat-↭ p)

len-rot : ∀ P Z Rest → length (darts ((P ++ Z) ∷ Rest)) ≡ length (darts ((Z ++ P) ∷ Rest))
len-rot P Z Rest = begin
  length (darts ((P ++ Z) ∷ Rest)) ≡⟨ length-++ (P ++ Z) ⟩
  length (P ++ Z) + lr             ≡⟨ cong (_+ lr) (length-++ P) ⟩
  (length P + length Z) + lr       ≡⟨ cong (_+ lr) (+-comm (length P) (length Z)) ⟩
  (length Z + length P) + lr       ≡⟨ cong (_+ lr) (sym (length-++ Z)) ⟩
  length (Z ++ P) + lr             ≡⟨ sym (length-++ (Z ++ P)) ⟩
  length (darts ((Z ++ P) ∷ Rest)) ∎
  where
  lr = length (darts Rest)

two : ℕ
two = suc (suc zero)

+2 : ∀ b → b + two ≡ suc (suc b)
+2 b = trans (+-suc b (suc zero)) (cong suc (trans (+-suc b zero) (cong suc (+-identityʳ b))))

-- the two removed darts: |B| + |A| + |R| + 2 = (|A| + 1) + (|B| + 1 + |R|)
plus2 : ∀ b a r → ((b + a) + r) + two ≡ suc a + (suc b + r)
plus2 b a r = begin
  ((b + a) + r) + two ≡⟨ +-assoc (b + a) r two ⟩
  (b + a) + (r + two) ≡⟨ cong (_+ (r + two)) (+-comm b a) ⟩
  (a + b) + (r + two) ≡⟨ +-assoc a b (r + two) ⟩
  a + (b + (r + two)) ≡⟨ cong (a +_) (cong (b +_) (+-comm r two)) ⟩
  a + (b + (two + r)) ≡⟨ cong (a +_) (sym (+-assoc b two r)) ⟩
  a + ((b + two) + r) ≡⟨ cong (λ z → a + (z + r)) (+2 b) ⟩
  a + (suc (suc b) + r) ≡⟨ shift a b r ⟩
  suc a + (suc b + r) ∎
  where
  shift : ∀ a b r → a + (suc (suc b) + r) ≡ suc a + (suc b + r)
  shift = solve-∀

len-merge′ : ∀ x A B Rest →
             length (darts ((B ++ A) ∷ Rest)) + two ≡
             length (darts ((x ∷ A) ∷ (fl x ∷ B) ∷ Rest))
len-merge′ x A B Rest = goal
  where
  open ≡.≡-Reasoning
  lr = length (darts Rest)
  la = length A
  lb = length B
  goal = begin
    length (darts ((B ++ A) ∷ Rest)) + two
      ≡⟨ cong (_+ two) (length-++ (B ++ A)) ⟩
    (length (B ++ A) + lr) + two
      ≡⟨ cong (λ z → (z + lr) + two) (length-++ B) ⟩
    ((lb + la) + lr) + two
      ≡⟨ plus2 lb la lr ⟩
    suc la + (suc lb + lr)
      ≡⟨ cong (suc la +_) (sym (length-++ (fl x ∷ B))) ⟩
    suc la + length ((fl x ∷ B) ++ darts Rest)
      ≡⟨ sym (length-++ (x ∷ A)) ⟩
    length ((x ∷ A) ++ ((fl x ∷ B) ++ darts Rest))
      ∎

m<+two : ∀ m → m < m + two
m<+two m = subst (suc m ≤_) (sym (+2 m)) (s≤s (n≤1+n m))

m<+2 : ∀ {m n} → m + two ≡ n → m < n
m<+2 {m} eq = subst (m <_) eq (m<+two m)

------------------------------------------------------------------------
-- Closed rows from a finished scan

rows-closed : ∀ {Ls} → Valid Ls → All (λ w → All (λ d → fl d ∈ w) w) Ls → All Closed Ls
rows-closed {[]} _ []ᵃ = []ᵃ
rows-closed {w ∷ Ls} V (aw ∷ᵃ as) = row ∷ᵃ rows-closed Vtail as
  where
  open Valid V
  sp : Unique w × Unique (darts Ls) × (∀ {z} → z ∈ w → z ∈ darts Ls → ⊥)
  sp = uniq-++ w (darts Ls) uniq
  row : Closed w
  row = record { uniq = proj₁ sp ; clos = λ h → lookup aw h }
  closR : ∀ {d} → d ∈ darts Ls → fl d ∈ darts Ls
  closR {d} h with ∈-++⁻ w (clos (∈-++⁺ʳ w h))
  ... | inj₂ hf = hf
  ... | inj₁ hw = ⊥-elim (proj₂ (proj₂ sp) (subst (_∈ w) (fl-inv d) (lookup aw hw)) h)
  Vtail : Valid Ls
  Vtail = record { uniq = proj₁ (proj₂ sp) ; clos = closR }

------------------------------------------------------------------------
-- One merge, in the order B ++ A

record Cut (Ls : Sys) : Set where
  constructor cut
  field
    Ms : Sys
    steps : Contracts Ls Ms
    ok : Valid Ms
    fewer : length (darts Ms) < length (darts Ls)

rot-to : ∀ {w Rest} P Z → w ≡ P ++ Z → Step (w ∷ Rest) ((Z ++ P) ∷ Rest)
rot-to P Z eq = subst (λ w′ → Step (w′ ∷ _) ((Z ++ P) ∷ _)) (sym eq) (rot P Z _)

open-cut : ∀ {Ls} → Valid Ls → Found Ls → Cut Ls
open-cut {Ls} V (wX , rest0 , x , pX , x∈ , ¬fx) = cut S6 (t1 ◅ t2 ◅ t3 ◅ t4 ◅ t5 ◅ t6 ◅ ε) V6 (m<+2 fewer)
  where
  V1 : Valid (wX ∷ rest0)
  V1 = valid-step (perm pX) V
  fl∈ : fl x ∈ darts (wX ∷ rest0)
  fl∈ = Valid.clos V1 (∈-++⁺ˡ x∈)
  fl∈rest : fl x ∈ darts rest0
  fl∈rest with ∈-++⁻ wX fl∈
  ... | inj₁ bad = ⊥-elim (¬fx bad)
  ... | inj₂ ok = ok
  pack : Σ (List (Fin N)) (λ w → Σ Sys (λ rest → rest0 ↭ w ∷ rest × fl x ∈ w))
  pack = row-of rest0 fl∈rest
  wY : List (Fin N)
  wY = proj₁ pack
  rest : Sys
  rest = proj₁ (proj₂ pack)
  pY : rest0 ↭ wY ∷ rest
  pY = proj₁ (proj₂ (proj₂ pack))
  y∈ : fl x ∈ wY
  y∈ = proj₂ (proj₂ (proj₂ pack))
  p1 : Ls ↭ wX ∷ wY ∷ rest
  p1 = ↭trans pX (↭prep wX pY)
  splitX : Σ (List (Fin N)) (λ P → Σ (List (Fin N)) (λ A0 → wX ≡ P ++ x ∷ A0))
  splitX = ∈-∃++ x∈
  P : List (Fin N)
  P = proj₁ splitX
  A0 : List (Fin N)
  A0 = proj₁ (proj₂ splitX)
  eqX : wX ≡ P ++ x ∷ A0
  eqX = proj₂ (proj₂ splitX)
  splitY : Σ (List (Fin N)) (λ Q → Σ (List (Fin N)) (λ B0 → wY ≡ Q ++ fl x ∷ B0))
  splitY = ∈-∃++ y∈
  Q : List (Fin N)
  Q = proj₁ splitY
  B0 : List (Fin N)
  B0 = proj₁ (proj₂ splitY)
  eqY : wY ≡ Q ++ fl x ∷ B0
  eqY = proj₂ (proj₂ splitY)
  headX : List (Fin N)
  headX = (x ∷ A0) ++ P
  headY : List (Fin N)
  headY = (fl x ∷ B0) ++ Q
  S1 = wX ∷ wY ∷ rest
  S2 = headX ∷ wY ∷ rest
  S3 = wY ∷ headX ∷ rest
  S4 = headY ∷ headX ∷ rest
  S5 = headX ∷ headY ∷ rest
  Ax = A0 ++ P
  Bx = B0 ++ Q
  S6 = (Bx ++ Ax) ∷ rest
  t1 : Step Ls S1
  t1 = perm p1
  t2 : Step S1 S2
  t2 = rot-to P (x ∷ A0) eqX
  t3 : Step S2 S3
  t3 = perm (↭swap headX wY ↭refl)
  t4 : Step S3 S4
  t4 = rot-to Q (fl x ∷ B0) eqY
  t5 : Step S4 S5
  t5 = perm (↭swap headY headX ↭refl)
  t6 : Step S5 S6
  t6 = merge x Ax Bx rest
  V6 : Valid S6
  V6 = valid-step t6 (valid-step t5 (valid-step t4 (valid-step t3 (valid-step t2 (valid-step t1 V)))))
  len05 : length (darts S5) ≡ length (darts Ls)
  len05 = begin
    length (darts S5)                         ≡⟨ sym (len-↭ (↭swap {xs = rest} headY headX (↭refl {xs = rest}))) ⟩
    length (darts S4)                         ≡⟨ sym (len-rot Q (fl x ∷ B0) (headX ∷ rest)) ⟩
    length (darts ((Q ++ fl x ∷ B0) ∷ headX ∷ rest))
                                              ≡⟨ sym (len-≡ (cong (λ w → w ∷ headX ∷ rest) eqY)) ⟩
    length (darts S3)                         ≡⟨ sym (len-↭ (↭swap {xs = rest} headX wY (↭refl {xs = rest}))) ⟩
    length (darts S2)                         ≡⟨ sym (len-rot P (x ∷ A0) (wY ∷ rest)) ⟩
    length (darts ((P ++ x ∷ A0) ∷ wY ∷ rest))
                                              ≡⟨ sym (len-≡ (cong (λ w → w ∷ wY ∷ rest) eqX)) ⟩
    length (darts S1)                         ≡⟨ sym (len-↭ p1) ⟩
    length (darts Ls)                         ∎
  fewer : length (darts S6) + two ≡ length (darts Ls)
  fewer = trans (len-merge′ x Ax Bx rest) len05

------------------------------------------------------------------------
-- Recurse on the number of darts.  `c` is the terminal length.

record Generated (Ls : Sys) : Set where
  constructor gen
  field
    Ms : Sys
    steps : Contracts Ls Ms
    n : ℕ
    traced : Traced Ms n
    c : ℕ
    c-length : c ≡ length Ms

go : ∀ n → Acc _<_ n → ∀ {Ls} → length (darts Ls) ≡ n → Valid Ls → Generated Ls
go n (acc rs) {Ls} refl V with find Ls
... | inj₁ cl =
  let n′ , t = traced-all (rows-closed V cl)
  in gen Ls ε n′ t (length Ls) refl
... | inj₂ hit with open-cut V hit
... | cut Ms steps ok fewer =
  let D = go (length (darts Ms)) (rs fewer) refl ok
  in gen (Generated.Ms D) (steps ◅◅ Generated.steps D) (Generated.n D) (Generated.traced D)
         (length (Generated.Ms D)) refl

-- a valid system contracts to closed traced words
generated : ∀ {Ls} → Valid Ls → Generated Ls
generated {Ls} V = go (length (darts Ls)) (<-wellFounded (length (darts Ls))) refl V
