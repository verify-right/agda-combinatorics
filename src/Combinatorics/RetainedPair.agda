{-# OPTIONS --safe --without-K #-}

-- One retained-pair merge on a genus map, with the same boundary and dart set.
--
-- Choose a dart x at vertex i whose partner y = fl x lies at a different vertex j.
-- Rotate the two rows to x ∷ A and y ∷ B, then replace them by [] and x ∷ y ∷ A ++ B.
-- Both darts stay in the merged row. An Euler contraction that deleted the pair would
-- drop those two darts; this replacement does not.
--
-- A test valuation F on the new rows pulls back to the old rows by
-- F′(x) = ev(A)⁻¹ and F′(y) = ev(A), and F′ = F elsewhere. The rotated old values
-- are then ε and ev(A) · ev(B), which are the new row values. The unrotated old
-- values are conjugates of these by the moved prefixes (`CappedOrigin.ev-rot`).
-- In a `Decomposes` derivation each conjugator a at those two indices is replaced
-- by a · prefix (`CappedAssembly.conj-conj`). The index list and the boundary word
-- stay the same, so `CardLe.Genus` is preserved.
-- Related finite contraction principle: constantterm/gln, Contraction.lean, MergesTo.cons.
-- https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ForMathlib/Combinatorics/SurfaceMap/Contraction.lean

open import Data.Nat.Base using (ℕ)
open import Relation.Binary using (DecidableEquality)

module Combinatorics.RetainedPair (nN : ℕ) {E : Set} (_≟E_ : DecidableEquality E) where

open import Algebra using (Group)
open import Data.Bool.Base using (Bool; true; false; not)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Fin.Properties using () renaming (_≟_ to _≟N_)
open import Data.List.Base using (List; []; _∷_; _++_; allFin)
open import Data.List.Relation.Binary.Permutation.Propositional using (_↭_; ↭⇒↭ₛ′; ↭-trans; ↭-sym; ↭-reflexive; prep)
open import Data.List.Relation.Binary.Permutation.Propositional.Properties using (∈-resp-↭; ++-comm; ++⁺; shift)
import Data.List.Relation.Binary.Permutation.Setoid.Properties as PSP
import Data.List.Relation.Unary.Unique.Propositional.Properties as UP
open import Relation.Binary.PropositionalEquality using (setoid; isEquivalence)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.All using () renaming (lookup to all-lookup)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.List.Relation.Unary.Any.Properties using (++⁻)
open import Data.List.Relation.Unary.AllPairs using ([]; head)
open import Data.List.Relation.Unary.Unique.Propositional using (Unique)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂; ∃-syntax)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Function.Base using (_∘_)
open import Level using (0ℓ)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst)
open import Relation.Nullary using (Dec; yes; no)

open import Combinatorics.CardLe nN _≟E_ using (Dart; fl; fl-fl; _≟D_; Genus; wordG; module Genus)
open import Combinatorics.CappedAssembly using (conj-conj; conj-cong; conj-ε-left; Decomposes-cong)
open import Combinatorics.CappedOrigin using (ev; ev-rot)
open import Combinatorics.ClusterMerge using (module Stage)
open import Combinatorics.Quasimorphism using (conj; Decomposes; module Decomposes)

open Stage nN using (N)

------------------------------------------------------------------------
-- One merge

module One
  (M : N → List Dart) (out : List Dart) (γ : ℕ)
  (U : ∀ v → Unique (M v))
  (g : Genus M out γ)
  (i j : N) (i≢j : i ≢ j)
  (x : Dart)
  (P Z Q W : List Dart)
  (i-eq : M i ≡ P ++ x ∷ Z)
  (j-eq : M j ≡ Q ++ fl x ∷ W)
  where

  open Genus g using (uniq; leg)

  y : Dart
  y = fl x

  A : List Dart
  A = Z ++ P

  B : List Dart
  B = W ++ Q

  -- i is emptied; j receives the rotated rows with the pair retained at the front.
  M′ : N → List Dart
  M′ k with k ≟N i
  ... | yes _ = []
  ... | no _ with k ≟N j
  ... | yes _ = x ∷ y ∷ A ++ B
  ... | no _ = M k

  -- Names: i joins j, every other name stays.
  fN : N → N
  fN k with k ≟N i
  ... | yes _ = j
  ... | no _ = k

  M′i : M′ i ≡ []
  M′i with i ≟N i
  ... | yes _ = refl
  ... | no ¬i = ⊥-elim (¬i refl)

  M′j : M′ j ≡ x ∷ y ∷ A ++ B
  M′j with j ≟N i
  ... | yes eq = ⊥-elim (i≢j (sym eq))
  ... | no _ with j ≟N j
  ... | yes _ = refl
  ... | no ¬j = ⊥-elim (¬j refl)

  rows-stay : ∀ {k} → k ≢ i → k ≢ j → M′ k ≡ M k
  rows-stay {k} ki kj with k ≟N i
  ... | yes eq = ⊥-elim (ki eq)
  ... | no _ with k ≟N j
  ... | yes eq = ⊥-elim (kj eq)
  ... | no _ = refl

  fN-i : fN i ≡ j
  fN-i with i ≟N i
  ... | yes _ = refl
  ... | no ¬i = ⊥-elim (¬i refl)

  fN-stay : ∀ {k} → k ≢ i → fN k ≡ k
  fN-stay {k} ki with k ≟N i
  ... | yes eq = ⊥-elim (ki eq)
  ... | no _ = refl

  fN-j : fN j ≡ j
  fN-j = fN-stay (λ eq → i≢j (sym eq))

  x≢y : x ≢ y
  x≢y eq = bad (cong proj₂ eq)
    where
    bad : ∀ {b : Bool} → b ≡ not b → ⊥
    bad {true} ()
    bad {false} ()

  y-x : fl y ≡ x
  y-x = fl-fl x

  ------------------------------------------------------------------------

  private
    uniq-↭ : ∀ {l l′ : List Dart} → l ↭ l′ → Unique l → Unique l′
    uniq-↭ p = PSP.Unique-resp-↭ (setoid Dart) (↭⇒↭ₛ′ isEquivalence p)

    rot-i′ : M i ↭ x ∷ A
    rot-i′ = ↭-trans (↭-reflexive i-eq) (++-comm P (x ∷ Z))

    rot-j′ : M j ↭ y ∷ B
    rot-j′ = ↭-trans (↭-reflexive j-eq) (++-comm Q (y ∷ W))

  merge-↭ : M i ++ M j ↭ M′ j
  merge-↭ = ↭-trans (++⁺ rot-i′ rot-j′)
    (↭-trans (prep x (shift y A B)) (↭-reflexive (sym M′j)))

  unique′ : ∀ v → Unique (M′ v)
  unique′ v with v ≟N i
  ... | yes _ = []
  ... | no _ with v ≟N j
  ... | yes _ = uniq-↭ (↭-trans merge-↭ (↭-reflexive M′j))
    (UP.++⁺ (U i) (U j) (λ { (mi , mj) → i≢j (uniq mi mj) }))
  ... | no _ = U v

  -- A new occurrence has a unique old row, mapped to its current row.
  origin : ∀ {v d} → d ∈ M′ v → ∃[ u ] (d ∈ M u × fN u ≡ v)
  origin {v} md with v ≟N i
  ... | yes _ = ⊥-elim (bad md)
    where
    bad : ∀ {d : Dart} → d ∈ [] → ⊥
    bad ()
  ... | no vi with v ≟N j
  ... | no _ = v , md , fN-stay vi
  ... | yes eq = split (++⁻ (M i) (∈-resp-↭ (↭-sym (↭-trans merge-↭ (↭-reflexive M′j))) md))
    where
    split : ∀ {d} → d ∈ M i ⊎ d ∈ M j → ∃[ u ] (d ∈ M u × fN u ≡ v)
    split (inj₁ a) = i , a , trans fN-i (sym eq)
    split (inj₂ b) = j , b , trans fN-j (sym eq)

  x∈i : x ∈ M i
  x∈i = ∈-resp-↭ (↭-sym rot-i′) (here refl)

  y∈j : y ∈ M j
  y∈j = ∈-resp-↭ (↭-sym rot-j′) (here refl)

  A∈i : ∀ {d} → d ∈ A → d ∈ M i
  A∈i m = ∈-resp-↭ (↭-sym rot-i′) (there m)

  B∈j : ∀ {d} → d ∈ B → d ∈ M j
  B∈j m = ∈-resp-↭ (↭-sym rot-j′) (there m)

  x∉A : x ∈ A → ⊥
  x∉A m = all-lookup (head (uniq-↭ rot-i′ (U i))) m refl

  y∉B : y ∈ B → ⊥
  y∉B m = all-lookup (head (uniq-↭ rot-j′ (U j))) m refl

  x∉B : x ∈ B → ⊥
  x∉B m = i≢j (uniq x∈i (B∈j m))

  y∉A : y ∈ A → ⊥
  y∉A m = i≢j (uniq (A∈i m) y∈j)

  -- Pullback of a valuation

  module Pull (G : Group 0ℓ 0ℓ) (f : Dart → Group.Carrier G)
              (hf : ∀ d → Group._≈_ G (f (fl d)) (Group._⁻¹ G (f d))) where
    open Group G renaming (Carrier to G₀; _∙_ to _*_; _⁻¹ to inv; refl to ≈refl; sym to ≈sym; trans to ≈trans; reflexive to ≈refl≡)
    open import Algebra.Properties.Group G using (⁻¹-involutive)
    open import Relation.Binary.Reasoning.Setoid (Group.setoid G)

    f′ : Dart → G₀
    f′ d with d ≟D x
    ... | yes _ = inv (wordG G f A)
    ... | no _ with d ≟D y
    ... | yes _ = wordG G f A
    ... | no _ = f d

    f′x : f′ x ≡ inv (wordG G f A)
    f′x with x ≟D x
    ... | yes _ = refl
    ... | no ¬x = ⊥-elim (¬x refl)

    f′y : f′ y ≡ wordG G f A
    f′y with y ≟D x
    ... | yes eq = ⊥-elim (x≢y (sym eq))
    ... | no _ with y ≟D y
    ... | yes _ = refl
    ... | no ¬y = ⊥-elim (¬y refl)

    f′-else : ∀ {d} → d ≢ x → d ≢ y → f′ d ≡ f d
    f′-else {d} nx ny with d ≟D x
    ... | yes eq = ⊥-elim (nx eq)
    ... | no _ with d ≟D y
    ... | yes eq = ⊥-elim (ny eq)
    ... | no _ = refl

    word≡ : ∀ l → (∀ {d} → d ∈ l → f′ d ≡ f d) → wordG G f′ l ≡ wordG G f l
    word≡ [] _ = refl
    word≡ (d ∷ l) h = cong₂ _*_ (h (here refl)) (word≡ l (λ m → h (there m)))

    f′A : ∀ {d} → d ∈ A → f′ d ≡ f d
    f′A {d} m = f′-else (λ eq → x∉A (subst (_∈ A) eq m)) (λ eq → y∉A (subst (_∈ A) eq m))

    f′B : ∀ {d} → d ∈ B → f′ d ≡ f d
    f′B {d} m = f′-else (λ eq → x∉B (subst (_∈ B) eq m)) (λ eq → y∉B (subst (_∈ B) eq m))

    wordA : wordG G f′ A ≡ wordG G f A
    wordA = word≡ A f′A

    wordB : wordG G f′ B ≡ wordG G f B
    wordB = word≡ B f′B

    out-x : ∀ {d} → d ∈ out → d ≡ x → ⊥
    out-x {d} m eq = leg m (subst (_∈ M j) (sym (cong fl eq)) y∈j)

    out-y : ∀ {d} → d ∈ out → d ≡ y → ⊥
    out-y {d} m eq = leg m (subst (_∈ M i) (sym (trans (cong fl eq) y-x)) x∈i)

    f′out : ∀ {d} → d ∈ out → f′ d ≡ f d
    f′out {d} m = f′-else (out-x m) (out-y m)

    word-out : wordG G f′ out ≡ wordG G f out
    word-out = word≡ out f′out

    -- Flip law for the pullback.
    fl→x : ∀ {d} → fl d ≡ x → d ≡ y
    fl→x {d} eq = trans (sym (fl-fl d)) (cong fl eq)

    fl→y : ∀ {d} → fl d ≡ y → d ≡ x
    fl→y {d} eq = trans (sym (fl-fl d)) (trans (cong fl eq) y-x)

    hf′ : ∀ d → f′ (fl d) ≈ inv (f′ d)

    hf′ d = go (d ≟D x) (d ≟D y)
      where
      go : Dec (d ≡ x) → Dec (d ≡ y) → f′ (fl d) ≈ inv (f′ d)
      go (yes dx) _ rewrite dx | f′x | f′y = ≈sym (⁻¹-involutive (wordG G f A))
      go _ (yes refl) = ≈refl≡ (trans (cong f′ y-x) (trans f′x (sym (cong inv f′y))))
      go (no nx) (no ny) = ≈trans (≈refl≡ (f′-else (λ eq → ny (fl→x eq)) (λ eq → nx (fl→y eq))))
        (≈trans (hf d) (≈sym (≈refl≡ (cong inv (f′-else nx ny)))))

    Ev : List Dart → G₀
    Ev = ev G fl f′ hf′

    word-ev : ∀ l → wordG G f′ l ≡ Ev l
    word-ev [] = refl
    word-ev (d ∷ l) = cong (_*_ (f′ d)) (word-ev l)

    -- Rotated row at i evaluates to ε.
    rot-i : wordG G f′ (x ∷ A) ≈ Group.ε G
    rot-i = begin
      wordG G f′ (x ∷ A)                  ≡⟨⟩
      f′ x * wordG G f′ A                 ≡⟨ cong₂ _*_ f′x wordA ⟩
      inv (wordG G f A) * wordG G f A     ≈⟨ inverseˡ _ ⟩
      Group.ε G                           ∎

    word-++ : ∀ xs ys → wordG G f (xs ++ ys) ≈ wordG G f xs * wordG G f ys
    word-++ [] ys = ≈sym (identityˡ _)
    word-++ (d ∷ xs) ys = ≈trans (∙-congˡ (word-++ xs ys)) (≈sym (assoc _ _ _))

    -- Retained word x y A B evaluates to ev(A) · ev(B), by the flip law of F.
    merged-val : wordG G f (x ∷ y ∷ A ++ B) ≈ wordG G f A * wordG G f B
    merged-val = begin
      f x * (f y * wordG G f (A ++ B))     ≈⟨ ∙-congˡ (∙-congˡ (word-++ A B)) ⟩
      f x * (f y * (wordG G f A * wordG G f B))
                                           ≈⟨ ∙-congˡ (∙-congʳ (hf x)) ⟩
      f x * (inv (f x) * (wordG G f A * wordG G f B))
                                           ≈⟨ ≈sym (assoc _ _ _) ⟩
      (f x * inv (f x)) * (wordG G f A * wordG G f B)
                                           ≈⟨ ∙-congʳ (inverseʳ _) ⟩
      Group.ε G * (wordG G f A * wordG G f B)
                                           ≈⟨ identityˡ _ ⟩
      wordG G f A * wordG G f B            ∎

    rot-j : wordG G f′ (y ∷ B) ≈ wordG G f A * wordG G f B
    rot-j = begin
      f′ y * wordG G f′ B                  ≡⟨ cong₂ _*_ f′y wordB ⟩
      wordG G f A * wordG G f B            ∎


    prefix : ∀ T S → wordG G f′ (T ++ S) ≈ conj G (Ev T) (wordG G f′ (S ++ T))
    prefix T S = ≈trans (≈refl≡ (word-ev (T ++ S))) (≈sym (begin
      conj G (Ev T) (wordG G f′ (S ++ T))
         ≈⟨ conj-cong G ≈refl (≈trans (≈refl≡ (word-ev (S ++ T))) (ev-rot G fl f′ hf′ T S)) ⟩
      conj G (Ev T) (conj G (inv (Ev T)) (Ev (T ++ S)))
         ≈⟨ conj-conj G _ _ _ ⟩
      conj G (Ev T * inv (Ev T)) (Ev (T ++ S))
         ≈⟨ conj-cong G (inverseʳ _) ≈refl ⟩
      conj G ε (Ev (T ++ S)) ≈⟨ conj-ε-left G _ ⟩
      Ev (T ++ S) ∎))

    -- Transport a decomposition across conjugators a ↦ a · p.
    decomp-conj : ∀ {ι γ′ s z} {r r′ : ι → G₀} (p : ι → G₀) →
                  (∀ idx → r idx ≈ conj G (p idx) (r′ idx)) →
                  Decomposes G r γ′ s z → Decomposes G r′ γ′ s z
    decomp-conj p eq (Decomposes.base h xe) = Decomposes.base h xe
    decomp-conj {r = r} {r′ = r′} p eq (Decomposes.cons {i = idx} {y = y0} a yr d xe) =
      Decomposes.cons (a * p idx) ≈refl (decomp-conj p eq d)
        (≈trans xe (∙-congʳ step))
      where
      step : conj G a y0 ≈ conj G (a * p idx) (r′ idx)
      step = begin
        conj G a y0                             ≈⟨ conj-cong G ≈refl yr ⟩
        conj G a (r idx)                        ≈⟨ conj-cong G ≈refl (eq idx) ⟩
        conj G a (conj G (p idx) (r′ idx))      ≈⟨ conj-conj G a (p idx) (r′ idx) ⟩
        conj G (a * p idx) (r′ idx)             ∎


    rOld rNew : N → G₀
    rOld k = wordG G f′ (M k)
    rNew k = wordG G f (M′ k)

    factor : ∀ k → ∃[ a ] (rOld k ≈ conj G a (rNew k))
    factor k = go (k ≟N i) (k ≟N j)
      where
      go : Dec (k ≡ i) → Dec (k ≡ j) → ∃[ a ] (rOld k ≈ conj G a (rNew k))
      go (yes refl) _ = Ev P , ≈trans (≈refl≡ (cong (wordG G f′) i-eq))
        (≈trans (prefix P (x ∷ Z)) (conj-cong G ≈refl
          (≈trans rot-i (≈sym (≈refl≡ (cong (wordG G f) M′i))))))
      go _ (yes refl) = Ev Q , ≈trans (≈refl≡ (cong (wordG G f′) j-eq))
        (≈trans (prefix Q (y ∷ W)) (conj-cong G ≈refl
          (≈trans rot-j (≈sym (≈trans (≈refl≡ (cong (wordG G f) M′j)) merged-val)))))
      go (no ki) (no kj) = ε , ≈trans (≈refl≡ (word≡ (M k) stay))
        (≈sym (≈trans (conj-ε-left G _) (≈refl≡ (cong (wordG G f) (rows-stay ki kj)))))
        where
        stay : ∀ {d} → d ∈ M k → f′ d ≡ f d
        stay {d} m = f′-else (λ eq → ki (uniq (subst (_∈ M k) eq m) x∈i))
                            (λ eq → kj (uniq (subst (_∈ M k) eq m) y∈j))

    new-genus : Decomposes G rNew γ (allFin nN) (wordG G f out)
    new-genus = Decomposes-cong G (≈refl≡ word-out)
      (decomp-conj (proj₁ ∘ factor) (proj₂ ∘ factor) (Genus.genus g G f′ hf′))

  genus-retain : Genus M′ out γ
  genus-retain = record { uniq = uniq′ ; leg = λ {d} {v} → leg′ {d} {v} ; genus = Pull.new-genus }
    where
    uniq′ : ∀ {d u v} → d ∈ M′ u → d ∈ M′ v → u ≡ v
    uniq′ mu mv with origin mu | origin mv
    ... | a , ma , au | b , mb , bv = trans (sym au) (trans (cong fN (uniq ma mb)) bv)

    leg′ : ∀ {d v} → d ∈ out → fl d ∈ M′ v → ⊥
    leg′ {d} {v} md mv with origin {v} {fl d} mv
    ... | u , m , _ = leg {d} {u} md m

  -- Any filtered count pushes forward as a vector. Flipping the darts
  -- between applications gives the push in the second coordinate too.
  open import Data.List.Base using (length)
  open import Data.List.Relation.Binary.Permutation.Propositional using ()
    renaming (refl to stop; swap to swapP; trans to chainP)
  open import Data.List.Membership.DecPropositional _≟D_ using (_∈?_)
  open import Relation.Nullary.Decidable using (does)
  open import Data.Nat.Base using (_+_; _*_; suc)
  open import Data.Nat.Properties using (*-distribʳ-+)
  open import Combinatorics.FinSum using (Σ-cong; Σ-+; Σ-0; Σ-δ; δ; δ-≡; δ-≢)
  open import Combinatorics.CardLe nN _≟E_ using (ecount; filt)
  open import Combinatorics.CardLeSym nN _≟E_ using (ecount-sym)
  open Stage nN using (pushV; push)

  count : (Dart → Bool) → List Dart → ℕ
  count p l = length (filt p l)

  count-++ : ∀ p l r → count p (l ++ r) ≡ count p l + count p r
  count-++ p [] r = refl
  count-++ p (d ∷ l) r with p d
  ... | true = cong suc (count-++ p l r)
  ... | false = count-++ p l r

  count-↭ : ∀ p {l r} → l ↭ r → count p l ≡ count p r
  count-↭ p stop = refl
  count-↭ p (chainP s t) = trans (count-↭ p s) (count-↭ p t)
  count-↭ p (prep d s) with p d
  ... | true = cong suc (count-↭ p s)
  ... | false = count-↭ p s
  count-↭ p (swapP d e s) with p d | p e
  ... | true | true = cong (suc ∘ suc) (count-↭ p s)
  ... | true | false = cong suc (count-↭ p s)
  ... | false | true = cong suc (count-↭ p s)
  ... | false | false = count-↭ p s

  δi : ∀ a → δ (fN a) i ≡ 0
  δi a = δ-≢ (go (a ≟N i))
    where
    go : Dec (a ≡ i) → fN a ≢ i
    go (yes refl) e = i≢j (trans (sym e) fN-i)
    go (no ne) e = ne (trans (sym (fN-stay ne)) e)

  δj : ∀ a → δ (fN a) j ≡ δ a i + δ a j
  δj a = go (a ≟N i)
    where
    go : Dec (a ≡ i) → δ (fN a) j ≡ δ a i + δ a j
    go (yes refl) = trans (δ-≡ fN-i)
      (sym (cong₂ _+_ (δ-≡ {x = i} refl) (δ-≢ i≢j)))
    go (no ne) = trans (cong (λ z → δ z j) (fN-stay ne))
      (sym (cong (_+ δ a j) (δ-≢ ne)))

  δelse : ∀ k → k ≢ i → k ≢ j → ∀ a → δ (fN a) k ≡ δ a k
  δelse k ki kj a = go (a ≟N i)
    where
    go : Dec (a ≡ i) → δ (fN a) k ≡ δ a k
    go (yes refl) = trans (δ-≢ (λ e → kj (trans (sym e) fN-i))) (sym (δ-≢ (ki ∘ sym)))
    go (no ne) = cong (λ z → δ z k) (fN-stay ne)

  count-push : ∀ p k → count p (M′ k) ≡ pushV fN (count p ∘ M) k
  count-push p k = go (k ≟N i) (k ≟N j)
    where
    w = count p ∘ M
    go : Dec (k ≡ i) → Dec (k ≡ j) → count p (M′ k) ≡ pushV fN w k
    go (yes refl) _ = trans (cong (count p) M′i)
      (sym (trans (Σ-cong λ a → cong (_* w a) (δi a)) (Σ-0 {nN})))
    go _ (yes refl) = trans (sym (count-↭ p merge-↭))
      (trans (count-++ p (M i) (M j)) (sym (trans
        (Σ-cong λ a → trans (cong (_* w a) (δj a)) (*-distribʳ-+ (w a) (δ a i) (δ a j)))
        (trans (Σ-+ (λ a → δ a i * w a) (λ a → δ a j * w a))
          (cong₂ _+_ (Σ-δ w i) (Σ-δ w j))))))
    go (no ki) (no kj) = trans (cong (count p) (rows-stay ki kj))
      (sym (trans (Σ-cong λ a → cong (_* w a) (δelse k ki kj a)) (Σ-δ w k)))

  partner : List Dart → Dart → Bool
  partner l d = does (fl d ∈? l)

  cross-sym : ∀ l r → Unique l → Unique r → count (partner r) l ≡ count (partner l) r
  cross-sym l r ul ur = trans (sym (cong₂ (λ s t → count (partner t) s) li rj))
    (trans (ecount-sym {M = rows} unique-rows i j)
      (cong₂ (λ t s → count (partner s) t) rj li))
    where
    rows : N → List Dart
    rows k with k ≟N i
    ... | yes _ = l
    ... | no _ = r
    unique-rows : ∀ k → Unique (rows k)
    unique-rows k with k ≟N i
    ... | yes _ = ul
    ... | no _ = ur
    li : rows i ≡ l
    li with i ≟N i
    ... | yes _ = refl
    ... | no ne = ⊥-elim (ne refl)
    rj : rows j ≡ r
    rj with j ≟N i
    ... | yes eq = ⊥-elim (i≢j (sym eq))
    ... | no _ = refl

  ecount-push : ∀ m n → ecount M′ m n ≡ push fN (ecount M) m n
  ecount-push m n = trans (count-push (partner (M′ n)) m) (Σ-cong λ a →
    cong (δ (fN a) m *_) (trans (cross-sym (M a) (M′ n) (U a) (unique′ n))
      (trans (count-push (partner (M a)) n) (Σ-cong λ b →
        cong (δ (fN b) n *_) (ecount-sym U b a)))))
