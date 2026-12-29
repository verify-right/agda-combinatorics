{-# OPTIONS --safe --without-K #-}

-- A capped traced system has `CardLe` genus equal to its Euler genus.
--
-- Ordinary words, in the order `allFin`, and one cap word, are an `Own`
-- labelling by `Maybe (Fin m)`: `just i` evaluates to the image word at `i`,
-- and `nothing` evaluates to the inverse of the boundary word.  `carry-contracts`
-- pushes that labelling along the given contraction.  The block product is the
-- fold of the surviving words, which `TracedHandles.handles-traced` identifies
-- with a handle word of length `n`.  `CappedGenus.handles-genus` replaces `n`
-- by the Euler genus, and only that count is transported.  `FinalCap.suffix`
-- splits off the cap conjugate, and `decomposes-assemble` is the required
-- decomposition of the boundary.  Uniqueness is `CappedImage.toM-uniq`.  A leg
-- is `CappedLeg.leg` after inverting `map toDart`.


open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)

module Combinatorics.GenusAssemble {N : ℕ} (fl : Fin N → Fin N)
  (fl-inv : ∀ d → fl (fl d) ≡ d) (fl-free : ∀ d → fl d ≢ d) where

open import Algebra using (Group)
open import Data.Bool.Base using (Bool)
open import Data.Empty using (⊥)
open import Data.Fin.Base using () renaming (zero to fzero; suc to fsuc)
open import Data.Fin.Properties using (_≟_)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.List.Base using (List; []; _∷_; _++_; map; concat; foldr; lookup; allFin; tabulate; length)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-map⁻)
open import Data.List.Properties using (map-tabulate; tabulate-lookup)
open import Data.List.Relation.Binary.Permutation.Propositional
  using (_↭_)
  renaming (refl to ↭refl; prep to ↭prep; swap to ↭swap; trans to ↭trans)
open import Data.Maybe.Base using (just; nothing)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Function.Base using (id; _∘_)
open import Level using (0ℓ)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong; cong₂; subst)
open import Combinatorics.CappedAssembly using (Prod; nilP; consP; Prod-cong; Prod-swap; decomposes-assemble)
open import Combinatorics.CappedOrigin using (Prod-++)
open import Combinatorics.CappedCap as Cap using (ev-cap)
open import Combinatorics.CappedDart fl fl-inv fl-free using (E; ≟E; toDart; toM; toOut)
open import Combinatorics.CappedGenus fl fl-inv fl-free using (handles-genus)
open import Combinatorics.CappedImage fl fl-inv fl-free using (toM-uniq)
open import Combinatorics.CappedLeg fl fl-inv fl-free as Leg using (partner; leg)
open import Combinatorics.CappedLoops fl fl-inv fl-free using (Traced; nil; cons)
open import Combinatorics.CappedPerm {N} using (Sys)
open import Combinatorics.CappedSteps fl fl-inv fl-free using (Contracts)
open import Combinatorics.CappedSystem fl fl-inv fl-free using (Ordinary; module Ordinary; Euler; capped; cap; valid-capped)
import Combinatorics.FinalCap as FC
open import Combinatorics.OriginEval fl fl-inv fl-free as OE using (e; f; hf; e-trace; e-wordG)
open import Combinatorics.Quasimorphism using (Handles)
import Combinatorics.CardLe as CardLe
import Combinatorics.HandleTrace {Fin N} _≟_ fl fl-inv fl-free as HT
import Combinatorics.TracedHandles fl fl-inv fl-free as TH

private
  tabulate-cong : ∀ {n} {A : Set} {g h : Fin n → A} → (∀ i → g i ≡ h i) → tabulate g ≡ tabulate h
  tabulate-cong {zero} _ = refl
  tabulate-cong {suc n} eq = cong₂ _∷_ (eq fzero) (tabulate-cong (λ i → eq (fsuc i)))

  -- a permutation of labels does not change the product
  prod-↭ : ∀ {c ℓ} (G : Group c ℓ) {ι : Set} {r : ι → Group.Carrier G} {s t z} →
           s ↭ t → Prod G r s z → Prod G r t z
  prod-↭ G ↭refl P = P
  prod-↭ G (↭prep _ q) (consP a yr P e) = consP a yr (prod-↭ G q P) e
  prod-↭ G (↭swap _ _ q) (consP a yr₁ (consP b yr₂ P e₂) e₁) =
    Prod-swap G (consP a yr₁ (consP b yr₂ (prod-↭ G q P) e₂) e₁)
  prod-↭ G (↭trans p q) P = prod-↭ G q (prod-↭ G p P)

-- `Ordinary` words, a contraction of the cap, a trace, and Euler's formula
assemble : ∀ {Ls : Sys} {out : List (Fin N)} {Ms : Sys} {n γ : ℕ} →
           Ordinary Ls out →
           Contracts (capped Ls out) Ms →
           Traced Ms n →
           Euler (capped Ls out) γ (length Ms) →
           CardLe.Genus (length Ls) {E} ≟E (toM Ls) (toOut out) γ
assemble {Ls} {out} {Ms} {n} {γ} o cs tr eul =
  record { uniq = toM-uniq {Ls} (Ordinary.uniq o) ; leg = boundary ; genus = decompose }
  where
  m : ℕ
  m = length Ls

  boundary : ∀ {d v} → d ∈ toOut out → partner d ∈ toM Ls v → ⊥
  boundary {d} din flin with ∈-map⁻ toDart din
  ... | _ , _ , refl = leg o din flin

  decompose : ∀ (G : Group 0ℓ 0ℓ) (F : E × Bool → Group.Carrier G) →
              (∀ d → Group._≈_ G (F (partner d)) (Group._⁻¹ G (F d))) →
              _
  decompose G F law = goal
    where
    open Group G renaming (Carrier to G₀; _∙_ to _*_; _⁻¹ to inv; trans to ≈-trans; sym to ≈-sym; refl to ≈-refl)
    import Combinatorics.CappedCarry fl fl-inv fl-free G (f G F law) (hf G F law) as CC
    module CL = CardLe (length Ls) {E} ≟E

    wordG : List (E × Bool) → G₀
    wordG = CL.wordG G F

    r : Fin m → G₀
    r i = wordG (toM Ls i)

    O : G₀
    O = wordG (toOut out)

    r′ = FC.r′ G r O
    J = FC.J G r O
    singleton = FC.singleton G r O
    suffix = FC.suffix G r O

    e′ : List (Fin N) → G₀
    e′ = e G F law

    cap≈ : e′ (cap out) ≈ r′ nothing
    cap≈ = ≈-trans (ev-cap fl fl-inv fl-free G (f G F law) (hf G F law) out)
                   (⁻¹-cong (e-wordG G F law wordG refl (λ _ _ → refl) out))

    vert≈ : ∀ i → e′ (lookup Ls i) ≈ r′ (just i)
    vert≈ i = e-wordG G F law wordG refl (λ _ _ → refl) (lookup Ls i)

    own : ∀ s → CC.Own r′ (J s) (map (lookup Ls) s ++ cap out ∷ [])
    own [] = CC.one (singleton cap≈ ≈-refl) CC.[]
    own (i ∷ s) = CC.one (singleton (vert≈ i) ≈-refl) (own s)

    words≡ : map (lookup Ls) (allFin m) ++ cap out ∷ [] ≡ capped Ls out
    words≡ = cong (_++ cap out ∷ [])
      (trans (map-tabulate id (lookup Ls))
      (trans (tabulate-cong (λ _ → refl))
             (tabulate-lookup Ls)))

    ownC : CC.Own r′ (J (allFin m)) (capped Ls out)
    ownC = subst (CC.Own r′ (J (allFin m))) words≡ (own (allFin m))

    part : CC.Partition r′ (J (allFin m)) Ms
    part = CC.carry-contracts r′ ownC cs

    fold-rows : ∀ {ss Ws} → CC.Carry r′ ss Ws → Prod G r′ (concat ss) (foldr _*_ ε (map e′ Ws))
    fold-rows CC.[] = nilP ≈-refl
    fold-rows (p CC.∷ rows) = Prod-++ G p (fold-rows rows)

    folded : Prod G r′ (J (allFin m)) (foldr _*_ ε (map e′ Ms))
    folded = prod-↭ G (CC.Partition.cover part) (fold-rows (CC.Partition.rows part))

    same : ∀ {Ws k} (t : Traced Ws k) →
           foldr _*_ ε (map e′ Ws) ≈
           foldr _*_ ε (map (λ trp → HT.ev G (f G F law) (hf G F law) (proj₁ (proj₂ trp))) (TH.traces t))
    same nil = ≈-refl
    same (cons {L = L} red c t) = ∙-cong (e-trace G F law L) (same t)

    ht : _
    ht = TH.handles-traced G (f G F law) (hf G F law) tr
    H : G₀
    H = proj₁ ht
    H≈ : H ≈ foldr _*_ ε (map (λ trp → HT.ev G (f G F law) (hf G F law) (proj₁ (proj₂ trp))) (TH.traces tr))
    H≈ = proj₁ (proj₂ ht)
    hH : Handles G n H
    hH = proj₂ (proj₂ ht)

    onH : Prod G r′ (J (allFin m)) H
    onH = Prod-cong G (≈-trans (same tr) (≈-sym H≈)) folded

    n≡γ : n ≡ γ
    n≡γ = handles-genus cs (valid-capped o) tr eul

    HH : Handles G γ H
    HH = subst (λ k → Handles G k H) n≡γ hH

    sf : _
    sf = suffix onH
    R : G₀
    R = proj₁ sf
    h : G₀
    h = proj₁ (proj₂ sf)
    PR : Prod G r (allFin m) R
    PR = proj₁ (proj₂ (proj₂ sf))
    eq : R * (h * (inv O * inv h)) ≈ H
    eq = proj₂ (proj₂ (proj₂ sf))

    goal = decomposes-assemble G PR HH eq
