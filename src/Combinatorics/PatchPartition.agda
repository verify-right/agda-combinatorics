{-# OPTIONS --safe --without-K #-}

-- Partition sums of a fixed dart network, over any commutative
-- semiring. Compute the separator, evaluate each patch on its ordered
-- ports, and insert a fugacity z for every port. This has the same
-- effect as multiplying the original sum by z raised to the total
-- number of exposed darts. The incidence pattern is fixed, unlike
-- the general site model of PlaneNet.exists_partitionFunction_patchModel_eq.
-- https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/AbcAndZeta/NonTreeFunctional/VertexReduction/Patches.lean

open import Algebra.Bundles using (CommutativeSemiring)
open import Data.Nat.Base using (ℕ)
open import Relation.Binary using (DecidableEquality)
module Combinatorics.PatchPartition {c ℓ} (S : CommutativeSemiring c ℓ)
  (nN : ℕ) {E : Set} (_≟E_ : DecidableEquality E) (q : ℕ) where

open import Data.Bool.Base using (true; false)
open import Data.Nat.Base as Nat using (zero; suc; _≤_; _^_)
open import Data.Fin.Base as F using (Fin)
open import Data.List.Base using (List; []; _∷_; length)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Unique.Propositional using (Unique)
open import Data.Product.Base using (_,_; proj₁)
open import Function.Base using (_∘_)
open import Relation.Binary.PropositionalEquality as Eq using (_≡_; subst)

open CommutativeSemiring S renaming (Carrier to A)
open import Algebra.Properties.Monoid.Mult *-monoid using (_×_; ×-homo-+; ×-congˡ)
open import Algebra.Properties.CommutativeMonoid.Sum +-commutativeMonoid using (sum-cong-≋)
open import Algebra.Properties.Semiring.Sum semiring using (*-distribʳ-sum)
import Algebra.Properties.CommutativeMonoid.Sum *-commutativeMonoid as Prod

open import Combinatorics.ClusterStage nN using (N)
open import Combinatorics.CardLe nN _≟E_ using (Genus; Dart; fl)
open import Combinatorics.ClusterSplice nN _≟E_ using (Splice; Rows)
open import Combinatorics.GenusStage nN _≟E_ using (module Realises)
open import Combinatorics.GenusSeparator nN _≟E_ using (module Divide)
open import Combinatorics.ClusterPorts nN _≟E_ using (module Patch)
open import Combinatorics.PortAssignments _≟E_ (Fin q) using (Labels; Assignment; project; extend; reads; agree; Separated; section)
open import Combinatorics.NetworkElimination S _≟E_ q using (Weight; eval; eval-cong; update)
open import Combinatorics.NetworkContraction S nN _≟E_ q using (Reads; module Partition)
open import Combinatorics.FinSum using (Σ)

private
  powers : ∀ {n} (p : Fin n → ℕ) z → Prod.sum (λ i → p i × z) ≈ Σ n p × z
  powers {zero} p z = refl
  powers {suc n} p z = trans (*-congˡ (powers (p ∘ F.suc) z))
    (sym (×-homo-+ z (p F.zero) (Σ n (p ∘ F.suc))))

  scale : ∀ P xs w z a → eval P xs (λ b → w b * z) a ≈ eval P xs w a * z
  scale P [] w z a = refl
  scale P (x ∷ xs) w z a with P x
  ... | false = scale P xs w z a
  ... | true = trans (sum-cong-≋ λ d → scale P xs w z (update x d a))
    (sym (*-distribʳ-sum z (λ d → eval P xs w (update x d a))))

module Network {M : Rows} {boundary γ}
  (u : ∀ i → Unique (M i)) (g : Genus M boundary γ)
  (deg : ∀ i → length (M i) ≤ 4) (r : ℕ)
  (w : N → Weight) (uses : ∀ i → Reads (M i) (w i)) where

  private
    G = 2 ^ r
    s = 192 Nat.* r
    module D = Divide u g G
    module P = D.Patches s
    module T = Realises (D.stage s)
    module C = Partition (D.splice s) T.unique T.genus w uses
    module B = D.Small deg

  open P public using (ordered; distinct; contracted)
  open C public using (shared; entry)

  port-count : ℕ
  port-count = Σ nN (length ∘ ordered)

  size : ∀ k → length (ordered k) ≤ 4 Nat.* (G Nat.+ 1) Nat.* 49 ^ s
  size = B.ordered-le s

  port-bound : G Nat.* port-count ≤ 8 Nat.* nN Nat.+ G Nat.* D.legs Nat.+
               γ Nat.* (4 Nat.* (G Nat.+ 1) Nat.* 49 ^ s)
  port-bound = subst (λ p → G Nat.* p ≤ 8 Nat.* nN Nat.+ G Nat.* D.legs Nat.+
    γ Nat.* (4 Nat.* (G Nat.+ 1) Nat.* 49 ^ s)) (Eq.sym P.total) (B.ports-le r Eq.refl)

  -- A list enumerating the original paired edges suffices. For the
  -- usual partition function take each internal name exactly once.
  reads-ports : ∀ xs → (∀ i j d → d ∈ M i → fl d ∈ M j → proj₁ d ∈ xs) →
                ∀ k → Reads (ordered k) (entry xs k)
  reads-ports xs all = C.ports-only xs covers
    where
    covers : C.Covers xs
    covers k d a b with Splice.source (D.splice s) a | Splice.source (D.splice s) b
    ... | i , m , _ | j , n , _ = all i j d m n

  value : List E → Weight
  value xs = eval (λ _ → true) xs (λ a → Prod.sum (λ i → w i a))

  model : List E → (N → Weight) → Weight
  model xs p = eval shared xs (λ a → Prod.sum (λ k → p k a))

  exchange : ∀ xs p → (∀ k a → entry xs k a ≈ p k a) → ∀ a → value xs a ≈ model xs p a
  exchange xs p eq a = trans (C.partition xs a)
    (eval-cong shared xs (λ b → Prod.sum-cong-≋ λ k → eq k b) a)

  marked : ∀ xs z a →
    model xs (λ k b → entry xs k b * (length (ordered k) × z)) a ≈
    value xs a * (port-count × z)
  marked xs z a = trans (eval-cong shared xs extract a)
    (trans (scale shared xs (C.grouped xs) (port-count × z) a) (*-congʳ (sym (C.partition xs a))))
    where
    extract : ∀ b → Prod.sum (λ k → entry xs k b * (length (ordered k) × z)) ≈
                     C.grouped xs b * (port-count × z)
    extract b = trans (Prod.∑-distrib-+ (λ k → entry xs k b) (λ k → length (ordered k) × z))
      (*-congˡ (powers (length ∘ ordered) z))

  -- No edge name labels two slots of the same patch. In particular
  -- even vectors chosen independently of the rest of the network
  -- extend to assignments on the original edge names.
  separated : ∀ k → Separated (ordered k)
  separated k a b = clash (proj₁ (Q.port-in b))
    where
    module Q = Patch (D.splice s) T.unique T.genus k
    open import Data.Product.Base using (proj₂)
    clash = proj₂ (Q.port-in a)

  module Tables (xs : List E) (all : ∀ i j d → d ∈ M i → fl d ∈ M j → proj₁ d ∈ xs)
    (base : Assignment) where

    Tensor : N → Set c
    Tensor k = Labels (ordered k) → A

    table : ∀ k → Tensor k
    table k v = entry xs k (extend (ordered k) v base)

    evaluate : ∀ k a → table k (project (ordered k) a) ≈ entry xs k a
    evaluate k a = reads-ports xs all k _ a (λ d m → reads (ordered k) a base m)

    -- The choice of default labels has no effect, even at a vector
    -- which did not come from the supplied outer assignment.
    independent : ∀ k v b → table k v ≈ entry xs k (extend (ordered k) v b)
    independent k v b = subst (λ u → table k u ≈ entry xs k (extend (ordered k) v b))
      (section (ordered k) (distinct k) (separated k) v b) (evaluate k (extend (ordered k) v b))

    replace : (p : ∀ k → Tensor k) → (∀ k v → table k v ≈ p k v) → ∀ a →
      value xs a ≈ model xs (λ k b → p k (project (ordered k) b)) a
    replace p same = exchange xs (λ k b → p k (project (ordered k) b))
      (λ k b → trans (sym (evaluate k b)) (same k (project (ordered k) b)))

    marked-table : ∀ z a →
      model xs (λ k b → table k (project (ordered k) b) * (length (ordered k) × z)) a ≈
      value xs a * (port-count × z)
    marked-table z a = trans (eval-cong shared xs
      (λ b → Prod.sum-cong-≋ λ k → *-congʳ (evaluate k b)) a) (marked xs z a)
