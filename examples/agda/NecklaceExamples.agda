{-# OPTIONS --safe --without-K #-}
-- Small values checked by computation.
module NecklaceExamples where

open import Data.Nat.Base
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Combinatorics.CycleIndex using (module Permutation)
open import Combinatorics.Necklace

-- Binary necklaces of length 4: 0000, 0001, 0011, 0101, 0111, 1111.
_ : Cyclic.necklaces 4 2 ≡ 6
_ = refl

opaque
  unfolding Permutation.first

  -- 01 and 10 are the primitive words of length 2; they form one necklace.
  _ : primitiveCount 2 2 ≡ 2
  _ = refl

  _ : lyndon 2 2 ≡ 1
  _ = refl

  -- Lyndon words 001 and 011.
  _ : lyndon 2 3 ≡ 2
  _ = refl
