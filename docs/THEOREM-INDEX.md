# Theorem index

Every entry is checked by Agda with `--safe --without-K`, without postulates or holes.

Origin: the Lean code, paper or textbook cited in the comments of the module. A cited Lean theorem may be a counterpart instead of the source. Empty: not recorded yet.

## Finite counting

| Module | Result | Origin |
|---|---|---|
| [`Counting.Blocks`](../src/Counting/Blocks.agda) | Concatenation of finite blocks: `blocks` gives Σ[i] Fin (b i) ↔ Fin (`total` b), with inverse laws `unrank-rank` and `rank-unrank`. The total is invariant under reindexing (`total-permute`), additive (`total-++`), and nested families flatten (`flatten`). |  |
| [`Counting.Enumeration`](../src/Counting/Enumeration.agda) | `enumerated`: a duplicate-free list that contains exactly the elements with a proof-irrelevant property P gives Σ A P ↔ Fin (length xs). |  |
| [`Counting.FinInjective`](../src/Counting/FinInjective.agda) | An injective map Fin n → Fin n is a bijection: `preimage` finds the preimage by search and `bijection` packages it. |  |

## Ranking and encoding

| Module | Result | Origin |
|---|---|---|
| [`Combinatorics.BoundedComposition`](../src/Combinatorics/BoundedComposition.agda) | Words in {0,…,w−1}ⁿ with digit sum s are ranked by `layer` : Layer w n s ↔ Fin (C w n s). `Table` tabulates the counts (`row-correct`), and `Complement` proves the symmetry C(w,n,s) = C(w,n,n·v−s) for w = v+1 and s ≤ n·v (`symmetric`). |  |
| [`Combinatorics.MixedComposition`](../src/Combinatorics/MixedComposition.agda) | The same ranking with a separate radix for each digit (`layer`), and ranking of a finite union of digit-sum layers (`union`). |  |
| [`Combinatorics.CompositionRank`](../src/Combinatorics/CompositionRank.agda) | Table-driven `rankℕ` and `unrankℕ` for mixed radices agree with the verified bijection (`rank-equiv`, `unrank-equiv`) and are mutually inverse (`unrank-rankℕ`, `rank-unrankℕ`), for digit sums s ≤ S. Unions of layers: `union-rank-equiv`, `union-round-trip`. |  |
| [`Encoding.Codec`](../src/Encoding/Codec.agda) | Prefix codecs with `roundtrip` and `canonical` laws, closed under one symbol (`symbol`), pairs (`_⊗_`), sums with distinct tags (`_⊕_`) and length-prefixed lists (`list`). Encoders are injective (`encode-injective`). |  |

## Chain decompositions

| Module | Result | Origin |
|---|---|---|
| [`Combinatorics.SymmetricChain`](../src/Combinatorics/SymmetricChain.agda) | Symmetric chain decomposition of the grid Fin t × Fin w: `chains`, with lengths (`chain-length`), ranks (`chain-rank`) and monotonicity (`chain-monotone`). An antichain has at most min(t,w) elements (`antichain-bound`). |  |
| [`Combinatorics.SymmetricChainProduct`](../src/Combinatorics/SymmetricChainProduct.agda) | De Bruijn–Tengbergen–Kruyswijk: `scd` decomposes the words (Fin (v+1))ⁿ into symmetric chains. Layer sizes increase below the middle (`unimodal`), no antichain is larger than the middle layer (`maximum`), and every layer is an antichain (`layer-antichain`). |  |

## Sampling with retries

| Module | Result | Origin |
|---|---|---|
| [`Combinatorics.IndependentDraws`](../src/Combinatorics/IndependentDraws.agda) | K independent draws with weights in a commutative semiring, each accepted or rejected: total mass (`total-mass`), probability of no acceptance q^K (`failure`), and mass of the first accepted value (`first-hit`). For total weight 1 the factor is a geometric sum (`G-one`). |  |
| [`Combinatorics.AdaptiveDraws`](../src/Combinatorics/AdaptiveDraws.agda) | Retry loops whose sampling law and rejection test depend on the history, over an ordered commutative semiring. `conservation`: if every step law has mass 1, output mass plus failure mass is 1. If every step rejects with mass at most β (nonnegative weights), then `fail-bound` gives β^K and `used-bound` bounds the expected number of draws. History-independent draws give exact laws (`used-exact`, `law-exact`). |  |
