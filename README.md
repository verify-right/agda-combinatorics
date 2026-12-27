# Combinatorics in Agda

Constructive counting with executable bijections: block sums, bounded compositions, symmetric chains, finite draws and prefix codecs. All modules use `--safe --without-K`.

Depends on the standard library 2.4, [agda-probability](https://github.com/verify-right/agda-probability) (ordered weights) and agda-polynomial-algebra (semiring solver).

| Module | Result |
|---|---|
| [Counting.Blocks](src/Counting/Blocks.agda) | `blocks`: `Σ[ i ∈ Fin n ] Fin (b i)` is isomorphic to `Fin (b₀ + … + bₙ₋₁)` |
| [Counting.FinInjective](src/Counting/FinInjective.agda) | an injective map `Fin n → Fin n` is a bijection |
| [Combinatorics.BoundedComposition](src/Combinatorics/BoundedComposition.agda) | `layer`: words over `{0,…,w−1}` with digit sum `s`, ranked into `Fin (C w n s)` |
| [Combinatorics.MixedComposition](src/Combinatorics/MixedComposition.agda) | the same with a different radix for each digit |
| [Combinatorics.CompositionRank](src/Combinatorics/CompositionRank.agda) | rank and unrank from a table of counts, for large parameters |
| [Combinatorics.SymmetricChain](src/Combinatorics/SymmetricChain.agda) | symmetric chain decomposition of `Fin t × Fin w` |
| [Combinatorics.SymmetricChainProduct](src/Combinatorics/SymmetricChainProduct.agda) | symmetric chain decomposition of `(Fin (v+1))ⁿ`, graded by digit sum |
| [Combinatorics.IndependentDraws](src/Combinatorics/IndependentDraws.agda) | total weight of `K` independent draws, and of those all rejected |
| [Combinatorics.AdaptiveDraws](src/Combinatorics/AdaptiveDraws.agda) | retry loops whose law depends on the history |
| [Encoding.Codec](src/Encoding/Codec.agda) | canonical prefix codecs with round-trip and uniqueness laws |

Sources are cited at the head of each module.
