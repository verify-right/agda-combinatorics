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

## Permutations, orbits and maps

| Module | Result | Origin |
|---|---|---|
| [`Combinatorics.Orbit`](../src/Combinatorics/Orbit.agda) | Orbits of an injective map on `Fin n`: `periodic` (every point returns within n steps, by pigeonhole), `iter-reduce` (every iterate is one of the first n), `least-unique` (an orbit has at most one least element). | Standard (Stanley, EC1 §1.3) |
| [`Combinatorics.OrbitRep`](../src/Combinatorics/OrbitRep.agda) | `orbit-rep`: every orbit has a least element, so the least element is a canonical representative. | Compare `Arithmetic.CycleDecomposition` |
| [`Combinatorics.OrbitCount`](../src/Combinatorics/OrbitCount.agda) | `cycles` counts least points; `three-cycles≤`: a permutation without orbits of size 1 or 2 has 3·cycles ≤ n. | |
| [`Combinatorics.ShortcutCycles`](../src/Combinatorics/ShortcutCycles.agda) | `cycles-shortcut`: shortcutting a non-fixed point x of an injective π (x fixed, the preimage of x sent to πx) gives `cycles (sc π x) = cycles π + 1`; `cycles-shortcut-fixed`: the count is unchanged when πx = x. | Orbit counting; compare `SwapCycles.adjacent_count` (openai_math, classical) |
| [`Combinatorics.TranspositionCycles`](../src/Combinatorics/TranspositionCycles.agda) | `cycles-tr-split`, `cycles-tr-merge`: multiplying an injective π by the transposition of i ≠ j adds one cycle if j is in the π-orbit of i and removes one otherwise; `sc-swap`: `sc π x = tr x (πx) ∘ π`. | Compare `SwapCycles.count_le`, `count_reverse` (openai_math, classical); constructive equalities here |
| [`Combinatorics.DartDeletion`](../src/Combinatorics/DartDeletion.agda) | Edge deletion in the padded model (deleted darts become fixed points): `vertices-delete` (padded V grows by 2), `faces-delete-split` / `faces-delete-merge` (F + 3 or F + 1), `FaceDelete.main` (face permutation after deletion is the product of the deleted involution and rotation), `delete-euler` (E + 2 ≤ V + F + 2γ is preserved). | Mohar–Thomassen, Graphs on Surfaces, §3.2 |
| [`Combinatorics.DeletionEuler`](../src/Combinatorics/DeletionEuler.agda) | Exact change of V + F − E under edge deletion: `delete-merge-euler` (unchanged), `delete-split-euler` (+2), `delete-planar` (face of length one is a merge). | Mohar–Thomassen, Graphs on Surfaces, §3.2 |
| [`Combinatorics.CutFour`](../src/Combinatorics/CutFour.agda) | `cycles-cut4`: short-cutting four points of an injective permutation one after the other adds 4 cycles, when no point is alone in its cycle at its turn. Step 1 of the face contraction for crossing pairs. | Built on `cycles-shortcut` |
| [`Combinatorics.DartContraction`](../src/Combinatorics/DartContraction.agda) | Contraction of a non-loop edge in the padded model: `FaceContract.main` (the face permutation after contraction is `sc (sc φ d) e`), `contract-euler` (V + 1, F + 2 padded, so one vertex fewer and the same faces; E + 2 ≤ V + F + 2γ is preserved). | Mohar–Thomassen, Graphs on Surfaces, §3.2 |
| [`Combinatorics.RotationSystem`](../src/Combinatorics/RotationSystem.agda), [`Combinatorics.RotationMap`](../src/Combinatorics/RotationMap.agda) | Maps as pairs of permutations of darts. `edge-bound`: V + F + 2γ = E + 2 and 3F ≤ 2E give E + 6 ≤ 3(V + 2γ); `pair-bound-map`: 2E ≤ 12(V + γ) for a simple map. The Euler relation defines γ. | Mohar–Thomassen, Graphs on Surfaces §3.2 |
| [`Combinatorics.GeometricDecay`](../src/Combinatorics/GeometricDecay.agda) | `geometric-decay`: 96 c(i+1) ≤ 95 c(i) + D gives 96ⁱ c(i) + 95ⁱ D ≤ 95ⁱ c(0) + 96ⁱ D. `decay-final`: if c(0) ≤ 2ᵍ·V4, then c(96g) ≤ V4 + D (uses 2·95⁹⁶ ≤ 96⁹⁶). | Iteration step of the planar separator bound (Czygrinow–Hańćkowiak–Wawrzyniak 2008) |
| [`Combinatorics.FinSum`](../src/Combinatorics/FinSum.agda) | Sums over `Fin n`: congruence, monotonicity, linearity, `Σ-swap`, `Σ-δ`, `Σ-fiber` (sum over fibres of a map). | Standard |
| [`Combinatorics.ClusterStage`](../src/Combinatorics/ClusterStage.agda) | Pushforward of a symmetric edge-count matrix along a map of cluster names; `push-cnt`: counting a relation after pushforward equals counting the pulled-back relation. | Counting step of Czygrinow–Hańćkowiak–Wawrzyniak 2008 |
| [`Combinatorics.ClusterMerge`](../src/Combinatorics/ClusterMerge.agda) | `mass-next-le`: one merging stage multiplies a cluster mass 4·vc + G·out by at most 49. `cut-next`: 48·cut(next) + moved ≤ 48·cut. | Lean `clusterMass_next_le`, `card_cut_next_le` (abc-lean `Division.lean`); Chang 2023, Lemma 4.2 |
| [`Combinatorics.ClusterDecay`](../src/Combinatorics/ClusterDecay.agda) | Over the interface `Adm` (the weighted pair bound `mul_dartCount_le`): `card-cut-add-two` (96·G·cut(s+2) ≤ 95·G·cut(s) + 4V + γB if masses at s, s+1 are ≤ B), `clusterMass-le` (mass ≤ 4(G+1)·49ˢ), `card-cut-le` (G = 2ᵍ: G·cut after 192g stages ≤ 8V + γ·4(G+1)·49^(192g)); `push-sym`, `push-≥`, `cnt-cover`. `GeometricDecay.decay-final-upto` needs the recurrence only below 96g. | Lean `card_cut_add_two_le`, `clusterMass_le`, `card_cut_le` (abc-lean `Division.lean`); Chang 2023, Lemma 4.2 |
| [`Combinatorics.ClusterNext`](../src/Combinatorics/ClusterNext.agda), [`Combinatorics.ClusterRun`](../src/Combinatorics/ClusterRun.agda) | `exists-rule`: for every stage s and state there is a joining map `next` obeying `ClusterMerge.Rule` (induction on the rank of names, from the last name backwards; `max-exists`: maximal element of a decidable set of names). `run`, `run-rule`: every initial state has a run whose stages all obey the rule. | Lean `nextName`, `isNextName_nextName` (abc-lean `Division.lean`, well-founded recursion there) |
| `Combinatorics.ClusterPairs.adm-of-pairs` | `PairBound γ e → Adm γ e`: the pair bound (at most 12(#P+γ) adjacent ordered pairs of different clusters in P) implies the weighted pair bound, by the layer cake formula | `src/Combinatorics/ClusterPairs.agda` |
| `Combinatorics.ClusterContract.contract-state`, `contract-all` | one contraction of a `Contractible` edge of a padded rotation system gives a `State` again (σ injective, α involution, padded Euler inequality with E + 3); iterated along a list of edges, `contract-all-E` counts the padding | `src/Combinatorics/ClusterContract.agda` |
| `Combinatorics.OrbitCountFixed.three-cycles-fixed≤` | a permutation of Fin n without orbits of size 2 has 3 · cycles π ≤ n + 2 · fixed π (padding darts are fixed points) | `src/Combinatorics/OrbitCountFixed.agda` |
| `Combinatorics.ClusterReal.real-step` | contraction keeps the padding count P = fixed α, "padding is σ-fixed" and the balance 2E = n + 3P of a padded state | `src/Combinatorics/ClusterReal.agda` |
| `Combinatorics.ClusterRealBound.real-pair-bound` | a real state whose real faces have length at least 3 has 2·Er ≤ 12·(Vr + γ) (Er real edges, Vr real vertices); `perm-of-inj`: an injective self-map of Fin n is a permutation | `src/Combinatorics/ClusterRealBound.agda` |
| `Combinatorics.ClusterForest.contractible` | `Contractible S d e` follows from d ≢ e, α d ≡ e, ends on different σ-cycles, and not both ends of degree one (σ d = d, σ e = e); `reach-back`: σ e ≡ d gives Reach σ d e | `src/Combinatorics/ClusterForest.agda` |
| `Combinatorics.ClusterIdentify.contract-reach` | every orbit of the contracted vertex permutation σ' = sc (sc ρ d) e lies in one cycle of ρ = σ ∘ tr d e; `sc-rel`: a shortcut stays inside a reflexive transitive relation containing the steps | `src/Combinatorics/ClusterIdentify.agda` |
| `Combinatorics.ClusterDelete.delete-state` | deleting an edge {d, α d} (conditions of `delete-euler`) gives a `State` with E + 3; `delete-all-E` iterates | `src/Combinatorics/ClusterDelete.agda` |
| `Combinatorics.ClusterComplete.reach-contract` | with ρ = σ ∘ tr d e and σ' = sc (sc ρ d) e, darts z, w other than d, e joined by a ρ-path are joined by a σ'-path (each σ'-step skips at most d and e: `skip`); converse of `ClusterIdentify.contract-reach` | `src/Combinatorics/ClusterComplete.agda` |
| `Combinatorics.ClusterDeleteReal.real-delete-step` | edge deletion (`ClusterDelete.delete-state`) preserves `Real`: P + 2, E + 3, padding stays σ-fixed, balance 2E = n + 3P | `src/Combinatorics/ClusterDeleteReal.agda` |
| `Combinatorics.OrbitCountTwo.three-cycles-two≤` | 3 · cycles π ≤ n + 2 · fixed π + two π, with two π the number of points in orbits of size exactly 2 | `src/Combinatorics/OrbitCountTwo.agda` |
| `Combinatorics.CyclesFixed.fixed≤cycles` | the number of fixed points of a self-map of Fin n is at most its number of cycles | `src/Combinatorics/CyclesFixed.agda` |
| `Combinatorics.ClusterRealBoundTwo.real-pair-bound-two` | a real state whose real faces have length ≥ 3, except faces of length 2 whose darts are σ-fixed (isolated edges), has 2·Er ≤ 12·(Vr + γ) | `src/Combinatorics/ClusterRealBoundTwo.agda` |
| `Combinatorics.ClusterComponents` | `StateC`, `contract-stateC`, `delete-stateC`, `delete-allC` | Padded states with component slack: E + 2(c+1) <= V + F + 2γ; contraction and deletion keep c. |
| `Combinatorics.ClusterComponentRemoval` | `remove-loop` | Removing a one-vertex one-loop component (σ d = e, σ e = d, α d = e) lowers c by one: V+1, F+0, E+3. |
| `Combinatorics.ClusterMatrix` | `edgeMat`, `Σ-two`, `Deletion.edge-delete`, `Deletion.adj-preserved`, `Deletion.adj-lost` | Cluster matrix of a rotation system; padding an edge moves its two terms from (cl d, cl e) to the diagonal. Adjacency between different clusters survives if a parallel edge remains; otherwise only (cl d, cl e) and (cl e, cl d) are lost. |
| `Combinatorics.ClusterShortFace` | `loop-deletable`, `bigon-deletable`, `Parallel.pos-de`, `Parallel.pos-ed` | Edges of loop and bigon faces satisfy the deletion side conditions; the bigon's other edge keeps the cluster pair adjacent. |
| `Combinatorics.ClusterConnected` | `Conn`, `lift-conn`, `LoopConn.loop-conn`, `BigonConn.bigon-conn` | Connectivity of the real darts under σ and α is preserved by deleting a loop-face edge or a bigon-face edge. |
| `Combinatorics.ClusterContractConn` | `ContrConn.contract-conn` | Contracting a contractible edge (endpoints on different vertices) keeps the real darts connected. |
| `Combinatorics.Quasimorphism` | `sum-le` | For a quasimorphism φ of defect D on a group, if g is a product of conjugates of `r i` (i in s) and γ commutators, then Σ φ(r i) ≤ φ g + (3|s| + 4γ) D. Port of `IsQuasimorphism.sum_le` (Brooks, Bavard). |
| `Combinatorics.FreeWord` | `FreeGroup` | Free group on reduced words over letters with a decidable equality and an involution; multiplication cancels at the junction (`mulL`), associativity from `push-mul`, inverse `invL`. |
| `Combinatorics.Changes` | `distinct-le-changes` | A list without repetition whose entries all occur in `l` has length at most `changes l + 1`; `changes-++-lo/hi` bound changes of a concatenation. Port of `card_toFinset_le_changes`, `changes_append`. |
| `Combinatorics.CountingQuasimorphism` | `countingQuasimorphism`, `card-colours-le` | On the free group of reduced words, ψ l = (colour changes along the inverse word) − (changes along the word) is a quasimorphism of defect 3 (Brooks); if all letters of l have one colour, the distinct colours of the partners number at most ψ l + 1. |
| `Combinatorics.FinSelect` | `sel`, `sel-length`, `sel-unique`, `Σℤ` | The indices of `Fin n` selected by a Boolean predicate, as a list without repetition whose length is the count; integer sums over `Fin n`. |
| `Combinatorics.CardLe` | `Genus`, `pair-bound`, `Bound.pair-count` | Port of abc-lean `IsMapOfGenus.card_le`: in a map whose vertex words satisfy the genus condition `Genus M out γ` (universal over groups), among the vertices with a property P there are at most 12 (#P + γ) ordered pairs of different vertices joined by a dart, i.e. `PairBound γ (ecount M)`. With `Combinatorics.ClusterPairs.adm-of-pairs` this is `sum_min_le`. |
| `Combinatorics.CardLeSym` | `ecount-sym`, `adm-of-genus`, `length-unique` | If no vertex lists a dart twice, `ecount M` is symmetric (flipping darts is a bijection; duplicate-free lists with the same members have equal length). `adm-of-genus`: the word-form genus condition `Genus M out γ` implies `Adm γ (ecount M)`, the input of `ClusterDecay.Stages`. The Euler-genus to word-genus step is not proved. |
| `Combinatorics.FreeEval` | `eval`, `eval-mulL`, `eval-invL` | Universal property of the free group on reduced words (`Combinatorics.FreeWord`): a letter map with f (flip a) = (f a)⁻¹ extends to a homomorphism, so a word identity proved by computing reduced words holds in every group. |
| `Combinatorics.CrossingReduction` | `crossing-reduction` | In every group, x A y B x⁻¹ C y⁻¹ D = (C B A D) · [a, b] for explicit a, b: removing two crossing chords from a one-vertex word costs one commutator and reorders the segments. Checked by `refl` on reduced words in the free group on six generators. Algebraic step of the classification of one-face surfaces (Massey, Ch. 1). |
| `Combinatorics.ChordReduction` | `reduces-handles` | A word reduced to the empty word by deleting adjacent pairs d (fl d) and n crossing steps is, in every group, a product of n commutators (`Handles n g`). Planar chords cost nothing. The identification of n with the Euler genus of a rotation system is open. |
| `Combinatorics.MatchedReduction` | `matched-reduces` | Every matched word (each dart once, partner `fl d` present) has a trace of adjacent-pair deletions and n crossing steps (prefix allowed). Proof: the first letter either closes an adjacent pair, crosses a later pair, or encloses a matched block, which is searched recursively. n is not claimed minimal. |
| `Combinatorics.MatchedHandles` | `matched-product` | A matched word evaluates in every group to a product of n commutators. |
