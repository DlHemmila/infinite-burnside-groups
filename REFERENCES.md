# References and mathematical credits

This list records the sources and public versions available through **1 January 2027**. The indices in $B(m,n)$ denote rank and exponent, respectively. All results below about infinitude of $B(m,n)$ concern $m\ge 2$.

## The statements in this project

The definitions are in `InfiniteBurnside/Statement.lean` and the proofs are collected in `InfiniteBurnside/Check.lean`. The theorem `odd_from_93` covers every odd $n\ge93$ and `even_from_366` every even $n\ge366$. Together they give `all_from_365`. The theorem `eight_from_240` covers multiples of eight starting at 240.

The combined bound of 365 uses the quotient $B(m,n)\twoheadrightarrow B(m,d)$ for $d\mid n$. If $8\nmid n$, then $n$ is its odd part times 1, 2 or 4. An odd part below 93 would give $n\le 4\cdot91=364$. For $8\mid n$ and $n\ge365$, the theorem `eight_from_240` applies directly.

## Ideas used in the proofs

**Ranks and power relations.** The construction in stages goes back to P. S. Novikov and S. I. Adian, [*Infinite periodic groups*, I](https://www.mathnet.ru/eng/im2699) (1968), and Adian, [*The Burnside Problem and Identities in Groups*](https://link.springer.com/book/9783642669347) (1979). In the odd proof, organizing relations by nested powers and controlling representatives through successive quotients follows the strategy of Atkarskaya, Rips and Tent. We also draw on the subsequent work of Matveeva, Miasnikov and Stepanov and of Matveeva and Miasnikov. See in particular the [full proof at 449](https://maidenhead.solutions/projects/burnside/files/burnside-449-proof-2026-12-06.pdf) and [full proof at 413](https://maidenhead.solutions/projects/burnside/files/burnside-413-proof-2026-12-10.pdf), §§2–3 and 11–12 of the proof at 449, and §§2–3 and 17–18 of the proof at 413. The present proof uses unbordered turns of periodic words, preferred paths and projections from the two ends of a line.

**Periods and cuts.** The agreement test for periodic sequences, `period_bound` in `Odd/Frame/Burnside/Paths/Runs.lean`, uses the sum-of-periods form of the phenomenon studied by N. J. Fine and H. S. Wilf, [*Uniqueness theorems for periodic functions*](https://doi.org/10.1090/S0002-9939-1965-0174934-9) (1965). The choice in `Odd/Frame/Burnside/Words/CriticalCuts.lean` of a maximal suffix in each of two opposite orders follows M. Crochemore and D. Perrin, [*Two-way string-matching*](https://doi.org/10.1145/116825.116845) (1991), §3. Here the cuts are used to extend an unbordered interval to a whole turn.

**Thue–Morse.** Both proofs use prefixes of the binary Thue–Morse word. The odd proof also uses the square-free word obtained by counting the ones between successive zeros. See J.-P. Allouche and J. Shallit, [*The ubiquitous Prouhet–Thue–Morse sequence*](https://cs.uwaterloo.ca/~shallit/Papers/ubiq15.pdf) (1999), Theorem 1 and Corollary 1, for both results of Thue. For the use of the binary sequence to control decisions on periodic occurrences, see also [Matveeva and Miasnikov II](https://maidenhead.solutions/projects/burnside/files/burnside-413-proof-2026-12-10.pdf). The six-lap construction here permutes and rescales the ternary alphabet to give the three thresholds 15, 20 and 25.

**Projections and rotations.** The idea of strengthening coarse projection bounds to exact equalities comes from M. Bestvina, K. Bromberg, K. Fujiwara and A. Sisto, [*Acylindrical actions on projection complexes*](https://arxiv.org/abs/1711.08722), §4. For rotating families in general see F. Dahmani, V. Guirardel and D. Osin, [*Hyperbolically embedded subgroups and rotating families in groups acting on hyperbolic spaces*](https://arxiv.org/abs/1111.7048). For the method of adjoining orbits of rotations, see M. Clay, J. Mangahas and D. Margalit, [*Right-angled Artin groups as normal subgroups of mapping class groups*](https://arxiv.org/abs/2001.10587), and M. Bestvina, R. Dickmann, G. Domat, S. Kwak, P. Patel and E. Stark, [*Free products from spinning and rotating families*](https://arxiv.org/abs/2010.10735), §4.

**Finite subgroups at even exponents.** The Burnside structures, staircase and six-conjugate argument in `InfiniteBurnside/Even` follow I. G. Lysenok, [*Burnside structures of finite subgroups*](https://www.mathnet.ru/eng/im747) (2007), especially Definition 2.2, Proposition 2.5, Definition 3.3, Proposition 3.4 and Theorem 1. Lysenok assumes $16\mid n$. The development here proves the recurrence for six consecutive conjugates of an element, for the structures it needs and for $8\mid n$, in `Eight.lean` and `Six.lean`. For background see S. V. Ivanov, [*The free Burnside groups of sufficiently large exponents*](https://experts.illinois.edu/en/publications/the-free-burnside-groups-of-sufficiently-large-exponents/) (1994), I. G. Lysenok, [*Infinite Burnside groups of even exponent*](https://www.mathnet.ru/eng/im77) (1996), and R. Coulon, [*Infinite periodic groups of even exponents*](https://arxiv.org/abs/1810.08372).

## Even exponents in the literature

S. V. Ivanov and I. G. Lysenok announced independently in 1992 that $B(m,n)$ is infinite for all sufficiently large $n$, powers of two included. Ivanov's full proof (1994) gives all $n\ge2^{48}$: its construction for even exponents treats multiples of $2^9$, and the others follow from the odd case. Lysenok's (1996) gives all $n\ge8000$. Both papers are linked above.

## Odd exponents in the literature and in Lean

The bounds refer to the linked versions. The repository links identify source statements. The inclusion of a repository here makes no assertion about independent verification or priority.

- S. I. Adian, [*New estimates of odd exponents of infinite Burnside groups*](https://www.mathnet.ru/eng/tm3625) (2015), §§11–15, outlines an argument at 101.
- A. Atkarskaya, E. Rips and K. Tent, [*The Burnside problem for odd exponents*](https://arxiv.org/abs/2303.15997v5), 557. E. Judin and S. Rocca formalized this result in [BurnsideART](https://github.com/ster-oc/BurnsideART/tree/0867213716690d4c0a67145f385e1db94d74a59e).
- E. Judin and S. Rocca, [*Free Burnside groups of odd exponent: from 557 to 491*](https://arxiv.org/abs/2611.40101v1), with [BurnsideX](https://github.com/eliasjudin/BurnsideX/tree/a9d4bb3b2f61dd456382ed014aa0bbb9ef75ba3c). Their treatment of matching neighborhoods provided a comparison for the local word estimates.
- M. Matveeva, A. Miasnikov and V. Stepanov, [*The free Burnside groups of odd exponent I. Exponents at least 449: an outline of the proof*](https://arxiv.org/abs/2612.09287v2).
- M. Matveeva and A. Miasnikov, *The free Burnside groups of odd exponent*, [II, 413](https://arxiv.org/abs/2612.16724v1), [III, 377](https://arxiv.org/abs/2612.16724v2) and [IV, 333](https://arxiv.org/abs/2612.16724v3). These are three versions of one arXiv record. See [the full proofs](https://maidenhead.solutions/projects/burnside/) and M. Matveeva’s [BurnsideOdd](https://github.com/ai-math-edu-lab/BurnsideOdd/tree/8d8db063b35bf8a94c387cc18c4b2736c2fcbdc1) formalization.
- On the formalization of the proof at 557 and the corrections made to its printed version, see Matveeva, Miasnikov and Stepanov, [Appendix A](https://arxiv.org/abs/2612.09287v2).
- A. Y. Kanel-Belov, A. Beletsky (also spelled Beletskiy), V. Kirova and I. Dorofeev gave the following Lean statements in December 2026.

| Source | Exponents in the statement |
| --- | --- |
| [burnside-201-lean](https://github.com/qft98romanov-hash/burnside-201-lean/blob/6cf54c4f7dbb0119035dca47a5733cc499ce6331/CheckResult.lean#L3-L7) | All odd $n\ge201$ |
| [Burnside-195-Lean](https://github.com/qft98romanov-hash/Burnside-195-Lean/blob/95c9e2b373504cbf56b1e72e5d58901f564b91ba/CheckResult.lean#L4-L16) | 195 and its positive multiples |
| [burnside-191, 30 December](https://github.com/qft98romanov-hash/burnside-191/blob/d1b68853479660b776d68fcf234477dcdcb36010/CheckResult.lean#L5-L9) | All odd $n\ge191$ |

During development, [the 201 notes](https://github.com/qft98romanov-hash/burnside-201-lean/blob/6cf54c4f7dbb0119035dca47a5733cc499ce6331/CHANGES.md) suggested extracting a forced overlap from a failed estimate. [Lemma 4.2 in IV](https://arxiv.org/html/2612.16724v3#S4) suggested comparing the two ends together. The [195 comparison](https://github.com/qft98romanov-hash/Burnside-195-Lean/blob/95c9e2b373504cbf56b1e72e5d58901f564b91ba/Burnside253/HushGates.lean) and [191 stage step](https://github.com/qft98romanov-hash/burnside-191/blob/d1b68853479660b776d68fcf234477dcdcb36010/Stage31.lean#L938-L964) informed experiments on changed neighboring decisions and exceptional ends.

## Formalization

Earlier work on this project consulted Mariia Matveeva’s [BurnsideOdd formalization](https://github.com/ai-math-edu-lab/BurnsideOdd/tree/aefa568aa1ac53632a4c4ec0afaee3e11c4a15a7) to check which hypotheses were used in the proof for odd exponents starting at 413. The odd proof imports no external Burnside development.

The Lean developments listed above were consulted for ideas, for comparison and for the hypotheses of earlier results. Several of them are licensed under GPLv3. Before the release all Lean files were compared with the linked versions. Two short lemmas on words that were close to BurnsideOdd were then written anew, and no matching proof passages were found in this version. To our knowledge it contains no source code or proof text from these developments.

The odd development uses [Lean 4.28.0](https://github.com/leanprover/lean4/tree/v4.28.0) and its standard library. The even development and the common group statement use [Mathlib v4.28.0](https://github.com/leanprover-community/mathlib4/tree/v4.28.0). The additional corollaries `novikov_adian_burnside_odd` and `ivanov_burnside_even` in `Check.lean` adopt the statements of two problems of Lean Eval ([odd exponents](https://github.com/leanprover/lean-eval/blob/10ac19299d3ac23f2b6ff1a17611d6b2298154d0/LeanEval/GroupTheory/NovikovAdianBurnsideOdd.lean), [even exponents](https://github.com/leanprover/lean-eval/blob/10ac19299d3ac23f2b6ff1a17611d6b2298154d0/LeanEval/GroupTheory/IvanovBurnsideEven.lean), [Apache 2.0](https://github.com/leanprover/lean-eval/blob/10ac19299d3ac23f2b6ff1a17611d6b2298154d0/LICENSE)). They follow from `odd_from_93` and `eight_from_240`.
