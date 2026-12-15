# Research notes · December 14, 2026

## What is already known?

1. Defant and Kravitz, [Stack-sorting for words](https://ajc.maths.uq.edu.au/pdf/77/ajc_v77_p051.pdf), pose the separate double-occurrence spectra problem in Question 5.4. The [arXiv version](https://arxiv.org/abs/1809.09158) numbers this Question 6.4.
2. Zixuan He, [Fertility and two-pass sorting of repeated-letter words](https://doi.org/10.5281/zenodo.24665846), November 30, 2026, section 2 and Theorem 1, gives ordered splits and solves both separate spectra. The witnesses can differ. The two-pass recurrences concern successive applications of a map. The common target in the joint question imposes a different condition.
3. Rompich, [Stack-sorting fertilities of uniform words](https://github.com/RudiksChess/stack-sorting-fertility), December 2026, gives a construction for every fixed multiplicity at least two. The revised paper credits He for the double-occurrence case.
4. Defant, Engen and Miller, [Stack-sorting, set partitions, and Lassalle’s sequence](https://arxiv.org/abs/1809.01340), connect unique sorting and descents for permutations. Equal letters require a separate argument in the present balance lemmas.

Searches included arXiv, journal references and OpenAlex using variants of stack-sorting, hare, tortoise, fertility, preimages and repeated letters. The earlier He preprint was located through OpenAlex and checked against the Zenodo text. No same-target scaling theorem was located in these sources. Priority remains unconfirmed.

A follow-up search checked the Zenodo account of the cited paper for both map names, joint spectra, simultaneous fertility and preimages. [He’s paper on the twice-tortoise bound](https://doi.org/10.5281/zenodo.25065326) compares numbers of passes to reach sorted order. [Campbell and Rampersad](https://dmtcs.episciences.org/en/articles/18117) count different outputs on factors of a word. Neither of those statistics specifies two inverse-image cardinalities of one target. This was a targeted search of searchable metadata and relevant texts. It cannot rule out uncatalogued work or results expressed in other terminology.

## Prime diagonal

For which primes p ≥ 5 does (p,p) occur? Theorem 2 rules out 2 and 3 via the small-count obstruction. The positive composite cases are settled by Corollary 6. No finite negative experiment resolves the remaining question.

- **Direct enumeration.** Relabel by rank. Positive hare count forces the maximum pair to be terminal. For alphabet size q this leaves (2q−2)! / 2^(q−1) possible targets. The first two columns of [diagonal.txt](scripts/diagonal.txt) record q and the number visited. Each later entry gives a distinct diagonal value and one witness. Through eight letters no prime occurs. A witness for (5,5) would need at least nine distinct letters.
- **Independent small check.** [obstruction.py](scripts/obstruction.py) enumerates the inputs and compares forward histograms. The positive diagonal sets through five letters are {1}, ∅, ∅, ∅ and {4,8}, consistent with the inverse recursion.
- **Separated case.** Write the target as AvBvCnn with B,C nonempty and all the letters of ABC below v < n. A prime diagonal p forces the same number p for the binary hare cut count of B and the ordinary tortoise count of B. Conversely any such B of multiplicity at most two can be completed. [middle.cpp](scripts/middle.cpp) enumerates these blocks by inserting ranks and singleton repeats. A block ending below its maximum has no tortoise preimage. The candidate count by length is independently derived in [check-middle.py](scripts/check-middle.py).
- **Next step.** Analyze the other placements of v, especially consecutive copies and an empty C. The product formula for separated maxima cannot be applied there. Enumerating ways for several positive cut contributions to sum to five may settle the first prime case.

The [recorded middle-block counts](scripts/middle.txt) sum to 1,806,336,383 through length 12. The run found no prime equality. This gives a lower bound of 13 for the middle block in the separated case. It gives no restriction on a block in a different shape.
