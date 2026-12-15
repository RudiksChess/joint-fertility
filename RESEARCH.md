# Research notes · December 14, 2026

## What is already known?

1. Defant and Kravitz, [Stack-sorting for words](https://ajc.maths.uq.edu.au/pdf/77/ajc_v77_p051.pdf), pose the separate double-occurrence spectra problem in Question 5.4. The [arXiv version](https://arxiv.org/abs/1809.09158) numbers this Question 6.4.
2. Zixuan He, [Fertility and two-pass sorting of repeated-letter words](https://doi.org/10.5281/zenodo.24665846), November 30, 2026, section 2 and Theorem 1, gives ordered splits and solves both separate spectra. The witnesses can differ. The two-pass recurrences concern successive applications of a map. The common target in the joint question imposes a different condition.
3. Rompich, [Stack-sorting fertilities of uniform words](https://github.com/RudiksChess/stack-sorting-fertility), December 2026, gives a construction for every fixed multiplicity at least two. Its double-occurrence specialization overlaps with He. Any submission should credit that earlier result.
4. Defant, Engen and Miller, [Stack-sorting, set partitions, and Lassalle’s sequence](https://arxiv.org/abs/1809.01340), connect unique sorting and descents for permutations. Equal letters require a separate argument in the present balance lemmas.

Searches included arXiv, journal references and OpenAlex using variants of stack-sorting, hare, tortoise, fertility, preimages and repeated letters. The earlier He preprint was located through OpenAlex and checked against the Zenodo text. No same-target scaling theorem was located in these sources. Priority remains unconfirmed.

## Next experiment

For which primes p ≥ 5 does (p, p) occur? In particular, can a single double-occurrence word have exactly five preimages under each map?

The positive diagonal values for alphabets of sizes 1 through 5 are respectively {1}, ∅, ∅, ∅ and {4, 8}. The script [obstruction.py](scripts/obstruction.py) enumerates input words and compares the two histograms by target. Relabeling by rank preserves comparisons and hence both counts. A witness for (5, 5) would need at least six letters.

For a structural approach, classify the nonzero terms in the ternary hare split at the doubled maximum when their sum is five. A single term of weight five would force one factor of five and two factors of one. Several terms can sum to a prime, so a proof based only on factorization would miss cases. Track the binary tortoise cuts across those same boundaries.
