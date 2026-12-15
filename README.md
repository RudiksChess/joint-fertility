# Joint stack-sorting fertilities of double-occurrence words

Rudik Rompich · December 2026 · Draft for independent review

[Read the paper](paper/main.pdf) · [TeX source](paper/main.tex) · [Review guide](REVIEW.md) · [Prior work and open questions](RESEARCH.md)

Can a single word in which every letter appears twice have exactly six hare preimages and six tortoise preimages? Yes. One such word is `2 1 5 3 5 6 4 4 6 2 1 3 7 7`. Run `python3 scripts/joint.py 2 3 6` to construct and check it.

More generally, let J be the pairs of preimage counts of the same nonempty double-occurrence target. **Four is the least positive integer scale** taking every positive integer pair into J. At the same time the proportion of positive integer pairs in J inside an N by N square tends to one.

## Proof map

All named declarations are in the namespace `Joint`. The formal counts refer to distinct input words under the pinned binary recursive maps.

| Result | Lean declarations |
| --- | --- |
| Theorem 1. All (rp,b) with r,p ≥ 2 and b ≥ r+4, and (2p,4) for p ≥ 2 | [composite_row and low_row](Joint.lean) |
| Corollary 6. Multiples of four, all positive rational ratios and composite diagonals | [scaled, rational_ratio and composite_diagonal](Joint.lean) |
| Lemma 7 and the small hare bounds used in Lemma 8 | [tortoise_bal and tortoise_unique](Joint/Balance.lean), [hare_small and hare_uniform](Joint/Hare.lean) |
| Theorem 2. No positive scale below four works | [small_hare and least_scale](Joint/Optimal.lean) |
| Corollary 9. Finite exceptional-set bound and density one | [missing_bound and density_one](density/Density.lean) |
| Theorem 10. Factor argument for separated second maxima and completion of a middle block | [prime_middle and realize_middle](Joint/Reduction.lean), [outerH and outerT](Joint/Cuts.lean) |

The small-count Lean proof uses direct inequalities on ordered cuts. The density proof uses Mathlib’s Chebyshev estimate. The text also gives an elementary sieve argument. Details of the specification and the limits of verification appear in [REVIEW.md](REVIEW.md).

## Reproduce the results

Install Git, elan, Python 3.9 or newer and a TeX distribution with pdfLaTeX and the article packages in main.tex. Use a C++17 compiler for the cross-check and full search replay. Initial builds require network access. Run from the project root.

| Command | Coverage |
| --- | --- |
| `bash scripts/verify.sh` | Lean 4.29.0 builds and axiom checks for both packages, finite Python tests, saved diagonal witnesses, enumeration totals and an isolated compile of the TeX ZIP |
| `bash scripts/verify.sh --core` | Same checks except the Mathlib density package |
| `bash scripts/verify-density.sh` | Density proof and its axiom audit alone |
| `bash scripts/crosscheck.sh` | After the core build, compare C++ hare, tortoise and binary hare cut counts against direct forward simulations on 39,502 targets through length seven |
| `bash scripts/replay-diagonal.sh` | Recompile the C++ searches, rerun all eight alphabet sizes and all middle blocks through length twelve, then compare with the saved files |
| `python3 scripts/preprint.py` | Regenerate the PDF and source ZIP after editing the manuscript and metadata |

The density package has its own Lake manifest so the core build needs only [uniform_fertility at ef4b10c](https://github.com/RudiksChess/stack-sorting-fertility/tree/ef4b10c9fc8605f5471339567969b3abc9f3d580). The earlier paper's [attribution correction](https://github.com/RudiksChess/stack-sorting-fertility/pull/1) changed no Lean definitions. The separate density build downloads a larger Mathlib cache.

## What remains open here

No prime diagonal value appeared in the exhaustive search through eight letters. The finite results are computational. Whether any larger word realizes (5,5) remains unresolved. The manuscript discloses the assistance of OpenAI Codex. External review and novelty confirmation are pending.
