# Joint stack-sorting fertilities of double-occurrence words

Rudik Rompich · Research draft · December 2026

[Read the draft](paper/main.pdf) · [LaTeX](paper/main.tex) · [Lean theorems](Joint.lean) · [Literature and research questions](RESEARCH.md)

For one nonempty target word with each letter appearing twice, count the inputs that sort to it under hare and under tortoise. Which pairs of counts occur?

The target `2 1 5 3 5 6 4 4 6 2 1 3 7 7` has exactly six preimages under each map. To reproduce it, run `python3 scripts/joint.py 2 3 6`. The arguments are r, p and b. The counts are rp and b.

| Claim | Evidence |
| --- | --- |
| (rp, b) occurs for r, p ≥ 2 and b ≥ r + 4 | Lean, Joint.composite_row |
| (2p, 4) occurs for p ≥ 2 | Lean, Joint.low_row |
| Every positive pair multiplied by four occurs | Lean, Joint.scaled |
| Every positive rational occurs as a ratio | Lean, Joint.rational_ratio |
| Every composite d occurs as (d, d) | Lean, Joint.composite_diagonal |
| No smaller positive integer scale works | Written proof, sections 5–6 |
| The proportion of attainable pairs in positive integer squares tends to one | Written proof, section 7 |

## Reproduce the checks

Install Lean via elan, Git, Python 3.9 or newer, and a TeX distribution with latexmk and pdfLaTeX. Run `bash scripts/verify.sh` in this directory. The first build needs network access to fetch the pinned [sorting definitions and counting lemmas](https://github.com/RudiksChess/stack-sorting-fertility/tree/ef4b10c9fc8605f5471339567969b3abc9f3d580).

The script builds the Lean library, checks the axioms of five theorems, runs finite tests and compiles the PDF. To inspect the axiom report separately, run `lake env lean Audit.lean` after building. The Python generator is intended for small examples and uses recursion.

[Joint/Cuts.lean](Joint/Cuts.lean) computes the cut counts. [Joint/Blocks.lean](Joint/Blocks.lean) constructs blocks and completes multiplicities. [Joint.lean](Joint.lean) connects these results to the cardinalities of the two inverse images of the same target.

The draft records the use of OpenAI Codex. Independent review of the mathematics and literature is pending.
