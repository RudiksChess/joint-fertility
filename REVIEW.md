# Independent review guide

**Joint stack-sorting fertilities of double-occurrence words**
Rudik Rompich · rom19857@uvg.edu.gt

The [manuscript](paper/main.pdf) is a research draft. Independent feedback is especially valuable on the interpretation of the two maps, the scope of the prime reduction, and the literature. This guide separates the checks that Lean can perform from those that need a reader.

## Questions for a reviewer

1. Do the first-maximum and last-maximum binary rules in Section 2 agree with both maps in [Defant and Kravitz, Definition 1.1](https://ajc.maths.uq.edu.au/pdf/77/ajc_v77_p051.pdf)? In particular, check equality of adjacent maxima. This is the boundary between the published definitions and the Lean specification.
2. Does the example in Section 4 give six **distinct inputs** under each map for a single output? The two inverse sets need not coincide. The counts concern words, so copies of the same letter carry no labels.
3. Check the balance argument for equal adjacent letters in Sections 5 and 6. For a nonconstant double-occurrence word with small positive hare count the conclusion needed is balance at most zero. A constant target needs separate treatment.
4. In Section 7 check the finite exceptional-set estimate and elementary sieve. Lean uses the same finite bound followed by Mathlib’s Chebyshev estimate. Each pair is counted once regardless of how many witnesses exist.
5. In Section 8 check why both B and C must be nonempty and where primality forces the two unit factors. The reduction leaves adjacent copies of the second maximum and the empty tail case unresolved.
6. Is the same-target problem or the universal scaling factor known under other terminology? In particular, do any forest identities already imply the product construction or its converse? See [literature notes](RESEARCH.md).

## Formal and numerical evidence

Run the commands in the [README](README.md). Inspect the displayed predicate in Audit.lean and compare it with Section 1. Both existential witnesses for the two counts use the same w. The audit checks axiom dependencies, not priority or historical attribution. The two large searches use a shared interval algorithm. They address different families and cannot be treated as independent replications of one another. Separate forward histogram checks cover small alphabets.

## Before submission

- The author should review the text, proofs, references, affiliations and AI disclosure, and take responsibility for the submitted work. Obtain a combinatorics reader’s feedback and track any corrections in the source.
- Confirm the target journal’s preprint and AI policies. Check [arXiv moderation](https://info.arxiv.org/help/moderation/index.html), [endorsement](https://info.arxiv.org/help/endorsement.html) and [TeX requirements](https://info.arxiv.org/help/submit_tex.html) when submitting.
- Make the exact proof sources and computational records available to readers, then add the stable link to the manuscript or metadata. Rebuild the ZIP with `python3 scripts/preprint.py` and verify the [metadata](paper/metadata.md). Compare the arXiv preview with the local PDF before finalizing.

## Suggested note to an independent reader

> Dear colleague,
>
> I would appreciate your assessment of a draft about the two preimage counts of a single double-occurrence word under hare and tortoise. The main claims are that four is the least universal scaling factor and that the attainable pairs have density one. The draft credits Zixuan He for the separate spectra. I would especially welcome references on simultaneous counts and a check of the prime-diagonal reduction in Section 8. The accompanying Lean proofs, search code and AI disclosure are included so you can assess the methods directly.
>
> Best regards, Rudik Rompich
