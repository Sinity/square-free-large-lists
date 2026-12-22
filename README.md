# Square-free words from large lists

[Paper (PDF)](paper/square-free-large-lists.pdf) · [Statements and definitions with proofs: `Check.lean`](Check.lean) · [Statements only: `Challenge.lean`](Challenge.lean) · [Provenance](formalization.yaml)

A word is *square-free* if it has no two equal adjacent blocks. Suppose that at every step someone offers a list of *q* letters, which may depend on everything written so far, and the next letter must come from the list.

**Theorem.** For *q* ≥ 5, at least as many square-free words of length *n* can be written as over one fixed alphabet of *q* letters. Offering the same letters every time gives equality. For lists fixed in advance, equality holds only if all lists are equal (Theorem 2 of the paper; a short written proof, not in Lean).

Rosenfeld conjectured this for *q* = 3. That case is proved in [Square-free words from adaptive lists](https://github.com/Sinity/square-free-lists), with a large finite certificate. The proof here is short and uses no certificate and no table. The case *q* = 4 is not settled here.

## What Lean checks

[`Check.lean`](Check.lean) restates the definitions from scratch. Reading that one file is enough to know what has been proved.

| Lean name | Statement |
|---|---|
| `Check.trees` | In a tree of depth *n* where every inner vertex has *q* ≥ 5 children with distinct letters, at least `wordCount q n` root-to-leaf paths are square-free. |
| `Check.fixed_lists` | The case of one list for each position. |
| `Check.constant` | Offering the same *q* letters everywhere gives exactly `wordCount q n`. |

The proof is in [`LargeLists/`](LargeLists/), about 3,800 lines. It uses only the axioms `propext`, `Classical.choice` and `Quot.sound`, with no `sorry` and no `native_decide`. Section 6 of the paper lists which lemma is which Lean theorem.

```sh
lake exe cache get
lake build                                 # prints the axiom report from Check.lean
lake comparator --config comparator.json   # Challenge.lean against Check.lean
```

Lean and Mathlib are pinned at 4.37.1, and every file is a Lean module. All project modules were built from a fresh clone in an empty directory, with the prebuilt Mathlib cache, and Comparator accepted the three statements with the Lean kernel, con-ron and NanoDa. This was done on our own machine, so it is not an independent rebuild.

## Scripts

No step of the proof uses these. They compute the numbers in the text, in exact arithmetic, with plain Python 3.

- `scripts/section1_numbers.py`: the comparisons in Section 1 (words with merged letters; 96 and 115 continuations) and the count 151152 in Section 7.
- `scripts/embedding.py`: the search behind the statement that the constant tree does not embed in every other tree.
- `scripts/figure_numbers.py`: the rows of Figure 1 and the word in Figure 2.
- `scripts/check_constants.py`: the constants in Sections 3 to 5, and the payment rule on random squares for *q* = 5 and 6.

## Contributions

Sinity directed the project. Claude Opus 5.6 agents (Anthropic) found the arguments, formalized the main theorem and wrote the paper. The idea of fees on fresh letters comes from the paper on *q* = 3. Gemini 4 Neon (Google) audited two earlier written proofs, not the present text. No human mathematical review is claimed.

The whole repository, including the paper, is licensed under Apache-2.0 (`LICENSE`). The paper is also available under CC BY 4.0 (`NOTICE`).
