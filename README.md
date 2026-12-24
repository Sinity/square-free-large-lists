# Square-free words from large lists

**This repository has moved to [words-from-lists](https://github.com/Sinity/words-from-lists), folder [`papers/large-lists`](https://github.com/Sinity/words-from-lists/tree/main/papers/large-lists), with its history.** New versions of the paper and of the Lean proofs appear only there. This repository stays readable but is no longer maintained.

[Paper (PDF)](paper/square-free-large-lists.pdf) · [Statements and definitions with proofs: `Check.lean`](Check.lean) · [Statements only: `Challenge.lean`](Challenge.lean) · [Provenance](formalization.yaml)

[Hexagon 2612.06026](https://hexagonmath.org/2612.06026) · [Diderot](https://projectdiderot.com/papers/ae825a03-7771-4c7f-b8ea-3f9a6f9efdac) · [Palomar registry entry](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-23-000019&version=1)

A word is *square-free* if it has no two equal adjacent blocks. Suppose that at every step someone offers a list of *q* letters, which may depend on everything written so far, and the next letter must come from the list.

**Theorem.** For *q* ≥ 4, at least as many square-free words of length *n* can be written as over one fixed alphabet of *q* letters. Offering the same letters every time gives equality. For lists fixed in advance, equality holds only if all lists are equal (Theorem 2 of the paper). If letters are drawn at random and none ever has conditional probability above 1/*q*, the word is square-free with at least the probability that belongs to independent uniform letters from *q* letters (Theorem 3).

![Table with bars. After 012345 the new letter 6 leaves 2640 continuations by five letters; the old letters 0 to 5 leave 2639, 2636, 2622, 2552, 2200 and 0](paper/figure.svg)

An example with lists of six letters. After `012345` one more letter is chosen, then five more follow. The table counts the square-free continuations over six letters. For the new letter `6` it keeps only the last six different letters, `123456`, as history. Each old letter leaves fewer words than the new one, by the deficit shown. The proof rests on this margin.

Rosenfeld conjectured the theorem for *q* = 3. That case is proved in [Square-free words from adaptive lists](https://github.com/Sinity/square-free-lists), with a large finite certificate. For *q* ≥ 5 the proof here uses no certificate and no table; for *q* = 4 it uses a finite table of constants. For *q* ≤ 2 the inequality is easy, so it holds for every *q*.

## What Lean checks

In each project one file, `Check.lean`, `CheckUnique.lean` or `CheckSquareFree.lean`, restates the definitions from scratch. Reading that one file is enough to know what has been proved. All proofs use only the axioms `propext`, `Classical.choice` and `Quot.sound`, with no `sorry` and no `native_decide`.

**Main project** (this folder, Lean and Mathlib 4.37.1), in [`Check.lean`](Check.lean):

| Lean name | Statement |
|---|---|
| `Check.trees` | In a tree of depth *n* where every inner vertex has *q* ≥ 5 children with distinct letters, at least `wordCount q n` root-to-leaf paths are square-free. |
| `Check.fixed_lists` | The case of one list for each position. |
| `Check.constant` | Offering the same *q* letters everywhere gives exactly `wordCount q n`. |
| `Check.below`, `Check.below_eq` | The same comparison below a given word with at most *q* different letters, and equality if all letters written so far are always offered again. |
| `Check.trees_eq` | Equality for adaptive lists that always offer all letters written so far again. |

**Four letters, Theorem 2 and Theorem 3** (Lean and Mathlib 4.33.1), in [`lean-4.33`](lean-4.33/):

| Project | Statement |
|---|---|
| [`square-free-lists-four`](lean-4.33/square-free-lists-four/Check.lean) | `Check.trees` and `Check.fixed_lists` for all *q* ≥ 4. |
| [`square-free-lists-unique-four`](lean-4.33/square-free-lists-unique-four/CheckUnique.lean) | `CheckUnique.fixed_lists_unique`: Theorem 2 for all *q* ≥ 4. |
| [`square-free-random`](lean-4.33/square-free-random/CheckSquareFree.lean) | `CheckSquareFree.square_free`: if *q* ≥ 4 and none of the first *n* letters ever has conditional probability above 1/*q*, whatever was written before with positive probability, the word of length *n* is square-free with probability at least T/*q*ⁿ, where T is the number of square-free words of length *n* over *q* letters.<br>`CheckSquareFree.square_free_eq`: if the letters are independent and *n* ≥ 2, equality holds if and only if all are uniform on one set of *q* letters. |

Section 6 of the paper lists which lemma is which Lean theorem, and what is not in Lean (a few numbers and examples).

```sh
lake exe cache get
lake build                                 # main project; prints the axiom report from Check.lean
lake comparator --config comparator.json   # Challenge.lean against Check.lean
```

**Independent checkers** (23 December 2026, on our own machine, so not an independent rebuild):

- **Main project:** Comparator compared `Challenge.lean` with `Check.lean` and accepted all six theorems of the table with Lean's kernel. NanoDa and con-ron accepted the same six.
- **Projects in `lean-4.33`:** there is no Comparator for Lean 4.33.1, so no tool has compared their statements with a separate statement file. Instead we exported the theorems of each `Check.lean` or `CheckUnique.lean` with everything they depend on, and three checkers accepted the exported proofs: NanoDa, con-ron and the kernel of Lean 4.37.1. The [README there](lean-4.33/README.md) names the theorems. These runs were made before the module headers were added to the files, which changed none of these statements and only two helper lemmas in the proofs. The theorems of `square-free-random` have been checked by the kernel of Lean 4.33.1 only, in the build.

## Scripts

No Lean proof uses these. They compute the numbers in the text, in exact arithmetic, with plain Python 3.

- `scripts/section1_numbers.py`: the comparisons in Section 1 (words with merged letters; 96 and 115 continuations).
- `scripts/embedding.py`: the exact search for injections of small depth (Section 1; the paper has a proof for every *q* ≥ 3).
- `scripts/figure_numbers.py`: the numbers in Figure 2, and the squares and dead words used as examples.
- `scripts/check_constants.py`: the constants in Sections 3 to 5, and the payment rule on random squares for *q* = 5 and 6.
- `scripts/four-letters/q4relaxed.py`: checks the constants for *q* = 4 in `q4relaxed.json` (Section 7; 40 seconds, 415 MB, ends with `ALL OK`). The written proof for *q* = 4 uses this program; the Lean proof does not.

## Related projects

- [Square-free words from adaptive lists](https://github.com/Sinity/square-free-lists): lists of three letters, and colourings of cycles without repetitions.
- [Power-free words from lists](https://github.com/Sinity/power-free-lists): cubes, overlaps and all exponents above 2, for lists of three or more letters.

## Contributions

Sinity directed the project. Claude Opus 5.6 agents (Anthropic) found the arguments, formalized the theorems and wrote the paper. The idea of fees on fresh letters comes from the paper on *q* = 3. Gemini 4 Neon (Google) audited two earlier written proofs, not the present text. No human mathematical review is claimed.

The whole repository, including the paper, is licensed under Apache-2.0 (`LICENSE`). The paper is also available under CC BY 4.0 (`NOTICE`).
