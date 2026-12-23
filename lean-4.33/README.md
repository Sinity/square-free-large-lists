# Four letters, and equality for fixed lists

Four Lake projects that use Lean and Mathlib 4.33.1. They are not part of the build in the main folder, which uses 4.37.1. Keep them side by side, since they import each other by path.

| Folder | Content |
|---|---|
| [`square-free-lists-four`](square-free-lists-four/) | Theorem 1 of the [paper](../paper/square-free-large-lists.pdf) for all *q* ≥ 4: `Check.trees` and `Check.fixed_lists`. |
| [`square-free-lists-unique-four`](square-free-lists-unique-four/) | Theorem 2 for all *q* ≥ 4: `CheckUnique.fixed_lists_unique`. It joins the project above with the next one. |
| [`square-free-lists-unique`](square-free-lists-unique/) | The proof that Theorem 2 follows from Theorem 1, for every *q* ≥ 4 (`Check.fixed_lists_of_trees`). |
| [`square-free-lists-five`](square-free-lists-five/) | The proof of Theorem 1 for *q* ≥ 5 for this version of Lean. |

In each folder `Check.lean` (`CheckUnique.lean` in the second) restates the definitions from scratch, has the statements and prints the axioms. All use only `propext`, `Classical.choice` and `Quot.sound`. There is no `sorry` and no `native_decide`.

Comparator does not exist for Lean 4.33.1. Instead, on 23 December 2026, we exported these theorems with everything they depend on, and NanoDa, con-ron and the kernel of Lean 4.37.1 accepted all of them:

| Folder | Theorems |
|---|---|
| `square-free-lists-four` | `Check.trees`, `Check.fixed_lists` |
| `square-free-lists-unique-four` | `CheckUnique.fixed_lists_unique` |
| `square-free-lists-unique` | `Check.fixed_lists`, `Check.fixed_lists_of_trees` |
| `square-free-lists-five` | `Check.trees`, `Check.fixed_lists` |

This checks the proofs. That the statements say what the paper says has to be read in the `Check` files.

## Building

    cd square-free-lists-four
    lake exe cache get
    lake build
    lake env lean Check.lean

In the other folders `lake build` is enough; in `square-free-lists-five`, also run `lake env lean Check.lean`.

The 90 modules of `square-free-lists-four` were compiled one at a time in 38 minutes (23 December 2026), with Mathlib and `square-free-lists-five` already built. The largest process used 3.0 GB of its own memory (`GapData/Short6`). `lake build` compiles several modules at once and needs correspondingly more. With little memory, build the modules in `Data/`, `FeeData/` and `GapData/` one by one first, for example `lake build FourLists.GapData.Short6`.

## Four letters

Section 7 of the paper has the written proof. The Lean proof has the same steps, and its constants come from the same certificate, [`q4relaxed.json`](../scripts/four-letters/q4relaxed.json). W(k) is the number of square-free words of k+1 letters with a fixed first letter, and F(w, k) the number of square-free continuations of w by k letters.

1. **Payment** (`Weights`, `Payers`, `Split`). Every word with a square whose parent is square-free is paid for by earlier edges that write a new letter, with weights that add up to 1.
2. **Tables for every length** (`Kills` to `Tables`). Bounds for F(w, k)/W(k) for a finite set of words w, and 0.3797 ≤ W(k−1)/W(k) ≤ 0.3845 for k > 10. `tables_sound` is the induction.
3. **Old against new letter** (`Exchange`, `ExchangeStep`, `ExchangeAll`). An old letter never has more continuations than a new one.
4. **Fees** (`FeeBound`, `FeeRow`, `FeeCtx`) and **gaps** (`GapStep`, `LongGaps`, `LongStep`, `GapAll`), by the type of the word before the edge.
5. **Assembly** (`Main`).

The tables in `Data/`, `FeeData/`, `GapData/` and `Split/` were written by the `generate.py` in the same folder, from the two files in [`scripts/four-letters`](../scripts/four-letters/). The kernel makes all calculations with them itself (`decide +kernel`), so neither the scripts nor the certificate are trusted. To write the tables again, in this order:

    C=../../scripts/four-letters
    python3 FourLists/Split/generate.py $C/q4relaxed.json
    python3 FourLists/Data/generate.py $C
    python3 FourLists/FeeData/generate.py $C
    python3 FourLists/GapData/generate.py $C
