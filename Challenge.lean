module

public import Mathlib

@[expose] public section

/-!
# Square-free words from large lists

A word is square-free if it has no two equal adjacent nonempty blocks. Suppose that every step
offers a list of `q` letters, which may depend on the whole word written so far, and the next
letter must come from it. For `q ≥ 5` at least as many square-free words of length `n` can be
written as over one fixed alphabet of `q` letters (`trees`). The same holds for one list for each
position (`fixed_lists`), and offering the same letters every time gives equality (`constant`).

This file has the definitions and the statements. The proofs are in `Check.lean`, which repeats
both, and in `LargeLists/`.
-/

namespace Check

/-- In every pair of adjacent, equally long nonempty blocks, at least one
corresponding pair of letters differs. Positions are indexed from zero. The two long
terms only prove that the positions `start + j` and `start + len + j` are below `n`. -/
def SquareFree {α : Type} {n : ℕ} (w : Fin n → α) : Prop :=
  ∀ (start len : ℕ), 0 < len → (h : start + 2 * len ≤ n) →
    ∃ j : Fin len,
      w ⟨start + j.val, Nat.lt_of_lt_of_le (Nat.add_lt_add_left j.isLt start)
          (Nat.le_trans (Nat.add_le_add_left (Nat.le_mul_of_pos_left len Nat.two_pos) start) h)⟩ ≠
      w ⟨start + len + j.val, Nat.lt_of_lt_of_le (Nat.add_lt_add_left j.isLt (start + len))
          (Nat.le_trans (Nat.le_of_eq ((Nat.add_assoc start len len).trans
            (congrArg (start + ·) (Nat.two_mul len).symm))) h)⟩

/-- Square-free words of length `n` over one alphabet of `q` letters. -/
noncomputable def wordCount (q n : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter (fun w : Fin n → Fin q => SquareFree w)).card

/-- Square-free words with the letter at position `i` taken from `L i`. -/
noncomputable def listCount {α : Type} {n : ℕ} (L : Fin n → Finset α) : ℕ := by
  classical
  exact (Finset.univ.filter
    (fun w : (i : Fin n) → ↥(L i) => SquareFree (fun i => (w i).val))).card

/-- A word with no factor `u u`, `u` nonempty. -/
def Good {α : Type} (w : List α) : Prop :=
  ∀ (x u y : List α), u ≠ [] → w ≠ x ++ u ++ u ++ y

/-- Words of length `n` in which the letter written after each prefix `u` is in `choices u`.
These are the root-to-leaf paths of a tree of depth `n`. -/
def paths {α : Type} (choices : List α → Finset α) (n : ℕ) : Set (List α) :=
  {w | w.length = n ∧ ∀ u a v, w = u ++ a :: v → a ∈ choices u}

/-- Words `v` of length `k` that follow `u` when the letter written after each prefix `w`
is in `choices w`. -/
def pathsFrom {α : Type} (choices : List α → Finset α) (u : List α) (k : ℕ) : Set (List α) :=
  {v | v.length = k ∧ ∀ x a y, v = x ++ a :: y → a ∈ choices (u ++ x)}

/-- One list for each position. -/
theorem fixed_lists (q : ℕ) (hq : 5 ≤ q) (n : ℕ) (α : Type) (L : Fin n → Finset α)
    (hL : ∀ i, (L i).card = q) : wordCount q n ≤ listCount L := by
  sorry

/-- The number of square-free root-to-leaf paths is at least `wordCount q n`. -/
theorem trees (q : ℕ) (hq : 5 ≤ q) (n : ℕ) (α : Type) (choices : List α → Finset α)
    (h : ∀ u : List α, u.length < n → (choices u).card = q) :
    wordCount q n ≤ Set.ncard {w ∈ paths choices n | Good w} := by
  sorry

/-- Equality for constant lists: the tree that offers the same `q` letters after every prefix
has exactly `wordCount q n` square-free paths. -/
theorem constant (q n : ℕ) (α : Type) (A : Finset α) (hA : A.card = q) :
    Set.ncard {w ∈ paths (fun _ => A) n | Good w} = wordCount q n := by
  sorry

/-- Theorem 1 below a square-free word `u` with at most `q` different letters. The map `e`
names these letters in the constant alphabet. -/
theorem below (q : ℕ) (hq : 5 ≤ q) (k : ℕ) (α : Type) (choices : List α → Finset α)
    (u : List α) (hu : Good u) (e : α → Fin q) (he : ∀ a ∈ u, ∀ b ∈ u, e a = e b → a = b)
    (h : ∀ v : List α, v.length < k → (choices (u ++ v)).card = q) :
    Set.ncard {v : List (Fin q) | v.length = k ∧ Good (u.map e ++ v)} ≤
      Set.ncard {v ∈ pathsFrom choices u k | Good (u ++ v)} := by
  sorry

/-- Equality if all letters of the word written so far are offered again each time. -/
theorem below_eq (q k : ℕ) (α : Type) (choices : List α → Finset α)
    (u : List α) (e : α → Fin q) (he : ∀ a ∈ u, ∀ b ∈ u, e a = e b → a = b)
    (h : ∀ v ∈ pathsFrom choices u v.length, v.length < k → Good (u ++ v) →
      (choices (u ++ v)).card = q ∧ ∀ a ∈ u ++ v, a ∈ choices (u ++ v)) :
    Set.ncard {v ∈ pathsFrom choices u k | Good (u ++ v)} =
      Set.ncard {v : List (Fin q) | v.length = k ∧ Good (u.map e ++ v)} := by
  sorry

/-- The tree in which every word is offered its own letters again has `wordCount q n`
square-free paths. -/
theorem trees_eq (q : ℕ) (hq : 1 ≤ q) (n : ℕ) (α : Type) (choices : List α → Finset α)
    (h : ∀ u ∈ paths choices u.length, u.length < n → Good u →
      (choices u).card = q ∧ ∀ a ∈ u, a ∈ choices u) :
    Set.ncard {w ∈ paths choices n | Good w} = wordCount q n := by
  sorry

end Check
