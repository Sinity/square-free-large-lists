module

public import UniqueLists

/-!
Independent copy of the definitions and the statements, in a fresh namespace.
Reading this file is enough to know what has been proved.
-/

@[expose] public section

namespace Check

/-- In every pair of adjacent, equally long nonempty blocks, at least one
corresponding pair of letters differs. Positions are indexed from zero. -/
def SquareFree {α : Type} {n : ℕ} (w : Fin n → α) : Prop :=
  ∀ (start len : ℕ), 0 < len → (h : start + 2 * len ≤ n) →
    ∃ j : Fin len,
      w ⟨start + j.val, by omega⟩ ≠ w ⟨start + len + j.val, by omega⟩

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

/-- Words of length `n` in which the letter written after each prefix `u` is in `choices u`. -/
def paths {α : Type} (choices : List α → Finset α) (n : ℕ) : Set (List α) :=
  {w | w.length = n ∧ ∀ u a v, w = u ++ a :: v → a ∈ choices u}

/-- Lists of `q ≥ 5` letters, fixed in advance, allow at least as many square-free words as one constant
list, with equality exactly if all lists are equal. -/
theorem fixed_lists (q : ℕ) (hq : 5 ≤ q) (n : ℕ) (α : Type) (L : Fin n → Finset α)
    (hL : ∀ i, (L i).card = q) :
    wordCount q n ≤ listCount L ∧ (listCount L = wordCount q n ↔ ∀ i j, L i = L j) :=
  ⟨LargeLists.lists q hq n L hL, UniqueLists.unique_five hq L hL⟩

/-- The same for one `q ≥ 4` and one `n`, if the inequality `trees` for adaptive lists is known there. -/
theorem fixed_lists_of_trees (q : ℕ) (hq : 4 ≤ q) (n : ℕ) (α : Type)
    (trees : ∀ choices : List α → Finset α, (∀ u : List α, u.length < n → (choices u).card = q) →
      wordCount q n ≤ Set.ncard {w ∈ paths choices n | Good w})
    (L : Fin n → Finset α) (hL : ∀ i, (L i).card = q) :
    listCount L = wordCount q n ↔ ∀ i j, L i = L j := by
  classical
  refine UniqueLists.unique hq (fun choices h => (trees choices h).trans (le_of_eq ?_)) L hL
  unfold LargeLists.countFrom
  rw [← Set.ncard_coe_finset]
  congr 1
  ext w
  simp only [Finset.coe_filter, LargeLists.mem_continuations, LargeLists.Path, List.nil_append]
  rfl

end Check

#print axioms Check.fixed_lists
#print axioms Check.fixed_lists_of_trees
