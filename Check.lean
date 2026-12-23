module

public import LargeLists

@[expose] public section

/-!
Independent copy of the definitions and the statements, in a fresh namespace.
Reading this file is enough to know what has been proved. `Challenge.lean` contains the
same definitions and statements without proofs.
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
    (hL : ∀ i, (L i).card = q) : wordCount q n ≤ listCount L :=
  LargeLists.lists q hq n L hL

/-- The number of square-free root-to-leaf paths is at least `wordCount q n`. -/
theorem trees (q : ℕ) (hq : 5 ≤ q) (n : ℕ) (α : Type) (choices : List α → Finset α)
    (h : ∀ u : List α, u.length < n → (choices u).card = q) :
    wordCount q n ≤ Set.ncard {w ∈ paths choices n | Good w} := by
  classical
  refine (LargeLists.adaptive q hq n choices h).trans (le_of_eq ?_)
  unfold LargeLists.countFrom
  rw [← Set.ncard_coe_finset]
  congr 1
  ext w
  simp only [Finset.coe_filter, LargeLists.mem_continuations, LargeLists.Path, List.nil_append]
  rfl

/-- Equality for constant lists: the tree that offers the same `q` letters after every prefix
has exactly `wordCount q n` square-free paths. -/
theorem constant (q n : ℕ) (α : Type) (A : Finset α) (hA : A.card = q) :
    Set.ncard {w ∈ paths (fun _ => A) n | Good w} = wordCount q n := by
  classical
  refine Eq.trans ?_ (LargeLists.constant q n A hA)
  unfold LargeLists.countFrom
  rw [← Set.ncard_coe_finset]
  congr 1
  ext w
  simp only [Finset.coe_filter, LargeLists.mem_continuations, LargeLists.Path, List.nil_append]
  rfl

theorem count_paths {α : Type} (choices : List α → Finset α) (u : List α) (k : ℕ) :
    Set.ncard {v ∈ pathsFrom choices u k | Good (u ++ v)} = LargeLists.countFrom choices u k := by
  classical
  unfold LargeLists.countFrom
  rw [← Set.ncard_coe_finset]
  congr 1
  ext w
  simp only [Finset.coe_filter, LargeLists.mem_continuations, LargeLists.Path]
  rfl

theorem count_words {q : ℕ} (s : List (Fin q)) (k : ℕ) :
    Set.ncard {v : List (Fin q) | v.length = k ∧ Good (s ++ v)} = LargeLists.F s k := by
  classical
  unfold LargeLists.F
  rw [← Set.ncard_coe_finset]
  congr 1
  ext w
  simp only [Finset.coe_filter, LargeLists.mem_wordsOf]
  rfl

/-- Theorem 1 below a square-free word `u` with at most `q` different letters. The map `e`
names these letters in the constant alphabet. -/
theorem below (q : ℕ) (hq : 5 ≤ q) (k : ℕ) (α : Type) (choices : List α → Finset α)
    (u : List α) (hu : Good u) (e : α → Fin q) (he : ∀ a ∈ u, ∀ b ∈ u, e a = e b → a = b)
    (h : ∀ v : List α, v.length < k → (choices (u ++ v)).card = q) :
    Set.ncard {v : List (Fin q) | v.length = k ∧ Good (u.map e ++ v)} ≤
      Set.ncard {v ∈ pathsFrom choices u k | Good (u ++ v)} := by
  have : NeZero q := ⟨by omega⟩
  rw [count_paths, count_words]
  exact LargeLists.countFrom_ge (by simpa using hq) hu he k (by simpa using h)

/-- Equality if all letters of the word written so far are offered again each time. -/
theorem below_eq (q k : ℕ) (α : Type) (choices : List α → Finset α)
    (u : List α) (e : α → Fin q) (he : ∀ a ∈ u, ∀ b ∈ u, e a = e b → a = b)
    (h : ∀ v ∈ pathsFrom choices u v.length, v.length < k → Good (u ++ v) →
      (choices (u ++ v)).card = q ∧ ∀ a ∈ u ++ v, a ∈ choices (u ++ v)) :
    Set.ncard {v ∈ pathsFrom choices u k | Good (u ++ v)} =
      Set.ncard {v : List (Fin q) | v.length = k ∧ Good (u.map e ++ v)} := by
  rw [count_paths, count_words]
  refine LargeLists.countFrom_eq k he fun v hv hp hg => ?_
  simpa using h v ⟨rfl, hp⟩ hv hg

/-- The tree in which every word is offered its own letters again has `wordCount q n`
square-free paths. -/
theorem trees_eq (q : ℕ) (hq : 1 ≤ q) (n : ℕ) (α : Type) (choices : List α → Finset α)
    (h : ∀ u ∈ paths choices u.length, u.length < n → Good u →
      (choices u).card = q ∧ ∀ a ∈ u, a ∈ choices u) :
    Set.ncard {w ∈ paths choices n | Good w} = wordCount q n := by
  have : NeZero q := ⟨by omega⟩
  have h1 := below_eq q n α choices [] (fun _ => 0) (by simp) (by simpa [paths, pathsFrom] using h)
  rw [count_words] at h1
  exact (by simpa [paths, pathsFrom] using h1 :
    Set.ncard {w ∈ paths choices n | Good w} = LargeLists.F [] n).trans
      (LargeLists.wordCount_eq q n).symm

end Check

#print axioms Check.fixed_lists
#print axioms Check.trees
#print axioms Check.constant
#print axioms Check.below
#print axioms Check.below_eq
#print axioms Check.trees_eq
