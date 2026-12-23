module

public import FourLists
public import UniqueLists
public import RandomLetters

/-!
# Random square-free words

Random letters `X 0, …, X (n-1)` from a finite alphabet are given such that no letter ever has
conditional probability above `1 / q`, whatever was written before, and `q ≥ 4`. The word is
square-free at least with the probability `T / q ^ n`, where `T` is the number of square-free words
of length `n` over one alphabet of `q` letters (`square_free`). If the letters are independent and
`n ≥ 2`, there is equality only if they are uniform on one set of `q` letters (`square_free_eq`).

The definitions here use only Mathlib.
-/

@[expose] public section

namespace CheckSquareFree

open Finset MeasureTheory ProbabilityTheory

/-- A word with no factor `u u`, `u` nonempty. -/
def SquareFree {α : Type} (w : List α) : Prop :=
  ∀ (x u y : List α), u ≠ [] → w ≠ x ++ u ++ u ++ y

variable {Ω α : Type} [MeasurableSpace Ω] [Fintype α] [MeasurableSpace α]

/-- The word formed by the first `n` letters. -/
def word (X : ℕ → Ω → α) (n : ℕ) (ω : Ω) : List α := List.ofFn fun i : Fin n ↦ X i ω

/-- Whatever word was written before with positive probability, none of the first `n` letters has
conditional probability above `1 / q`. -/
structure Spread (μ : Measure Ω) (X : ℕ → Ω → α) (n q : ℕ) : Prop where
  measurable : ∀ i < n, Measurable (X i)
  le : ∀ i < n, ∀ u, μ {ω | word X i ω = u} ≠ 0 → ∀ a,
    μ[{ω | X i ω = a} | {ω | word X i ω = u}] ≤ (q : ENNReal)⁻¹

/-- The first `n` letters are independent, and none has probability above `1 / q`. -/
structure Independent (μ : Measure Ω) (X : ℕ → Ω → α) (n q : ℕ) : Prop where
  measurable : ∀ i < n, Measurable (X i)
  indep : iIndepFun (fun i : Fin n ↦ X i) μ
  le : ∀ i < n, ∀ a, μ.real {ω | X i ω = a} ≤ 1 / q

/-- The first `n` letters are uniform on one set of `q` letters. -/
def Uniform (μ : Measure Ω) (X : ℕ → Ω → α) (n q : ℕ) : Prop := by
  classical
  exact ∃ S : Finset α, #S = q ∧
    ∀ i < n, ∀ a, μ.real {ω | X i ω = a} = if a ∈ S then 1 / (q : ℝ) else 0

private theorem count_paths {α : Type} (choices : List α → Finset α) (n : ℕ) :
    Set.ncard {w ∈ RandomLetters.paths choices n | SquareFree w} =
      LargeLists.countFrom choices [] n := by
  classical
  unfold LargeLists.countFrom
  rw [← Set.ncard_coe_finset]
  congr 1
  ext w
  simp only [Finset.coe_filter, LargeLists.mem_continuations, LargeLists.Path, List.nil_append]
  rfl

private theorem count_words (q n : ℕ) :
    Set.ncard {w : List (Fin q) | w.length = n ∧ SquareFree w} = LargeLists.wordCount q n := by
  rw [← LargeLists.constant q n (univ : Finset (Fin q)) (by simp), ← count_paths]
  congr 1
  ext w
  simp [RandomLetters.paths]

private theorem trees {α : Type} {n q : ℕ} (hq : 4 ≤ q) (choices : List α → Finset α)
    (h : ∀ u, u.length < n → #(choices u) = q) :
    Set.ncard {w : List (Fin q) | w.length = n ∧ SquareFree w} ≤
      Set.ncard {w ∈ RandomLetters.paths choices n | SquareFree w} := by
  rw [count_words, count_paths]
  exact LargeLists.adaptive_four q hq n choices h

private theorem fixed_lists_eq {α : Type} {n q : ℕ} (hq : 4 ≤ q) (hn : 2 ≤ n) (L : ℕ → Finset α)
    (hL : ∀ i < n, #(L i) = q) :
    Set.ncard {w | w.length = n ∧ (∀ i a, w[i]? = some a → a ∈ L i) ∧ SquareFree w} =
      Set.ncard {w : List (Fin q) | w.length = n ∧ SquareFree w} ↔ ∀ i < n, L i = L 0 := by
  have h : {w ∈ RandomLetters.paths (fun u ↦ L u.length) n | SquareFree w} =
      {w ∈ RandomLetters.paths (UniqueLists.fixed fun i : Fin n ↦ L i) n | SquareFree w} := by
    ext w
    refine and_congr_left fun _ ↦ and_congr_right fun hw ↦ forall₄_congr fun u a v e ↦ ?_
    have : u.length < n := by rw [← hw, e]; simp
    simp [UniqueLists.fixed, this]
  rw [← (RandomLetters.listCount_eq SquareFree L).1, (RandomLetters.listCount_eq SquareFree L).2, h,
    count_paths, ← UniqueLists.listCount_eq, count_words,
    UniqueLists.unique hq (LargeLists.adaptive_four q hq n) _ fun i ↦ hL i i.2]
  exact ⟨fun h i hi ↦ h ⟨i, hi⟩ ⟨0, by omega⟩, fun h i j ↦ (h i i.2).trans (h j j.2).symm⟩

variable [MeasurableSingletonClass α] {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → α}
  {n q : ℕ}

/-- **Random letters.** -/
theorem square_free (hq : 4 ≤ q) (hX : Spread μ X n q) :
    (Set.ncard {w : List (Fin q) | w.length = n ∧ SquareFree w} : ℝ) / q ^ n ≤
      μ.real {ω | SquareFree (word X n ω)} :=
  RandomLetters.prob_ge (by omega) hX.measurable hX.le SquareFree fun choices h ↦ trees hq choices h

/-- Equality for independent letters. -/
theorem square_free_eq (hq : 4 ≤ q) (hn : 2 ≤ n) (hX : Independent μ X n q) :
    μ.real {ω | SquareFree (word X n ω)} =
      (Set.ncard {w : List (Fin q) | w.length = n ∧ SquareFree w} : ℝ) / q ^ n ↔
        Uniform μ X n q := by
  classical
  have h := RandomLetters.prob_eq_iff (by omega) hn hX.measurable hX.indep hX.le SquareFree
    (fun choices h ↦ trees hq choices h) (fixed_lists_eq hq hn)
  unfold Uniform
  convert h
  rfl

end CheckSquareFree

#print axioms CheckSquareFree.square_free
#print axioms CheckSquareFree.square_free_eq
