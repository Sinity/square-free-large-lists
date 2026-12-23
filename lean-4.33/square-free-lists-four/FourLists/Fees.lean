module

public import FourLists.Weights

/-!
# Edges without a fee

This holds for any payment rule.
-/

public section

namespace LargeLists

open Finset
open scoped Classical

variable {α : Type} {β : Type} [Fintype β] [Inhabited β] {choices : List α → Finset α} {n : ℕ}

/-- If all payers are fresh edges, no other edge has a fee. -/
theorem feeOf_not_fresh {P : List α → Finset (List α)} {wt : List α → List α → ℝ}
    {charge : List α → ℝ}
    (hP : ∀ w ∈ Err β choices n, ∀ u c, u ++ [c] ∈ P w → Fresh (Fintype.card β) u c)
    {u : List α} {c : α} (h : ¬ Fresh (Fintype.card β) u c) :
    feeOf β choices n P wt charge (u ++ [c]) = 0 := by
  unfold feeOf
  rw [filter_false_of_mem, sum_empty]
  intro w hw hv
  exact h (hP w hw u c hv)

/-- The exchange without fee at every prefix, from the corresponding statement for words. -/
theorem exchange_of_words {u : List α} (hu : Good u) {j : ℕ}
    (h : ∀ S : List β, Good S → S.toFinset.card < Fintype.card β → ∀ y ∈ S, ∀ o, o ∉ S →
      F (S ++ [y]) j ≤ F (S ++ [o]) j) : Exchange β u j := by
  intro hc e he y hy o ho
  have hg : Good (suf (Fintype.card β) u) := by
    obtain ⟨t, ht⟩ := suf_suffix (Fintype.card β) u
    rw [← ht] at hu; exact hu.right
  refine h _ ((good_map he).mpr hg) (lt_of_le_of_lt ?_ hc) y hy o ho
  have : ((suf (Fintype.card β) u).map e).toFinset = (suf (Fintype.card β) u).toFinset.image e := by
    ext x; simp
  rw [this]
  exact card_image_le

end LargeLists
