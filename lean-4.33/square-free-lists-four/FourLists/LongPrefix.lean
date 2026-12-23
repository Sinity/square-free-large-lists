module

public import FourLists.Exchange
public import FourLists.Table

/-!
# Prefixes of which only the last letters are known

After a new letter `o`, the letters far to the left matter little: a square that begins there has
`o` in its first half. `F_long` bounds the loss, and `exchange_long` reduces the exchange to the
known end `V`.
-/

public section

namespace LargeLists

open Finset
open scoped Classical

variable {β : Type} [Fintype β] [Inhabited β]

theorem F_long {x V : List β} {o : β} (hS : Good (x ++ V)) (ho : o ∉ x ++ V) (k : ℕ) :
    F (V ++ [o]) k ≤ F (x ++ V ++ [o]) k +
      ∑ y ∈ pairs (V.length+2) ((x ++ V).length+1) 0 k, W β (k - (y.1 + y.2)) := by
  set S := x ++ V with hSdef
  have hSl : S.length = x.length + V.length := by simp [hSdef]
  have hl : (S ++ [o]).length = S.length + 1 := by simp
  set X := (wordsOf β k).filter fun v => Good (V ++ [o] ++ v) with hX
  set Y := (wordsOf β k).filter fun v => Good (S ++ [o] ++ v) with hY
  let D : ℕ × ℕ → Finset (List β) := fun y => (X \ Y).filter fun v => Cen (S ++ [o]) v y.1 y.2
  have hsub : X \ Y ⊆ (pairs (V.length+2) (S.length+1) 0 k).biUnion D := by
    intro v hv
    obtain ⟨h1, h2⟩ := mem_sdiff.mp hv
    obtain ⟨h3, h4⟩ := mem_filter.mp h1
    have h5 : ¬ Good (S ++ [o] ++ v) := fun h => h2 (mem_filter.mpr ⟨h3, h⟩)
    rw [mem_wordsOf] at h3
    obtain ⟨st, p, hsq⟩ := not_good h5
    have c1 : st < x.length := by
      by_contra hc
      apply not_good_drop hsq (t := x.length) (by omega)
      rwa [hSdef, List.append_assoc, List.append_assoc, List.drop_left, ← List.append_assoc]
    have c2 := new_first_half hS ho hsq (by omega)
    have c3 := hsq.2.1
    rw [List.length_append, hl] at c3
    refine mem_biUnion.mpr ⟨(p - ((S ++ [o]).length - st), (S ++ [o]).length - st), ?_,
      mem_filter.mpr ⟨hv, cen_of_sq hsq (by omega) (by omega)⟩⟩
    simp only [pairs, mem_filter, mem_product, mem_range, mem_Icc]
    omega
  have hloss : (X \ Y).card ≤ ∑ y ∈ pairs (V.length+2) (S.length+1) 0 k, W β (k - (y.1 + y.2)) := by
    refine (card_le_card hsub).trans (card_biUnion_le.trans (sum_le_sum fun y hy => ?_))
    simp only [pairs, mem_filter, mem_product, mem_range, mem_Icc] at hy
    apply cen_count (x := S) (l := o) _ (by omega)
    intro v hv
    obtain ⟨a1, a2⟩ := mem_filter.mp hv
    obtain ⟨a3, a4⟩ := mem_filter.mp (mem_sdiff.mp a1).1
    rw [List.append_assoc] at a4
    exact ⟨mem_wordsOf.mp a3, a4.right, a2⟩
  have h1 : X.card ≤ Y.card + (X \ Y).card := by
    have := card_le_card (show X ⊆ Y ∪ (X \ Y) by
      intro v hv
      by_cases h : v ∈ Y
      · exact mem_union_left _ h
      · exact mem_union_right _ (mem_sdiff.mpr ⟨hv, h⟩))
    exact this.trans (card_union_le _ _)
  exact h1.trans (Nat.add_le_add_left hloss _)

/-- A comparison for the known end `V` gives one for `x V`, up to the loss of `F_long`. -/
theorem exchange_long {ξ : ℝ} (h0 : 0 < ξ) (h1 : ξ < 1) {x V : List β} {o y : β}
    (hS : Good (x ++ V))
    (ho : o ∉ x ++ V) {k : ℕ} (hW : ∀ i ≤ k, (W β (k-i) : ℝ) ≤ ξ^i * W β k) {g : ℝ}
    (h : (F (V ++ [y]) k : ℝ) + g * W β k ≤ F (V ++ [o]) k) :
    (F (x ++ V ++ [y]) k : ℝ) + (g - tailSum ξ (V.length+2) 0) * W β k ≤ F (x ++ V ++ [o]) k := by
  have a1 : (F (x ++ V ++ [y]) k : ℝ) ≤ F (V ++ [y]) k := by
    rw [List.append_assoc]; exact_mod_cast F_append x (V ++ [y]) k
  have a2 : (F (V ++ [o]) k : ℝ) ≤ F (x ++ V ++ [o]) k +
      ((∑ y ∈ pairs (V.length+2) ((x ++ V).length+1) 0 k, W β (k - (y.1 + y.2)) : ℕ) : ℝ) := by
    exact_mod_cast F_long hS ho k
  have a3 := pairs_W h0 h1 hW (V.length+2) ((x ++ V).length+1) 0
  rw [sub_mul]
  linarith

end LargeLists
