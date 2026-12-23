module

public import LargeLists.Examples

@[expose] public section

/-!
# Two small counts for three letters

Changing one letter of the last list already gives more words: seven instead of six for
length two, and fourteen instead of twelve for length three. These are the examples in the
paper on lists of three letters.
-/

namespace LargeLists

open Finset

theorem squareFree_two {α : Type} (w : Fin 2 → α) : SquareFree w ↔ w 0 ≠ w 1 := by
  constructor
  · intro h
    obtain ⟨⟨j, hj⟩, hne⟩ := h 0 1 one_pos le_rfl
    obtain rfl : j = 0 := by omega
    exact hne
  · intro h s l hl hs
    obtain ⟨rfl, rfl⟩ : l = 1 ∧ s = 0 := by omega
    exact ⟨0, h⟩

theorem squareFree_three {α : Type} (w : Fin 3 → α) :
    SquareFree w ↔ w 0 ≠ w 1 ∧ w 1 ≠ w 2 := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · obtain ⟨⟨j, hj⟩, hne⟩ := h 0 1 one_pos (by norm_num)
      obtain rfl : j = 0 := by omega
      exact hne
    · obtain ⟨⟨j, hj⟩, hne⟩ := h 1 1 one_pos (by norm_num)
      obtain rfl : j = 0 := by omega
      exact hne
  · rintro ⟨h1, h2⟩ s l hl hs
    obtain ⟨rfl, rfl | rfl⟩ : l = 1 ∧ (s = 0 ∨ s = 1) := by omega
    · exact ⟨0, h1⟩
    · exact ⟨0, h2⟩

theorem two_lists : listCount ![({0, 1, 2} : Finset ℕ), {0, 1, 2}] = 6 ∧
    listCount ![({0, 1, 2} : Finset ℕ), {0, 1, 3}] = 7 := by
  constructor <;>
    (unfold listCount
     simp only [squareFree_two]
     refine Eq.trans (congrArg card (filter_congr_decidable _ _ _)) ?_
     decide +kernel)

theorem three_lists :
    listCount ![({0, 1, 2} : Finset ℕ), {0, 1, 2}, {0, 1, 2}] = 12 ∧
    listCount ![({0, 1, 2} : Finset ℕ), {0, 1, 2}, {0, 1, 3}] = 14 := by
  constructor <;>
    (unfold listCount
     simp only [squareFree_three]
     refine Eq.trans (congrArg card (filter_congr_decidable _ _ _)) ?_
     decide +kernel)

/-- The number of square-free words of length 13 over three letters. -/
theorem ternary_thirteen : F ([] : List (Fin 3)) 13 = 342 := F_eq (by decide +kernel)

end LargeLists
