module

public import LargeLists.Examples

@[expose] public section

/-!
# The number of continuations by twelve letters, for `q = 4`

`W 12 = 151152`, and there are `4 * 151152` square-free words of length 13 on four letters.
Renaming letters leaves four histories of length four, which the program counts.
-/

namespace LargeLists

open Finset

private theorem F_swap {s t : List (Fin 4)} (a b : Fin 4) (h : s.map (Equiv.swap a b) = t)
    (k : ℕ) : F t k = F s k := h ▸ F_perm (Equiv.swap a b) s k

/-- One more letter: the four children, with their counts. -/
private theorem F_step {s : List (Fin 4)} {k K a b c d n : ℕ} (hK : K = k + 1)
    (h0 : F (s ++ [0]) k = a) (h1 : F (s ++ [1]) k = b) (h2 : F (s ++ [2]) k = c)
    (h3 : F (s ++ [3]) k = d) (hn : a + b + c + d = n) : F s K = n := by
  rw [hK, F_succ, Fin.sum_univ_four, h0, h1, h2, h3, hn]

private theorem F_square {s : List (Fin 4)} (h : free (store s) = false) (k : ℕ) : F s k = 0 :=
  F_bad (fun hg => by simp [free_iff.mpr (good_store.mpr hg)] at h) k

private theorem F_0102 : F ([0,1,0,2] : List (Fin 4)) 9 = 6862 := F_eq (by decide +kernel)
private theorem F_0120 : F ([0,1,2,0] : List (Fin 4)) 9 = 6300 := F_eq (by decide +kernel)
private theorem F_0121 : F ([0,1,2,1] : List (Fin 4)) 9 = 5159 := F_eq (by decide +kernel)
private theorem F_0123 : F ([0,1,2,3] : List (Fin 4)) 9 = 6871 := F_eq (by decide +kernel)

private theorem F_010 : F ([0,1,0] : List (Fin 4)) 10 = 13724 :=
  F_step (k := 9) (by norm_num) (F_square (by decide +kernel) 9) (F_square (by decide +kernel) 9)
    F_0102
    ((F_swap (s := [0,1,0,2]) 2 3 (by decide) 9).trans F_0102) (by norm_num)

private theorem F_012 : F ([0,1,2] : List (Fin 4)) 10 = 18330 :=
  F_step (k := 9) (by norm_num) F_0120 F_0121 (F_square (by decide +kernel) 9) F_0123 (by norm_num)

private theorem F_01 : F ([0,1] : List (Fin 4)) 11 = 50384 :=
  F_step (k := 10) (by norm_num) F_010 (F_square (by decide +kernel) 10) F_012
    ((F_swap (s := [0,1,2]) 2 3 (by decide) 10).trans F_012) (by norm_num)

/-- Continuations of a single letter by twelve letters. -/
theorem twelve (y : Fin 4) : F [y] 12 = 151152 := by
  rw [F_single, ← F_single 0]
  exact F_step (k := 11) (by norm_num) (F_square (by decide +kernel) 11) F_01
    ((F_swap (s := [0,1]) 1 2 (by decide) 11).trans F_01)
    ((F_swap (s := [0,1]) 1 3 (by decide) 11).trans F_01) (by norm_num)

theorem thirteen : F ([] : List (Fin 4)) 13 = 4 * 151152 :=
  F_step (k := 12) (by norm_num) (twelve 0) (twelve 1) (twelve 2) (twelve 3) (by norm_num)

end LargeLists
