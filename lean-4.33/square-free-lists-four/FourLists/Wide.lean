module

public import FourLists.Data.Wide
public import FourLists.Tables

/-!
# Bounds for `W (i-n) / W i` for all `i` and `n ≤ 34`

`wide_valid` reads them from `wide`, as statements about natural numbers.
-/

public section

namespace LargeLists.Check.Data

open LargeLists

theorem wide_valid {i n : ℕ} (h1 : n ≤ i) (h2 : n ≤ 34) :
    W (Fin 4) (i-n) * D ≤ fld (wide.getD (min i 44) (0, 0)).1 n * W (Fin 4) i ∧
      fld (wide.getD (min i 44) (0, 0)).2 n * W (Fin 4) i ≤ W (Fin 4) (i-n) * D := by
  have h := wide_ok (min i 44) (by omega) n (by omega) (by omega)
  have hr := fun j (hj : 1 ≤ j) (_ : j ≤ i) => (tables_sound j).1 hj
  have a1 := le_pr (β := Fin 4) (rat_nonneg B D) (fun j h h' => (hr j h h').2) h1
  have a2 := pr_le (β := Fin 4) (rat_nonneg A D) (fun j h h' => (hr j h h').1) h1
  have b1 := pr_le_row (c := B) (K := 44) firstW_eq W_pos10 D_pos (k := i) (n := n) (by omega)
    (by omega) h.1
  have b2 := row_le_pr (c := A) (K := 44) firstW_eq W_pos10 D_pos (k := i) (n := n) (by omega)
    (by omega) h.2
  have hW : (0:ℝ) ≤ W (Fin 4) i := Nat.cast_nonneg _
  have hD : (0:ℝ) ≤ D := Nat.cast_nonneg _
  have c1 := mul_le_mul_of_nonneg_right a1 hD
  have c2 := mul_le_mul_of_nonneg_right b1 hW
  have c3 := mul_le_mul_of_nonneg_right a2 hD
  have c4 := mul_le_mul_of_nonneg_right b2 hW
  constructor
  · have : (W (Fin 4) (i-n) : ℝ) * D ≤ fld (wide.getD (min i 44) (0, 0)).1 n *
      W (Fin 4) i := by linarith
    exact_mod_cast this
  · have : (fld (wide.getD (min i 44) (0, 0)).2 n : ℝ) * W (Fin 4) i ≤ W (Fin 4) (i-n) *
      D := by linarith
    exact_mod_cast this

end LargeLists.Check.Data
