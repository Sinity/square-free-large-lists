module

public import FourLists.Table
public import FourLists.Check

/-!
# The bounds for `W (k-1) / W k`

`rat c D k` is the exact ratio for `1 ≤ k ≤ 10` and the constant `c/D` beyond. `pr_rat` writes the
products as fractions of natural numbers, so that a finite computation compares them with the rows
of the tables.
-/

@[expose] public section

namespace LargeLists.Check

open LargeLists Finset
open scoped Classical

noncomputable def rat (c D k : ℕ) : ℝ :=
  if 1 ≤ k ∧ k ≤ 10 then (W (Fin 4) (k-1) : ℝ) / W (Fin 4) k else (c:ℝ)/D

def prNum (c : ℕ) (Ws : List ℕ) (k n : ℕ) : ℕ :=
  c^(min n (k-10)) * Ws.getD (min k 10 - (n - min n (k-10))) 0

def prDen (D : ℕ) (Ws : List ℕ) (k n : ℕ) : ℕ := D^(min n (k-10)) * Ws.getD (min k 10) 0

theorem rat_nonneg (c D k : ℕ) : 0 ≤ rat c D k := by unfold rat; split <;> positivity

theorem rat_beyond (c D : ℕ) {k : ℕ} (h : 10 < k) : rat c D k = (c:ℝ)/D := by
  unfold rat; rw [if_neg (by omega)]

theorem pr_rat {c D : ℕ} {Ws : List ℕ} (hW : ∀ j ≤ 10, Ws.getD j 0 = W (Fin 4) j)
    (hpos : ∀ j ≤ 10, 0 < W (Fin 4) j) (k : ℕ) : ∀ n ≤ k,
    pr (rat c D) k n = (prNum c Ws k n : ℝ) / prDen D Ws k n := by
  intro n
  induction n with
  | zero =>
    intro _
    have h1 := hpos (min k 10) (by omega)
    have h2 : (W (Fin 4) (min k 10) : ℝ) ≠ 0 := by exact_mod_cast h1.ne'
    unfold prNum prDen pr
    rw [hW _ (by omega), hW _ (by omega)]
    simp [h2]
  | succ n ih =>
    intro hn
    have ih := ih (by omega)
    have e : pr (rat c D) k (n+1) = pr (rat c D) k n * rat c D (k-n) := prod_range_succ _ _
    rw [e, ih]
    unfold prNum prDen
    rw [hW _ (by omega), hW _ (by omega), hW _ (by omega)]
    by_cases h : 10 < k - n
    · rw [rat_beyond c D h, show min (n+1) (k-10) = min n (k-10) + 1 by omega,
        show min k 10 - (n + 1 - (min n (k-10) + 1)) = min k 10 - (n - min n (k-10)) by omega]
      push_cast
      rw [div_mul_div_comm]; congr 1 <;> ring
    · have h2 : (W (Fin 4) (k-n) : ℝ) ≠ 0 := by exact_mod_cast (hpos (k-n) (by omega)).ne'
      unfold rat
      rw [if_pos (by omega), show min (n+1) (k-10) = min n (k-10) by omega,
        show min k 10 - (n - min n (k-10)) = k - n by omega,
        show min k 10 - (n + 1 - min n (k-10)) = k - n - 1 by omega]
      push_cast
      rw [div_mul_div_comm, mul_comm ((D:ℝ)^_ * _) (W (Fin 4) (k-n) : ℝ),
        mul_comm ((c:ℝ)^_) _, mul_assoc, mul_div_mul_left _ _ h2]

/-- From `K` on, products of at most `K-10` ratios do not change. -/
theorem pr_stable (c D : ℕ) {K k n : ℕ} (hk : K ≤ k) (hn : n + 10 ≤ K) :
    pr (rat c D) k n = pr (rat c D) K n := by
  unfold pr
  apply prod_congr rfl
  intro i hi
  have := mem_range.mp hi
  rw [rat_beyond _ _ (by omega), rat_beyond _ _ (by omega)]

variable {c D : ℕ} {Ws : List ℕ}

theorem pr_le_row (hW : ∀ j ≤ 10, Ws.getD j 0 = W (Fin 4) j) (hpos : ∀ j ≤ 10, 0 < W (Fin 4) j)
    (hD : 0 < D)
    {k n K v : ℕ} (hn : n ≤ min k K) (hK : n + 10 ≤ K ∨ k ≤ K)
    (h : prNum c Ws (min k K) n * D ≤ v * prDen D Ws (min k K) n) : pr (rat c D) k n * D ≤ v := by
  have e : pr (rat c D) k n = pr (rat c D) (min k K) n := by
    rcases Nat.le_total k K with h1 | h1
    · rw [min_eq_left h1]
    · rw [min_eq_right h1]
      rcases hK with hK | hK
      · exact pr_stable c D h1 hK
      · rw [le_antisymm hK h1]
  have hd : 0 < prDen D Ws (min k K) n := by
    unfold prDen; rw [hW _ (by omega)]; exact Nat.mul_pos (pow_pos hD _) (hpos _ (by omega))
  rw [e, pr_rat hW hpos _ _ hn, div_mul_eq_mul_div, div_le_iff₀ (by exact_mod_cast hd)]
  exact_mod_cast h

theorem row_le_pr (hW : ∀ j ≤ 10, Ws.getD j 0 = W (Fin 4) j) (hpos : ∀ j ≤ 10, 0 < W (Fin 4) j)
    (hD : 0 < D)
    {k n K v : ℕ} (hn : n ≤ min k K) (hK : n + 10 ≤ K ∨ k ≤ K)
    (h : v * prDen D Ws (min k K) n ≤ prNum c Ws (min k K) n * D) : (v:ℝ) ≤ pr (rat c D) k n *
      D := by
  have e : pr (rat c D) k n = pr (rat c D) (min k K) n := by
    rcases Nat.le_total k K with h1 | h1
    · rw [min_eq_left h1]
    · rw [min_eq_right h1]
      rcases hK with hK | hK
      · exact pr_stable c D h1 hK
      · rw [le_antisymm hK h1]
  have hd : 0 < prDen D Ws (min k K) n := by
    unfold prDen; rw [hW _ (by omega)]; exact Nat.mul_pos (pow_pos hD _) (hpos _ (by omega))
  rw [e, pr_rat hW hpos _ _ hn, div_mul_eq_mul_div, le_div_iff₀ (by exact_mod_cast hd)]
  exact_mod_cast h

end LargeLists.Check
