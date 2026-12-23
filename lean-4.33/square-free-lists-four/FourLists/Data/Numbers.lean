module

public import FourLists.Data.Rest

/-! # Small facts about the data: the ratio rows and the shape of the tables -/

@[expose] public section

namespace LargeLists.Check.Data

set_option maxRecDepth 100000

/-- Numerator and denominator of the bound for `W (k-n) / W k`: exact up to 10, a power of `c/D` beyond. -/
def num (c k n : Nat) : Nat := c^(min n (k-10)) * firstW.getD (min k 10 - (n - min n (k-10))) 0
def den (k n : Nat) : Nat := D^(min n (k-10)) * firstW.getD (min k 10) 0

theorem ratios_ok : ∀ k < 23, ∀ n < 13, 1 ≤ n → n ≤ k →
    num B k n * D ≤ fld (ratios.getD (k-1) 0) n * den k n := by decide +kernel

theorem ratiosLow_ok : ∀ k < 13, ∀ n < 23, 1 ≤ n → n ≤ k+10 →
    fld (ratiosLow.getD k 0) n = 0 ∨
      (n ≤ 12 ∧ fld (ratiosLow.getD k 0) n * den (k+10) n ≤ num A (k+10) n * D) := by decide +kernel

theorem ratiosGrow_ok : ∀ k < 17, ∀ n < 17, 1 ≤ n → n ≤ k+10 →
    num B (k+10) n * D ≤ fld (ratiosGrow.getD k (0, 0)).1 n * den (k+10) n ∧
      fld (ratiosGrow.getD k (0, 0)).2 n * den (k+10) n ≤ num A (k+10) n * D := by decide +kernel

theorem two_ok : ∀ i < 23, 1 ≤ i → D*D ≤ 3 * (fld (ratios.getD (i-1) 0) 1 * fld two (i-1)) := by decide +kernel

theorem top_ok : ∀ j < 22, D ≤ fld top j := by decide +kernel

theorem top_stable : stable top = true := by decide +kernel

theorem counts_ne : counts ≠ .nil := by intro h; cases h

theorem firstW_bounds : ∀ j < 11, 0 < firstW.getD j 0 ∧
    (1 ≤ j → firstW.getD (j-1) 0 * D ≤ B * firstW.getD j 0) := by decide +kernel

theorem lengths_ok : ratios.length = 22 ∧ ratiosLow.length = 13 ∧ ratiosGrow.length = 17 ∧ firstW.length = 11 ∧
    after0.length = 6 ∧ after0Long.length = 9 ∧ after0.head? = some [0] ∧ after0Long.head? = some [0] ∧
    top ≠ 0 := by decide +kernel

/-- The empty word and the words of one letter have the row `top` or none. -/
def rootOk : Trie → Bool
  | .nil => true
  | .node v a b c d => Nat.beq v top && [a, b, c, d].all fun T => match T with
    | .nil => true
    | .node u _ _ _ _ => Nat.beq u top

theorem root_ok : rootOk upper = true := by decide +kernel

end LargeLists.Check.Data
