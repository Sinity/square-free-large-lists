module

public import FourLists.Data.Exchange1
public import FourLists.Data.Exchange2

/-! The parts of the exchange table contain all pairs. Written by `generate.py`. -/

@[expose] public section

namespace LargeLists.Check.Data

set_option maxRecDepth 100000

def exchangeAll : List (List Entry) :=
  [exchange1, exchange2]

theorem exchangeAll_ok : ∀ l ∈ exchangeAll, exchangeOkFor l = true := by
  intro l hl
  simp only [exchangeAll, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl
  · exact exchange1_ok
  · exact exchange2_ok

theorem exchange_keys : keysOk 8 1 [(1, 2)] exchangeAll.flatten = true := by decide +kernel

/-- All margins are at least 0.004. -/
theorem exchange_margins : ∀ e ∈ exchangeAll.flatten, ∀ k < 17, 4000000 ≤ e.2.2.2.2.getD k 0 := by decide +kernel

/-- Square-free words of nine letters over 1, 2, 3 use all three. -/
theorem nine_letters : ∀ z ∈ longer 8 (longer 7 (longer 6 (longer 5 (longer 4 (longer 3 (longer 2 (longer 1
    [(1, 2)]))))))), z.2 = 4 := by decide +kernel

end LargeLists.Check.Data
