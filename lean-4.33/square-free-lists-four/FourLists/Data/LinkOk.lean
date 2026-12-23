module

public import FourLists.Data.Rest
public import FourLists.Data.Lower1
public import FourLists.Data.Lower2
public import FourLists.Data.Lower3
public import FourLists.Data.Lower4
public import FourLists.Data.Lower5
public import FourLists.Data.Lower6
public import FourLists.Data.Lower7
public import FourLists.Data.Lower8
public import FourLists.Data.Lower9
public import FourLists.Data.Lower10

/-! Every node of the trie `lower` is a checked entry. Written by `generate.py`. -/

@[expose] public section

namespace LargeLists.Check.Data

set_option maxRecDepth 100000

def lowerAll : List (List (Nat × Nat × Nat × Nat)) :=
  [lower1, lower2, lower3, lower4, lower5, lower6, lower7, lower8, lower9, lower10]

theorem lowerAll_ok : ∀ l ∈ lowerAll, lowerOk l = true := by
  intro l hl
  simp only [lowerAll, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower1_ok
  · exact lower2_ok
  · exact lower3_ok
  · exact lower4_ok
  · exact lower5_ok
  · exact lower6_ok
  · exact lower7_ok
  · exact lower8_ok
  · exact lower9_ok
  · exact lower10_ok

theorem link_ok : linkOk D (lower.flat 0 0 []) lowerAll.flatten = true := by decide +kernel

end LargeLists.Check.Data
