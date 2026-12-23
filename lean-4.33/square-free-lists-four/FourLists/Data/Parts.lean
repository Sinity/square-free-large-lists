module

public import FourLists.Data.Upper

/-! Lists of lower entries can be checked in parts. Written by `generate.py`. -/

@[expose] public section

namespace LargeLists.Check.Data

theorem lowerOk_append : ∀ l m : List (Nat × Nat × Nat × Nat),
    lowerOk (l ++ m) = (lowerOk l && lowerOk m)
  | [], _ => rfl
  | (h, n, v, M) :: l, m => by
    simp only [List.cons_append, lowerOk]
    cases loOk D upper after0 ratios top two h n v M (beyond n M)
    · rfl
    · exact lowerOk_append l m

end LargeLists.Check.Data
