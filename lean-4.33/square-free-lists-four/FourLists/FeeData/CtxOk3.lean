module

public import FourLists.CheckCtx

/-! # The rows for `0102010`, checked by the kernel: a letter outside `S z` before the letter 4 -/

public section

namespace LargeLists.Check.Data

set_option maxRecDepth 100000
set_option Elab.async false -- one computation at a time, to save memory

theorem ctx_ok5_0 : ∀ x < 7, x % 4 = 0 → branch 2 [5, 4] 6 x = true := by
  decide +kernel

theorem ctx_ok5_1 : ∀ x < 7, x % 4 = 1 → branch 2 [5, 4] 6 x = true := by
  decide +kernel

theorem ctx_ok5_2 : ∀ x < 7, x % 4 = 2 → branch 2 [5, 4] 6 x = true := by
  decide +kernel

theorem ctx_ok5_3 : ∀ x < 7, x % 4 = 3 → branch 2 [5, 4] 6 x = true := by
  decide +kernel

theorem ctx_ok5 : walk 3 [5, 4] 6 = true :=
  walk_of_branches (by decide +kernel) ctx_ok5_0 ctx_ok5_1 ctx_ok5_2 ctx_ok5_3

end LargeLists.Check.Data
