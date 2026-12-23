module

public import FourLists.CheckCtx

/-! # The rows for `0102010`, checked by the kernel: 2 or 3 before the letter 4 -/

public section

namespace LargeLists.Check.Data

set_option maxRecDepth 100000
set_option Elab.async false -- one computation at a time, to save memory

theorem ctx_ok2_0 : ∀ x < 6, x % 4 = 0 → branch 2 [2, 4] 5 x = true := by
  decide +kernel

theorem ctx_ok2_1 : ∀ x < 6, x % 4 = 1 → branch 2 [2, 4] 5 x = true := by
  decide +kernel

theorem ctx_ok2_2 : ∀ x < 6, x % 4 = 2 → branch 2 [2, 4] 5 x = true := by
  decide +kernel

theorem ctx_ok2_3 : ∀ x < 6, x % 4 = 3 → branch 2 [2, 4] 5 x = true := by
  decide +kernel

theorem ctx_ok2 : walk 3 [2, 4] 5 = true :=
  walk_of_branches (by decide +kernel) ctx_ok2_0 ctx_ok2_1 ctx_ok2_2 ctx_ok2_3

theorem ctx_ok3_0 : ∀ x < 6, x % 4 = 0 → branch 2 [3, 4] 5 x = true := by
  decide +kernel

theorem ctx_ok3_1 : ∀ x < 6, x % 4 = 1 → branch 2 [3, 4] 5 x = true := by
  decide +kernel

theorem ctx_ok3_2 : ∀ x < 6, x % 4 = 2 → branch 2 [3, 4] 5 x = true := by
  decide +kernel

theorem ctx_ok3_3 : ∀ x < 6, x % 4 = 3 → branch 2 [3, 4] 5 x = true := by
  decide +kernel

theorem ctx_ok3 : walk 3 [3, 4] 5 = true :=
  walk_of_branches (by decide +kernel) ctx_ok3_0 ctx_ok3_1 ctx_ok3_2 ctx_ok3_3

end LargeLists.Check.Data
