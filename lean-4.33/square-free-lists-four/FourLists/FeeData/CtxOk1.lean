module

public import FourLists.CheckCtx

/-! # The rows for `0102010`, checked by the kernel: 0 or 1 before the letter 4 -/

public section

namespace LargeLists.Check.Data

set_option maxRecDepth 100000
set_option Elab.async false -- one computation at a time, to save memory

theorem table_ok : tableOk = true := by decide +kernel

theorem base_ok : ∀ κ < 45,
    sumT (wide.getD κ (0, 0)).1 κ (keepTerms 5 (rowW [0, 1, 0, 2, 0, 1, 0, 3]))
    (if 22 ≤ κ then keepRest else 0) ≤ ctxBase.getD κ 0 := by decide +kernel

theorem ctx_ok : walk 0 [4] 5 = true := by decide +kernel

theorem ctx_ok0_0 : ∀ x < 6, x % 4 = 0 → branch 2 [0, 4] 5 x = true := by
  decide +kernel

theorem ctx_ok0_1 : ∀ x < 6, x % 4 = 1 → branch 2 [0, 4] 5 x = true := by
  decide +kernel

theorem ctx_ok0_2 : ∀ x < 6, x % 4 = 2 → branch 2 [0, 4] 5 x = true := by
  decide +kernel

theorem ctx_ok0_3 : ∀ x < 6, x % 4 = 3 → branch 2 [0, 4] 5 x = true := by
  decide +kernel

theorem ctx_ok0 : walk 3 [0, 4] 5 = true :=
  walk_of_branches (by decide +kernel) ctx_ok0_0 ctx_ok0_1 ctx_ok0_2 ctx_ok0_3

theorem ctx_ok1_0 : ∀ x < 6, x % 4 = 0 → branch 2 [1, 4] 5 x = true := by
  decide +kernel

theorem ctx_ok1_1 : ∀ x < 6, x % 4 = 1 → branch 2 [1, 4] 5 x = true := by
  decide +kernel

theorem ctx_ok1_2 : ∀ x < 6, x % 4 = 2 → branch 2 [1, 4] 5 x = true := by
  decide +kernel

theorem ctx_ok1_3 : ∀ x < 6, x % 4 = 3 → branch 2 [1, 4] 5 x = true := by
  decide +kernel

theorem ctx_ok1 : walk 3 [1, 4] 5 = true :=
  walk_of_branches (by decide +kernel) ctx_ok1_0 ctx_ok1_1 ctx_ok1_2 ctx_ok1_3

end LargeLists.Check.Data
