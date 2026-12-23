module

public import FourLists.CheckFee
public import FourLists.Data.Rest

/-! # The fee rows are large enough, checked by the kernel -/

public section

namespace LargeLists.Check.Data

set_option maxRecDepth 100000

theorem kept_ok : (keptRows.all fun x => keptOk x.1 x.2) = true := by decide +kernel

theorem recv_ok : (recvRows.all fun x => recvOk x.1 x.2) = true := by decide +kernel

theorem long_ok : longOk = true := by decide +kernel

/-- `row3` also serves words that end with only two different letters. -/
theorem row3_ok : ∀ a < 4, ∀ b < 4, ∀ c < 4, a = b ∨ b = c ∨ ∀ j < 11,
    fld (rowW [a, b, c]) j ≤ fld row3 j := by decide +kernel

/-- `F · D ≤ row3 · W` does not decrease with the length, up to 10. -/
theorem row3_mono : ∀ j < 10,
    fld row3 j * firstW.getD j 0 ≤ fld row3 (j+1) * firstW.getD (j+1) 0 := by
  decide +kernel

end LargeLists.Check.Data
