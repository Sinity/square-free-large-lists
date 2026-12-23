module

public import FourLists.Data.Rest

/-! The exact numbers `W k` and the bounds for the counts. Written by `generate.py`. -/

@[expose] public section

namespace LargeLists.Check.Data

set_option maxRecDepth 100000

theorem firstW_ok :
    (Nat.beq (firstW.headD 0) 1 && countsOk 0 firstW.tail) = true := by decide +kernel

theorem counts_ok :
    counts.all (countNode counts) 0 0 = true := by decide +kernel

end LargeLists.Check.Data
