module

public import FourLists.Data.Rest

/-! The upper entries. Written by `generate.py`. -/

@[expose] public section

namespace LargeLists.Check.Data

set_option maxRecDepth 100000

theorem upper_ok :
    upper.all (upperNode D (Nat.div (Nat.mul D D) 3) counts lower firstW ratiosLow kills top) 0 0 = true := by decide +kernel

end LargeLists.Check.Data
