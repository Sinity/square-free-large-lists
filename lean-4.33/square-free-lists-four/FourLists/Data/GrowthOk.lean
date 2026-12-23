module

public import FourLists.Data.Rest

/-! The growth. Written by `generate.py`. -/

@[expose] public section

namespace LargeLists.Check.Data

set_option maxRecDepth 100000

theorem growth_ok :
    growOk D A B beyondGrow (allPatterns upper lower top two 2 after0Long.tail) 10 ratiosGrow = true := by decide +kernel

end LargeLists.Check.Data
