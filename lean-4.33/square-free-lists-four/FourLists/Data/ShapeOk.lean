module

public import FourLists.Data.Rest

/-! All rows of the upper trie are nonzero and stable. Written by `generate.py`. -/

@[expose] public section

namespace LargeLists.Check.Data

set_option maxRecDepth 100000

theorem upper_shape :
    upper.ok = true := by decide +kernel

end LargeLists.Check.Data
