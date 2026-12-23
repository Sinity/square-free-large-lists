module

public import FourLists.Data.Rest

/-! The words after 0, and the words with a lower entry. Written by `generate.py`. -/

@[expose] public section

namespace LargeLists.Check.Data

set_option maxRecDepth 100000

theorem lower_good :
    lower.all (fun x n v => match Nat.beq v 0 with | true => true | false => isGood x n) 0 0 = true := by decide +kernel

theorem after0_ok :
    levelsOk 0 after0 = true := by decide +kernel

theorem after0Long_ok :
    levelsOk 0 after0Long = true := by decide +kernel

theorem after0Long_sorted :
    sortedOk 0 after0Long = true := by decide +kernel

end LargeLists.Check.Data
