module

public import FourLists.GapData.ShortParts

/-!
The exchange with fee, at most nine letters to come, file 5 of 6.

Written by `generate.py`.
-/

@[expose] public section

namespace LargeLists.Check.Data

set_option maxRecDepth 100000

set_option Elab.async false -- one computation at a time, to save memory

theorem short5_1 : shortPart 42 1 = true := by decide +kernel

theorem short5_2 : shortPart 43 15 = true := by decide +kernel

theorem short5_3 : shortPart 58 1 = true := by decide +kernel

theorem short5_ok : shortPart 42 17 = true :=
  shortPart_append 42 1 16 short5_1 <|
    shortPart_append 43 15 1 short5_2 <|
    short5_3

end LargeLists.Check.Data
