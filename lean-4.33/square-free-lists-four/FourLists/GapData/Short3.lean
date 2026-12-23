module

public import FourLists.GapData.ShortParts

/-!
The exchange with fee, at most nine letters to come, file 3 of 6.

Written by `generate.py`.
-/

@[expose] public section

namespace LargeLists.Check.Data

set_option maxRecDepth 100000

set_option Elab.async false -- one computation at a time, to save memory

theorem short3_1 : shortPart 26 1 = true := by decide +kernel

theorem short3_2 : shortPart 27 1 = true := by decide +kernel

theorem short3_3 : shortPart 28 12 = true := by decide +kernel

theorem short3_ok : shortPart 26 14 = true :=
  shortPart_append 26 1 13 short3_1 <|
    shortPart_append 27 1 12 short3_2 <|
    short3_3

end LargeLists.Check.Data
