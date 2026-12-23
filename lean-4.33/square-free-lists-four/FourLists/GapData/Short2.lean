module

public import FourLists.GapData.ShortParts

/-!
The exchange with fee, at most nine letters to come, file 2 of 6.

Written by `generate.py`.
-/

@[expose] public section

namespace LargeLists.Check.Data

set_option maxRecDepth 100000

set_option Elab.async false -- one computation at a time, to save memory

theorem short2_1 : shortPart 14 2 = true := by decide +kernel

theorem short2_2 : shortPart 16 1 = true := by decide +kernel

theorem short2_3 : shortPart 17 1 = true := by decide +kernel

theorem short2_4 : shortPart 18 8 = true := by decide +kernel

theorem short2_ok : shortPart 14 12 = true :=
  shortPart_append 14 2 10 short2_1 <|
    shortPart_append 16 1 9 short2_2 <|
    shortPart_append 17 1 8 short2_3 <|
    short2_4

end LargeLists.Check.Data
