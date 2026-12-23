module

public import FourLists.GapData.ShortParts

/-!
The exchange with fee, at most nine letters to come, file 1 of 6.

Written by `generate.py`.
-/

@[expose] public section

namespace LargeLists.Check.Data

set_option maxRecDepth 100000

set_option Elab.async false -- one computation at a time, to save memory

theorem short1_1 : shortPart 0 3 = true := by decide +kernel

theorem short1_2 : shortPart 3 1 = true := by decide +kernel

theorem short1_3 : shortPart 4 5 = true := by decide +kernel

theorem short1_4 : shortPart 9 1 = true := by decide +kernel

theorem short1_5 : shortPart 10 4 = true := by decide +kernel

theorem short1_ok : shortPart 0 14 = true :=
  shortPart_append 0 3 11 short1_1 <|
    shortPart_append 3 1 10 short1_2 <|
    shortPart_append 4 5 5 short1_3 <|
    shortPart_append 9 1 4 short1_4 <|
    short1_5

end LargeLists.Check.Data
