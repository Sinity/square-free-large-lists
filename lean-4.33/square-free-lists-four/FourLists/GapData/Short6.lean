module

public import FourLists.GapData.ShortParts

/-!
The exchange with fee, at most nine letters to come, file 6 of 6.

Written by `generate.py`.
-/

@[expose] public section

namespace LargeLists.Check.Data

set_option maxRecDepth 100000

set_option Elab.async false -- one computation at a time, to save memory

theorem short6_1 : shortPart 59 1 = true := by decide +kernel

theorem short6_2 : shortPart 60 1 = true := by decide +kernel

theorem short6_3 : shortPart 61 1 = true := by decide +kernel

theorem short6_4 : shortPart 62 1 = true := by decide +kernel

theorem short6_5 : shortPart 63 17 = true := by decide +kernel

theorem short6_ok : shortPart 59 21 = true :=
  shortPart_append 59 1 20 short6_1 <|
    shortPart_append 60 1 19 short6_2 <|
    shortPart_append 61 1 18 short6_3 <|
    shortPart_append 62 1 17 short6_4 <|
    short6_5

end LargeLists.Check.Data
