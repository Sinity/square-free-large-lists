module

public import FourLists.GapData.ShortParts

/-!
The exchange with fee, at most nine letters to come, file 4 of 6.

Written by `generate.py`.
-/

@[expose] public section

namespace LargeLists.Check.Data

set_option maxRecDepth 100000

set_option Elab.async false -- one computation at a time, to save memory

theorem short4_1 : shortPart 40 1 = true := by decide +kernel

theorem short4_2 : shortPart 41 1 = true := by decide +kernel

theorem short4_ok : shortPart 40 2 = true :=
  shortPart_append 40 1 1 short4_1 <|
    short4_2

end LargeLists.Check.Data
