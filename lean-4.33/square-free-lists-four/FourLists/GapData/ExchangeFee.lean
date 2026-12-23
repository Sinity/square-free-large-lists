module

public import FourLists.Data.Wide
public import FourLists.GapData.Short1
public import FourLists.GapData.Short2
public import FourLists.GapData.Short3
public import FourLists.GapData.Short4
public import FourLists.GapData.Short5
public import FourLists.GapData.Short6

/-!
The margins of the exchange table cover the fees.

Written by `generate.py`.
-/

@[expose] public section

namespace LargeLists.Check.Data

set_option maxRecDepth 100000

theorem exchange_length : exchangeAll.flatten.length = 80 := by decide +kernel

theorem exchange_short : exchangeAll.flatten.all (shortEntry D counts lower firstW) = true := by
  have h : shortPart 0 80 = true :=
    shortPart_append 0 14 66 short1_ok <|
    shortPart_append 14 12 54 short2_ok <|
    shortPart_append 26 14 40 short3_ok <|
    shortPart_append 40 2 38 short4_ok <|
    shortPart_append 42 17 21 short5_ok <|
    short6_ok
  unfold shortPart at h
  rwa [List.drop_zero, List.take_of_length_le (Nat.le_of_eq exchange_length)] at h

theorem exchange_long_fee :
    exchangeAll.flatten.all (longEntry D fun j => (wide.getD (min j 44) (0, 0)).1) = true := by decide +kernel

end LargeLists.Check.Data
