module

public import FourLists.CheckGap
public import FourLists.Data.ExchangeKeys

/-!
The exchange with fee, at most nine letters to come, is checked in parts.

Written by `generate.py`.
-/

@[expose] public section

namespace LargeLists.Check.Data

set_option maxRecDepth 100000

/-- The check for `n` entries of the exchange table, from number `a` on. -/
def shortPart (a n : Nat) : Bool :=
  ((exchangeAll.flatten.drop a).take n).all (shortEntry D counts lower firstW)

theorem shortPart_append (a m n : Nat) (h1 : shortPart a m = true)
    (h2 : shortPart (a+m) n = true) : shortPart a (m+n) = true := by
  unfold shortPart at *
  rw [List.take_add, List.all_append, h1, List.drop_drop, h2]
  rfl

end LargeLists.Check.Data
