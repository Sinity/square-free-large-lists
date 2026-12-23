module

public import FourLists.CheckExchange
public import FourLists.Data.Rest

/-! What is lost through words of more than 11 letters in the exchange. Written by `generate.py`. -/

@[expose] public section

namespace LargeLists.Check.Data

/-- `r` is the number of letters after the last `y`. -/
def exchangeTail : Nat → Nat
  | 0 => 4533422
  | 1 => 2514787
  | 2 => 1738589
  | 3 => 962390
  | 4 => 663908
  | 5 => 365425
  | 6 => 250624
  | 7 => 135822
  | 8 => 91646
  | _ => D

/-- One part of the exchange table. -/
abbrev exchangeOkFor := entriesOk D upper lower after0Long ratiosGrow top 11 exchangeTail

end LargeLists.Check.Data
