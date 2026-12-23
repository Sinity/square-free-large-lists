module

public import FourLists.Split.Data

/-!
# Looking up the share of the second payer

The letters of `S = 0102010` and the letter `z` have the names 0, 1, 2 and 3. `c` is the end of the
history before `S`, `R` the word between the two payers, `t` the letter of the second payer. A
square is given by its cell: `r = |Y|` and `δ = |B| - |S| - 1`.
-/

@[expose] public section

namespace LargeLists.Split

/-- The cell `(r, δ)` occurs after `c S z R t`, and its cost is shared between the two payers. -/
def inGroup (c R : List Nat) (t r δ : Nat) : Bool :=
  Nat.ble (δ + 1) c.length && Nat.ble r R.length && Nat.ble R.length (r + δ) &&
    Nat.ble (r + δ) 4 && (R.drop r ++ [t]).isPrefixOf (c.drop (c.length - (δ + 1))) &&
    !(R == [2, 3] && r + δ == 2)

def cells : List (Nat × Nat) :=
  [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (1, 0), (1, 1), (1, 2), (1, 3), (2, 0), (2, 1), (2, 2),
    (3, 0), (3, 1), (4, 0)]

/-- The group as a number. -/
def mask (c R : List Nat) (t : Nat) : Nat :=
  (cells.filter fun x => inGroup c R t x.1 x.2).foldl (fun m x => m + 2 ^ (5 * x.1 + x.2)) 0

/-- The packed shares of a group, or 0 if it is not in the table. -/
def packed (R : List Nat) (m : Nat) : Nat :=
  match table.find? fun x => x.1 == R with
  | none => 0
  | some x => match x.2.find? fun y => y.1 == m with
    | none => 0
    | some y => y.2

/-- The second payer pays `share / 64` of the cost. -/
def share (c R : List Nat) (t r δ : Nat) : Nat :=
  min 64 (packed R (mask c R t) / 128 ^ (5 * r + δ) % 128)

end LargeLists.Split
