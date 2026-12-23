module

public import FourLists.Split.Share

/-!
# The part of the split costs that stays with the first payer

After `c S z`, with `S z = 01020103`, a square with `r + δ ≤ 4` is given by `δ` and `Y`. The list
`cellList c` contains all of them, `weight / 64` is the part that the first payer keeps.
-/

@[expose] public section

namespace LargeLists.Split

/-- Is there a square at the start of the word? -/
def startSq (l : List Nat) : Bool :=
  (List.range (l.length / 2)).any fun p => l.take (p + 1) == (l.drop (p + 1)).take (p + 1)

def sqFree : List Nat → Bool
  | [] => true
  | a :: l => !startSq (a :: l) && sqFree l

/-- All words of length `k` in the letters 0, 1, 2, 3. -/
def words : Nat → List (List Nat)
  | 0 => [[]]
  | k + 1 => [0, 1, 2, 3].flatMap fun a => (words k).map (List.cons a)

/-- The last `δ + 1` letters of `c`: the part of the root before `S`. -/
def front (c : List Nat) (δ : Nat) : List Nat := c.drop (c.length - (δ + 1))

def cellZ (c : List Nat) (δ : Nat) : List Nat := (front c δ).takeWhile fun x => Nat.ble x 3

/-- The letter of the second payer. -/
def cellT (c : List Nat) (δ : Nat) : Nat := ((front c δ).drop (cellZ c δ).length).headD 0

def S7 : List Nat := [0, 1, 0, 2, 0, 1, 0]

def cellOk (c : List Nat) (x : Nat × List Nat) : Bool :=
  sqFree (c ++ S7 ++ 3 :: (x.2 ++ cellZ c x.1)) &&
    !(x.2 ++ cellZ c x.1 == [2, 3] && x.2.length + x.1 == 2)

/-- The squares `(δ, Y)` with `|Y| + δ ≤ 4`, without those that are paid later. -/
def cellList (c : List Nat) : List (Nat × List Nat) :=
  (((List.range (min 5 c.length)).flatMap fun δ =>
    ((List.range (5 - δ)).flatMap words).map fun Y => (δ, Y))).filter (cellOk c)

def weight (c : List Nat) (x : Nat × List Nat) : Nat :=
  let R := x.2 ++ cellZ c x.1
  if R = [0, 1, 0] then 64 else 64 - share c R (cellT c x.1) x.2.length x.1

/-- The share of the cell `(r, δ)` in a packed entry of the table. -/
def entry (p r δ : Nat) : Nat := min 64 (p / 128 ^ (5 * r + δ) % 128)

end LargeLists.Split
