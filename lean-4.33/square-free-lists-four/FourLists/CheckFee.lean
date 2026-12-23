module

public import FourLists.CheckUpper
public import FourLists.Data.Upper
public import FourLists.Data.Wide
public import FourLists.FeeData.Rows
public import FourLists.Split.Cells

/-!
# The checker for the fees

A term `(c, e, row)` stands for `c/64` continuations of a word with the upper row `row`, `e` letters
later.
-/

@[expose] public section

namespace LargeLists.Check

/-- Upper row of a word in reading order. -/
def rowW (s : List Nat) : Nat := look (s.reverse.take 7) Data.upper [] Data.top

/-- Sum of the terms at length `i`, with the ratio row `R`. -/
def sumT (R i : Nat) : List (Nat × Nat × Nat) → Nat → Nat
  | [], s => s
  | (c, e, row) :: ts, s => match Nat.ble e i with
    | false => sumT R i ts s
    | true => force (Nat.add s
      (Nat.mul c (Nat.mul (fld R e) (fld row (match Nat.ble (Nat.sub i e) 10 with
        | true => Nat.sub i e
        | false => 10))))) (sumT R i ts)

/-- `terms ≤ 64 D lim` for the lengths `i`, `i+1`, …; from 22 letters on `rest` is added. -/
def belowFrom (rest : Nat) (ts : List (Nat × Nat × Nat)) : Nat → List (Nat × Nat) → List Nat → Bool
  | _, [], _ => true
  | _, _ :: _, [] => false
  | i, R :: Rs, l :: ls =>
    match Nat.ble (sumT R.1 i ts (match Nat.ble 22 i with | true => rest | false => 0))
      (Nat.mul (Nat.mul 64 Data.D) l) with
    | true => belowFrom rest ts (Nat.succ i) Rs ls
    | false => false

def below (rest : Nat) (ts : List (Nat × Nat × Nat)) (lim : List Nat) : Bool :=
  belowFrom rest ts 0 Data.wide lim

/-- What `keep` needs beyond 21 letters, times `64 D²`. -/
def keepRest : Nat := 1700000000000

/-- The terms of `keep` with at most 21 letters. -/
def keepTerms (ρ row : Nat) : List (Nat × Nat × Nat) :=
  (List.range (20 - ρ)).map fun k => (64 * (k + ρ + 1), k + ρ + 2, row)

/-- Row of a word that ends with three different letters; it serves all words with at least three
letters. -/
def row3 : Nat := rowW [1, 2, 0]

/-- Can `z` stand before the last `m` letters of `S`, so that no earlier letter is `z`? -/
def new (S : List Nat) (m : Nat) : Bool :=
  Nat.ble S.length m || !(S.take (S.length - 1 - m)).contains (S.getD (S.length - 1 - m) 0)

def cellPairs (m s : Nat) : List (Nat × Nat) :=
  ((List.range (m + 1)).flatMap fun r => (List.range (s + 1)).map fun d => (r, d)).filter fun x =>
    Nat.ble m (x.1 + x.2) && Nat.ble (x.1 + x.2) s

/-- Costs from a word with at least `l` letters, `m` letters between the payers, to a word with `n`
letters. -/
def fromLong (l m s n : Nat) : List (Nat × Nat × Nat) :=
  (cellPairs m s).map fun x => (64, l + 1 + x.2 + 2 * x.1 - m - n, row3)

def splitTerms (R : List Nat) (p n : Nat) : List (Nat × Nat × Nat) :=
  (cellPairs R.length 4).map fun x =>
    (Split.entry p x.1 x.2, 8 + x.2 + 2 * x.1 - R.length - n, rowW (Split.S7 ++ 3 :: R.take x.1))

/-- The word has the type `0121`. -/
def isHalf (S : List Nat) : Bool := S.length == 4 && S.getD 1 0 == S.getD 3 0

def keptOk (S row : List Nat) : Bool :=
  force (rowW (S ++ [0])) fun r => match isHalf S with
  | true => below keepRest ((32, 2, r) :: keepTerms 1 r) row
  | false =>
    below keepRest (keepTerms (match Nat.ble S.length 4 with | true => 0 | false => 1) r) row

def recvOk (S row : List Nat) : Bool :=
  (List.range 5).all (fun m => !new S m ||
    (below 0 (fromLong 11 m 4 S.length) row &&
      (!Nat.ble m 1 || below 0 (fromLong 10 m 1 S.length) row) &&
      (!Nat.beq m 0 || below 0 (fromLong 5 0 0 S.length) row))) &&
  (!(S.length == 3) || [[], [3], [3, 0]].all fun Y =>
    below 0 [(64, 3 + Y.length, rowW ([1, 2, 1, 3, 1, 2, 1, 0] ++ Y))] row) &&
  (!(S.length == 4 && S.getD 0 0 == S.getD 2 0) ||
    (below 0 [(32, 1, rowW [1, 2, 3, 2, 0])] row && below 0 [(64, 8, row3)] row))

/-- The different letters of a word. -/
def letters (l : List Nat) : List Nat := l.foldr add []

/-- The last letters, as long as there are at most three different ones. -/
def suf3 : List Nat → List Nat
  | [] => []
  | a :: l => if (letters (a :: l)).length ≤ 3 then a :: l else suf3 l

/-- The rows for `R` and all its shares. -/
def splitOk (rows : List (List Nat × List Nat)) (R : List Nat) (ps : List (Nat × Nat)) : Bool :=
  let U := suf3 (Split.S7 ++ 3 :: R)
  R.all (fun x => Nat.ble x 3) &&
  (rows.filter fun x => names x.1 [] == names U []).all fun x => ps.all fun p =>
    below 0 (splitTerms R p.2 x.1.length) x.2

def longOk : Bool :=
  below keepRest (keepTerms 1 row3) Data.liveRow && below keepRest (keepTerms 2 row3) Data.oneRow &&
  below keepRest ((64, 8, row3) :: keepTerms 5 row3) Data.deadRow &&
  below keepRest ((64, 5, row3) :: (64, 6, row3) :: (64, 7, row3) :: (64, 8, row3) ::
    keepTerms 5 row3)
    Data.deadAllRow

end LargeLists.Check
