module

public import FourLists.CheckUpper

/-!
# The checker for the exchange of `o` and `y`

`S` is a word over 1, 2, 3 and `o = 0`; `y` is a letter of `S`. The program compares the
continuations of `S 0` and `S y` through the kills after `S 0` (all with at most `M` letters) and a
supplied list of kills after `S y`.
-/

@[expose] public section

namespace LargeLists.Check

/-- Exchange the letters 0 and `y` in a word of length `m`. -/
def swap (y : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | m+1, p => force (Nat.div p 4) fun q => force (Nat.mod p 4) fun a =>
      Nat.add (Nat.mul 4 (swap y m q)) (match Nat.beq a 0 with
        | true => y
        | false => match Nat.beq a y with
          | true => 0
          | false => a)

/-- The row for any word `x` of length `n`. -/
def rowAny (T : Trie) (top n x : Nat) : Nat :=
  look (lets (match Nat.ble n 7 with | true => n | false => 7) x) T [] top

/-- The lower entry of the table word equal to `x` up to names. -/
def exactAny (L : Trie) (n x : Nat) : Nat := exact.get (names (lets n x) []) L

/-- Words lost after `S 0` only, with upper rows. `s` is `S`, of length `n`; the candidates `p` are
kills after `S 0`. -/
def lostTerms (T : Trie) (top s n y : Nat) : Words → Words
  | [] => []
  | (m, x) :: ps => force x fun p => match noKill (Nat.mul 4 s) (Nat.succ n) p m with
    | true => lostTerms T top s n y ps
    | false => force (Nat.add (shl (Nat.add (Nat.mul 4 s) y) m) (swap y m p)) fun u =>
      force (Nat.add (Nat.succ n) m) fun l => match sqIn u l steps with
        | true => lostTerms T top s n y ps
        | false => force (rowAny T top l u) fun row => (m, row) :: lostTerms T top s n y ps

/-- Words `p` gained: `S y σ(p)` has a square, and `S 0 p` has the lower entry. None is a beginning
of another. -/
def gainOk (s n y : Nat) : Words → Bool
  | [] => true
  | (m, p) :: l => match Nat.ble m 16 && Nat.beq (low p m) p && sqIn
    (Nat.add (shl (Nat.add (Nat.mul 4 s) y) m) (swap y m p))
        (Nat.add (Nat.succ n) m) steps && free m p l with
    | true => gainOk s n y l
    | false => false

def gainTerms (L : Trie) (s n : Nat) : Words → Words
  | [] => []
  | (m, p) :: l => force (exactAny L (Nat.add (Nat.succ n) m) (Nat.add (shl (Nat.mul 4 s) m) p))
    fun v =>
      (m, v) :: gainTerms L s n l

/-- Sum of `R m * row (i-m)`; fields above 10 repeat field 10. -/
def upSum (R i : Nat) : Words → Nat → Nat
  | [], s => s
  | (m, row) :: l, s => match Nat.ble m i with
    | false => upSum R i l s
    | true => force (Nat.add s (Nat.mul (fld R m) (fld row (match Nat.ble (Nat.sub i m) 10 with
        | true => Nat.sub i m
        | false => 10)))) (upSum R i l)

def lowSum (R i : Nat) : Words → Nat → Nat
  | [], s => s
  | (m, v) :: l, s => match Nat.ble m i with
    | false => lowSum R i l s
    | true => force (Nat.add s (Nat.mul (fld R m) v)) (lowSum R i l)

/-- `upper sum + D (tail + g) ≤ lower sum` at the lengths `i`, `i+1`, …; `gs` lists the margins `g`.
-/
def gapOk (D tail : Nat) (up lo : Words) : Nat → List (Nat × Nat) → List Nat → Bool
  | _, [], _ => true
  | _, _ :: _, [] => false
  | i, (Rh, Rl) :: Rs, g :: gs => match Nat.ble (upSum Rh i up (Nat.mul D (Nat.add tail g)))
    (lowSum Rl i lo 0) with
    | true => gapOk D tail up lo (Nat.succ i) Rs gs
    | false => false

/-- One pair `(S, y)`. -/
def exchangeOk (D : Nat) (T L : Trie) (E : List (List Nat)) (Rs : List (Nat × Nat))
    (top M s n y tail : Nat)
    (K : Words) (gs : List Nat) : Bool :=
  match gainOk s n y K with
  | false => false
  | true => gapOk D tail (lostTerms T top s n y (cands M E (Nat.mul 4 s) (Nat.succ n)))
    (gainTerms L s n K) 10 Rs gs

/-- Number of letters after the last `y`, or the length. -/
def lastPos (y : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, s => match Nat.beq (Nat.mod s 4) y with
    | true => 0
    | false => Nat.succ (lastPos y n (Nat.div s 4))

/-! ## All pairs -/

/-- An entry `(n, s, y, K, gs)`: the word `s` of length `n`, the letter `y`, words gained, margins.
-/
abbrev Entry := Nat × Nat × Nat × Words × List Nat

/-- Every entry passes. `tail r` bounds the loss through long words, `r` being the number of letters
after the last `y`. -/
def entriesOk (D : Nat) (T L : Trie) (E : List (List Nat)) (Rs : List (Nat × Nat)) (top M : Nat)
    (tail : Nat → Nat) :
    List Entry → Bool
  | [] => true
  | (n, s, y, K, gs) :: l =>
    match exchangeOk D T L E Rs top M s n y (force (lastPos y n s) tail) K gs with
    | true => entriesOk D T L E Rs top M tail l
    | false => false

/-- Put `(x, m)` before `rest`, unless `x`, of length `n`, has a square. -/
def keepWord (n x m : Nat) (rest : Words) : Words :=
  force x fun x => match sqIn x n steps with
    | true => rest
    | false => (x, m) :: rest

/-- One more letter on the left. In `(x, m)` the letters of `x` are `1, …, m-1`, named from the last
one on. -/
def longer (n : Nat) : Words → Words
  | [] => []
  | (x, m) :: l =>
    let one := fun a rest => match Nat.ble a m with
      | true => keepWord (Nat.succ n) (Nat.add x (shl a n)) (match Nat.beq a m with
        | true => Nat.succ m
        | false => m) rest
      | false => rest
    one 1 (one 2 (one 3 (longer n l)))

/-- The letters `y < m` for which `x y` is square-free. -/
def keysOf (n x m : Nat) (rest : List (Nat × Nat × Nat)) : List (Nat × Nat × Nat) :=
  let one := fun y rest => match Nat.blt y m with
    | true => match sqIn (Nat.add (Nat.mul 4 x) y) (Nat.succ n) steps with
      | true => rest
      | false => (n, x, y) :: rest
    | false => rest
  one 1 (one 2 (one 3 rest))

def keysOfAll (n : Nat) : Words → List (Nat × Nat × Nat) → List (Nat × Nat × Nat)
  | [], rest => rest
  | (x, m) :: l, rest => keysOf n x m (keysOfAll n l rest)

/-- The entries are, in order, the pairs for the words of length `n` in `ws` and for `k` further
lengths. -/
def keysOk : Nat → Nat → Words → List Entry → Bool
  | 0, n, ws, l => sameKeys (keysOfAll n ws []) l fun _ => true
  | k+1, n, ws, l => sameKeys (keysOfAll n ws []) l fun l => keysOk k (Nat.succ n) (longer n ws) l
where
  sameKeys : List (Nat × Nat × Nat) → List Entry → (List Entry → Bool) → Bool
    | [], l, f => f l
    | _ :: _, [], _ => false
    | (n, x, y) :: ks, (n', x', y', _, _) :: l, f =>
      match Nat.beq n n' && Nat.beq x x' && Nat.beq y y' with
      | true => sameKeys ks l f
      | false => false

end LargeLists.Check
