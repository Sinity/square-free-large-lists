module

public import FourLists.CheckExchange
public import FourLists.FeeData.Rows

/-!
# The checker for the comparison of fees and gaps

Here `S` is a list of letters 1, 2, 3 in reading order, 0 is the new letter, and `i` is the number
of letters to come minus the length of `S`. The fees are the rows of `FeeData/Rows.lean`.
-/

@[expose] public section

namespace LargeLists.Check

/-- Shift of the exponents in the rows of `gapRows`. -/
def shift : Nat := 4

/-- The number of the word with the letters `S`. -/
def ofLetters (S : List Nat) : Nat := S.foldl (fun x a => Nat.add (Nat.mul 4 x) a) 0

/-- Names in order of appearance from the left, for a word of length `n`. The names begin with 1. -/
def key (n x : Nat) : List Nat := (names (lets n x).reverse []).map Nat.succ

/-! ## The letter that is not new -/

/-- Every listed word `c` completes a square after the history `h`, of length `n`; none is a
beginning of another. -/
def losesOk (h n : Nat) : Words → Bool
  | [] => true
  | (m, p) :: l => match Nat.beq (low p m) p && sqIn (Nat.add (shl h m) p) (Nat.add n m) steps &&
    free m p l with
    | true => losesOk h n l
    | false => false

/-- The words `S 0 c` with lower entries; `s` is the number of `S 0`, of length `n+1`. The exponent
is `|c| - n + shift`. -/
def loseTerms (L : Trie) (s n : Nat) : Words → Words
  | [] => []
  | (m, p) :: l => force (exactAny L (Nat.add (Nat.succ n) m) (Nat.add (shl s m) p)) fun v =>
      (Nat.sub (Nat.add m shift) n, v) :: loseTerms L s n l

/-- `D * fee ≤ sum` for all rows. -/
def feesOk (D : Nat) (fee : Nat → Nat) (ts : Words) : Nat → List Nat → Bool
  | _, [] => true
  | i, R :: Rs => match Nat.ble (Nat.mul D (fee i)) (lowSum R (Nat.add i shift) ts 0) with
    | true => feesOk D fee ts (Nat.succ i) Rs
    | false => false

/-- The words with `j` letters that begin with a word of the list and can follow `S 0`, counted; `s`
and `n` as above. -/
def smallSum (s n j : Nat) : Words → Nat
  | [] => 0
  | (m, p) :: l => Nat.add (smallSum s n j l) (match Nat.ble m j with
    | true => force (Nat.add (shl s m) p) fun x => force (Nat.add (Nat.succ n) m) fun k =>
      match isGood x k with
      | true => count (Nat.sub j m) x k
      | false => 0
    | false => 0)

/-- The word `S` after the letters `c` and 0; the words `K` cover the fee. With less than `|S| + 5`
letters to come they are counted. -/
def loseOk (D : Nat) (L : Trie) (Rs Ws : List Nat) (c S : List Nat) (K : Words) (fee : Nat → Nat) :
    Bool :=
  force (ofLetters S) fun s => force S.length fun n => force (ofLetters (c ++ 0 :: S)) fun h =>
    (K.all fun y => Nat.ble n (Nat.add y.1 shift) && Nat.ble y.1 (Nat.add n 8)) &&
    losesOk (Nat.mul 4 h) (Nat.add c.length (Nat.add n 2)) K &&
    ((List.range 5).all fun i => Nat.ble (Nat.mul (fee i) (Ws.getD i 0))
      (Nat.mul D (smallSum (Nat.mul 4 s) n (Nat.add n i) K))) &&
    feesOk D (fun i => match Nat.ble 5 i with | true => fee i | false => 0)
      (loseTerms L (Nat.mul 4 s) n K) 0 Rs

/-! ## Old letters -/

/-- The fee of an edge after the word `s` of length `n`. -/
def feeAt (n s : Nat) : Nat → Nat := match Nat.ble n 8 with
  | true => Data.feeRow (key n s)
  | false => fun i => Data.liveRow.getD (min i 44) 0

/-- Short lengths: `F (S y) j` and the fee are at most `F (S 0) j` for `j = j₀, …`, at most `m`
values; first by the tables, else by counting. -/
def shortFee (D : Nat) (C L : Trie) (Ws : List Nat) (fee : Nat → Nat) (s n y : Nat) : Nat → Nat →
    Bool
  | 0, _ => true
  | m+1, j => force (Nat.mul (fee (Nat.sub j n)) (Ws.getD (Nat.sub j n) 0)) fun f =>
      match Nat.ble
        (Nat.add (Nat.mul D (fld (look (lets (Nat.succ n) (Nat.add (Nat.mul 4 s) y)) C [] 0) j)) f)
        (Nat.mul (exactAny L (Nat.succ n) (Nat.mul 4 s)) (Ws.getD j 0)) with
    | true => shortFee D C L Ws fee s n y m (Nat.succ j)
    | false => match Nat.ble
        (Nat.add (Nat.mul D (count j (Nat.add (Nat.mul 4 s) y) (Nat.succ n))) f)
        (Nat.mul D (count j (Nat.mul 4 s) (Nat.succ n))) with
      | true => shortFee D C L Ws fee s n y m (Nat.succ j)
      | false => false

/-- An entry of the exchange table with at most nine letters to come. -/
def shortEntry (D : Nat) (C L : Trie) (Ws : List Nat) (e : Entry) : Bool :=
  shortFee D C L Ws (feeAt e.1 e.2.1) e.2.1 e.1 e.2.2.1 (Nat.sub 10 e.1) e.1

/-- With `j ≥ 10` letters to come the margin of the entry covers the fee; `R` is the row for `W
(j-n) / W j`. -/
def longEntry (D : Nat) (R : Nat → Nat) (e : Entry) : Bool :=
  force e.1 fun n => (List.range 50).all fun j =>
    Nat.ble (Nat.mul (feeAt n e.2.1 (Nat.sub (Nat.add j 10) n)) (fld (R (Nat.add j 10)) n))
      (Nat.mul D (e.2.2.2.2.getD (min j 16) 0))

/-! ## Long words -/

/-- Lower entries for all words `U 0`, `U` in the list, are at least `v`. -/
def endsOk (L : Trie) (n v : Nat) (Us : Words) : Bool :=
  Us.all fun U => Nat.ble v (exactAny L (Nat.succ n) (Nat.mul 4 U.1))

/-- The words `E` of `n` letters that count after the word `U` if `S` begins with `f`: the exponent
and the bound for `U 0 E`, less `loss`. -/
def deadTerms (L : Trie) (U n : Nat) (loss : Nat → Nat) (f : Nat) : Words → Words
  | [] => []
  | (m, e) :: l => match Nat.beq (shr e (Nat.pred m)) f || Nat.beq (low U m) e with
    | true => deadTerms L U n loss f l
    | false => force (Nat.sub (exactAny L (Nat.add n (Nat.succ m)) (Nat.add (shl U (Nat.succ m)) e))
      (loss m)) fun v =>
        (Nat.add (Nat.mul 2 (Nat.succ m)) shift, v) :: deadTerms L U n loss f l

/-- The sum over the words `E` covers the fee, for every word `U` of nine letters and every first
letter. -/
def deadOk (D : Nat) (L : Trie) (Rs : List Nat) (fee : Nat → Nat) (loss : Nat → Nat) (Es Us : Words) :
    Bool :=
  Us.all fun U => [1, 2, 3].all fun f => feesOk D fee (deadTerms L U.1 9 loss f Es) 0 Rs

/-! ## All types -/

/-- Can a letter follow the word `x` of length `n` over 1, 2, 3? -/
def isLive (n x : Nat) : Bool :=
  [1, 2, 3].any fun y => !sqIn (Nat.add (Nat.mul 4 x) y) (Nat.succ n) steps

/-- Every listed word of length `n` with three letters is listed in `ks` or is dead, and so are the
longer ones, `k` times. -/
def coverOk (ks : List (List Nat)) : Nat → Nat → Words → Bool
  | 0, _, _ => true
  | k+1, n, ws => (ws.all fun x => !Nat.beq x.2 4 || !isLive n x.1 || ks.contains (key n x.1)) &&
      coverOk ks k (Nat.succ n) (longer n ws)

end LargeLists.Check
