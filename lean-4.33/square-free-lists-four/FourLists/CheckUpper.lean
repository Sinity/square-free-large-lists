module

public import FourLists.Check

/-!
# The checker for exact counts, upper entries and growth

Programs evaluated by the kernel, for words as numbers in base 4 as in `Check.lean`.
-/

@[expose] public section

namespace LargeLists.Check

/-! ## Square-free words, decided exactly -/

/-- Does `x`, of length `n`, end with a square of period at most `P`? -/
def endSq (x n : Nat) : Nat → Bool
  | 0 => false
  | P+1 => match Nat.ble (Nat.mul 2 (Nat.succ P)) n with
    | false => endSq x n P
    | true => match Nat.beq (low x (Nat.succ P)) (low (shr x (Nat.succ P)) (Nat.succ P)) with
      | true => true
      | false => endSq x n P

/-- Is the word `x` of length `n` square-free? -/
def isGood (x : Nat) : Nat → Bool
  | 0 => true
  | n+1 => match force (Nat.div (Nat.succ n) 2) (endSq x (Nat.succ n)) with
    | true => false
    | false => force (Nat.div x 4) fun y => isGood y n

/-- Number of square-free words that continue the square-free word `x` of length `n` by `k` letters.
-/
def count : Nat → Nat → Nat → Nat
  | 0, _, _ => 1
  | k+1, x, n =>
    let one := fun a => force (Nat.add (Nat.mul 4 x) a) fun y =>
      match force (Nat.div (Nat.succ n) 2) (endSq y (Nat.succ n)) with
      | true => 0
      | false => force (Nat.succ n) (count k y)
    force (one 0) fun s0 => force (Nat.add s0 (one 1)) fun s1 =>
      force (Nat.add s1 (one 2)) fun s2 => Nat.add s2 (one 3)

/-- `Ws` lists `W k` for `k = i, i+1, …`, each computed as three times the count after `01`. -/
def countsOk : Nat → List Nat → Bool
  | _, [] => true
  | i, w :: ws => match Nat.beq (Nat.mul 3 (count i 1 2)) w with
    | true => countsOk (Nat.succ i) ws
    | false => false

/-! ## All nodes of a trie -/

/-- `f` holds at every node; it gets the word as a number, its length, and the row. -/
def Trie.all (f : Nat → Nat → Nat → Bool) : Trie → Nat → Nat → Bool
  | .nil, _, _ => true
  | .node row a b c d, x, n => match f x n row with
    | false => false
    | true => match a.all f x (Nat.succ n) with
      | false => false
      | true => match b.all f (Nat.add x (shl 1 n)) (Nat.succ n) with
        | false => false
        | true => match c.all f (Nat.add x (shl 2 n)) (Nat.succ n) with
          | false => false
          | true => d.all f (Nat.add x (shl 3 n)) (Nat.succ n)

/-! ## Upper bounds for the counts at the lengths 0 to 9 -/

/-- `s j ≤ row j` for the next `m` fields from `j` on. -/
def fieldsOk (s : Nat → Nat) (row : Nat) : Nat → Nat → Bool
  | 0, _ => true
  | m+1, j => match Nat.ble (s j) (fld row j) with
    | true => fieldsOk s row m (Nat.succ j)
    | false => false

/-- Row for `x a`, or 0 if the word ends with a square. -/
def after (C : Trie) (x n a : Nat) : Nat :=
  force (Nat.add (Nat.mul 4 x) a) fun y => match force (Nat.div (Nat.succ n) 2)
    (endSq y (Nat.succ n)) with
    | true => 0
    | false => look (lets (Nat.succ n) y) C [] 0

/-- The counts at a node follow from those of the four longer words. -/
def countNode (C : Trie) (x n row : Nat) : Bool :=
  match Nat.ble 1 (fld row 0) with
  | false => false
  | true => force (after C x n 0) fun r0 => force (after C x n 1) fun r1 =>
    force (after C x n 2) fun r2 =>
    force (after C x n 3) fun r3 =>
      fieldsOk (fun j => Nat.add (Nat.add (Nat.add (fld r0 (Nat.pred j)) (fld r1 (Nat.pred j)))
        (fld r2 (Nat.pred j)))
        (fld r3 (Nat.pred j))) row 9 1

/-! ## Upper entries -/

/-- Names in order of appearance. -/
def names : List Nat → List Nat → List Nat
  | [], _ => []
  | x :: r, seen => idx x seen :: names r (add x seen)

/-- The row of the table word equal to the word `0 p` up to names, 0 if there is none; `m` is the
length of `p`. -/
def exact (L : Trie) (m p : Nat) : Nat := get (names (lets (Nat.succ m) p) []) L
where
  /-- Row at the end of a path. -/
  get : List Nat → Trie → Nat
    | [], .nil => 0
    | [], .node row _ _ _ _ => row
    | x :: r, T => get r (T.child x)

/-- Is one of the two words a beginning of the other? -/
def clash (m p m' p' : Nat) : Bool :=
  match Nat.ble m m' with
  | true => Nat.beq (shr p' (Nat.sub m' m)) p
  | false => Nat.beq (shr p (Nat.sub m m')) p'

def free (m p : Nat) : Words → Bool
  | [] => true
  | (m', p') :: l => match clash m p m' p' with
    | true => false
    | false => free m p l

/-- Every listed word is a word, does not begin with 0 as a single letter, and destroys
square-freeness after `h`; none is a beginning of another. -/
def killsOk (h n : Nat) : Words → Bool
  | [] => true
  | (m, p) :: l => match Nat.beq (low p m) p && !Nat.beq m 0 && !Nat.beq p 0 with
    | false => false
    | true => match sqIn (Nat.add (shl h m) p) (Nat.add n m) steps with
      | false => false
      | true => match free m p l with
        | false => false
        | true => killsOk h n l

/-- The listed words with their lower entries. -/
def lowTerms (L : Trie) : Words → Words
  | [] => []
  | (m, p) :: l => force (exact L m p) fun v => (m, v) :: lowTerms L l

/-- Sum of `R m * v`, where a single letter counts `third`. -/
def lowTotal (third R i : Nat) : Words → Nat → Nat
  | [], s => s
  | (m, v) :: l, s => match Nat.ble m i with
    | false => lowTotal third R i l s
    | true => match Nat.beq m 1 with
      | true => force (Nat.add s third) (lowTotal third R i l)
      | false => force (Nat.add s (Nat.mul (fld R m) v)) (lowTotal third R i l)

/-- `D² ≤ D v + sum` for the lengths `i`, `i+1`, … -/
def upOk (D third v : Nat) (ts : Words) : Nat → List Nat → Bool
  | _, [] => true
  | i, R :: Rs => match Nat.ble (Nat.mul D D) (lowTotal third R i ts (Nat.mul D v)) with
    | true => upOk D third v ts (Nat.succ i) Rs
    | false => false

def killsOf (x n : Nat) : List (Nat × Nat × Words) → Words
  | [] => []
  | (y, m, ps) :: l => match Nat.beq x y with
    | false => killsOf x n l
    | true => match Nat.beq n m with
      | true => ps
      | false => killsOf x n l

/-- One upper entry: the fields 0 to 9 from the counts `C` and the exact `Ws`, the constant field 10
from kills. -/
def upperNode (D third : Nat) (C L : Trie) (Ws Rlo : List Nat) (K : List (Nat × Nat × Words))
    (top x n row : Nat) : Bool :=
  match Nat.beq row top with
  | true => true
  | false => match Nat.beq (Nat.mod x 4) 0 with
   | false => false
   | true => match force (look (lets n x) C [] 0) (fun r => start r 0 Ws) with
    | false => false
    | true => force (fld row 10) fun v => match killsOf x n K with
      | ps => match killsOk x n ps with
        | false => false
        | true => upOk D third v (lowTerms L ps) 10 Rlo
where
  /-- `D * count ≤ field * W` at the first lengths. -/
  start (r : Nat) : Nat → List Nat → Bool
    | _, [] => true
    | j, w :: ws => match Nat.ble (Nat.mul D (fld r j)) (Nat.mul (fld row j) w) with
      | true => start r (Nat.succ j) ws
      | false => false

/-! ## Growth -/

/-- The patterns of period `P` without their first letter 0, for the words `c` of length `P-1` after
0; those with a square are left out. The result has the length, the upper row and the lower entry.
-/
def patterns (T L : Trie) (top two P : Nat) : List Nat → List (Nat × Nat × Nat) →
    List (Nat × Nat × Nat)
  | [], rest => rest
  | c :: cs, rest => force (Nat.add (shl c (Nat.pred P)) (Nat.div c 4)) fun p =>
    force (Nat.mul 2 (Nat.pred P)) fun m => match sqIn p (Nat.succ m) steps with
      | true => patterns T L top two P cs rest
      | false => force (rowOf T top two m p) fun row => force (exact L m p) fun v =>
          (m, row, v) :: patterns T L top two P cs rest

def allPatterns (T L : Trie) (top two : Nat) : Nat → List (List Nat) → List (Nat × Nat × Nat)
  | _, [] => []
  | P, cs :: E => patterns T L top two P cs (allPatterns T L top two (Nat.succ P) E)

/-- Upper and lower sum for the length `i`. -/
def growSum (Rh Rl i : Nat) (g : Nat → Nat → Bool) : List (Nat × Nat × Nat) → Nat → Nat → Bool
  | [], s, t => g s t
  | (m, row, v) :: l, s, t => match Nat.ble m i with
    | false => growSum Rh Rl i g l s t
    | true => force (Nat.add s (Nat.mul (fld Rh m) (fld row (match Nat.ble (Nat.sub i m) 10 with
        | true => Nat.sub i m
        | false => 10)))) fun s => force (Nat.add t (Nat.mul (fld Rl m) v)) fun t =>
          growSum Rh Rl i g l s t

/-- `1/B ≤ 3 - upper sum - beyond` and `3 - lower sum ≤ 1/A`. -/
def growOk (D A B rest : Nat) (l : List (Nat × Nat × Nat)) : Nat → List (Nat × Nat) → Bool
  | _, [] => true
  | i, (Rh, Rl) :: Rs => match growSum Rh Rl i (fun s t =>
      match Nat.ble (Nat.add (Nat.mul D (Nat.mul D D)) (Nat.mul B (Nat.add s (Nat.mul D rest))))
        (Nat.mul B (Nat.mul 3 (Nat.mul D D))) with
      | false => false
      | true => Nat.ble (Nat.mul A (Nat.mul 3 (Nat.mul D D))) (Nat.add (Nat.mul D (Nat.mul D D))
        (Nat.mul A t))) l 0 0 with
    | true => growOk D A B rest l (Nat.succ i) Rs
    | false => false

/-- Put `y` before `rest`, unless `0 y` has a square; `n` is the length of `0 y`. -/
def keep (n y : Nat) (rest : List Nat) : List Nat :=
  force y fun y => match sqIn y n steps with
    | true => rest
    | false => y :: rest

/-- The extensions of the listed words by one letter, in order. -/
def children (n : Nat) : List Nat → List Nat
  | [] => []
  | c :: cs => force (Nat.mul 4 c) fun x =>
      keep n x (keep n (Nat.add x 1) (keep n (Nat.add x 2) (keep n (Nat.add x 3) (children n cs))))

def sameList : List Nat → List Nat → Bool
  | [], m => match m with
    | [] => true
    | _ :: _ => false
  | x :: l, m => match m with
    | [] => false
    | y :: m => match Nat.beq x y with
      | true => sameList l m
      | false => false

/-- Each level lists the square-free extensions of the level before it. -/
def levelsOk : Nat → List (List Nat) → Bool
  | _, [] => true
  | n, cs :: E => match E with
    | [] => true
    | ds :: _ => match sameList (children (Nat.add n 2) cs) ds with
      | true => levelsOk (Nat.succ n) E
      | false => false

/-- The list increases strictly, starts above `x` and stays below `b`. -/
def ascending (b : Nat) : Nat → List Nat → Bool
  | _, [] => true
  | x, y :: l => Nat.blt x y && Nat.blt y b && ascending b y l

/-- The words of length `n`, `n+1`, … are listed in increasing order. -/
def sortedOk : Nat → List (List Nat) → Bool
  | _, [] => true
  | n, cs :: E => ascending (Nat.succ (shl 1 n)) 0 (cs.map Nat.succ) && sortedOk (Nat.succ n) E

/-! ## Shape of the upper trie -/

/-- Fields 10 to 21 agree. -/
def stable (row : Nat) : Bool := (List.range 12).all fun j => Nat.beq (fld row (10+j)) (fld row 10)

/-- Every row is nonzero and stable. -/
def Trie.ok : Trie → Bool
  | .nil => true
  | .node row a b c d => !Nat.beq row 0 && stable row && a.ok && b.ok && c.ok && d.ok

/-! ## The trie of lower entries lists checked entries only -/

/-- All nonzero nodes with word, length and value, followed by `r`. -/
def Trie.flat : Trie → Nat → Nat → List (Nat × Nat × Nat) → List (Nat × Nat × Nat)
  | .nil, _, _, r => r
  | .node v a b c d, x, n, r =>
    let l := a.flat x (Nat.succ n) (b.flat (Nat.add x (shl 1 n)) (Nat.succ n)
      (c.flat (Nat.add x (shl 2 n)) (Nat.succ n) (d.flat (Nat.add x (shl 3 n)) (Nat.succ n) r)))
    match Nat.beq v 0 with
    | true => l
    | false => (x, n, v) :: l

/-- The entry has a value at most 1, a word ending in 0 and an allowed `M`. -/
def entryOk (D x n v M : Nat) : Bool :=
  Nat.ble v D && Nat.beq (Nat.mod x 4) 0 && Nat.ble 1 n && Nat.ble 6 M && Nat.ble M 12 && !Nat.beq M
    11

/-- The nodes agree one by one with the entries `(word, length, value, M)`. -/
def linkOk (D : Nat) : List (Nat × Nat × Nat) → List (Nat × Nat × Nat × Nat) → Bool
  | [], _ => true
  | (x, n, v) :: l, m => match m with
    | [] => false
    | (y, k, u, M) :: m => match Nat.beq x y && Nat.beq n k && Nat.beq v u && entryOk D x n v M with
      | true => linkOk D l m
      | false => false

end LargeLists.Check
