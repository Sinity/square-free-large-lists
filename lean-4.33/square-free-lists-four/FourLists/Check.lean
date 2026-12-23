module

/-!
# The checker for entries

Programs evaluated by the kernel. A word over `0,1,2,3` is a number in base 4, the last letter being
the lowest digit; its length is kept separately. Table words have last letter 0. Nothing is proved
here; see `Packed.lean`, `Cands.lean`, `Names.lean` and `Step.lean`.
-/

@[expose] public section

namespace LargeLists.Check

/-- Evaluate `x` to a literal before passing it on. -/
@[reducible] def force {α : Type} (x : Nat) (f : Nat → α) : α :=
  Nat.rec (f 0) (fun n _ => f (Nat.succ n)) x

def shl (x n : Nat) : Nat := Nat.shiftLeft x (Nat.mul 2 n)
def shr (x n : Nat) : Nat := Nat.shiftRight x (Nat.mul 2 n)
def low (x n : Nat) : Nat := Nat.mod x (Nat.shiftLeft 1 (Nat.mul 2 n))

/-! ## Squares -/

/-- `u` marks places; the result marks places where a run of `k + ∑ ds` marks starts, if `u` marks
the starts of runs of `k`. Every `d` must be at most the length reached so far. -/
def runs : List Nat → Nat → Nat
  | [], u => u
  | d :: ds, u => force (Nat.land u (shr u d)) (runs ds)

/-- Marks the places `i < m` at which the letters `i` and `i+P` of `x` agree; `mask` marks all
places `i < m`. -/
def agree (x P mask : Nat) : Nat :=
  force (Nat.xor x (shr x P)) fun y =>
    Nat.xor mask (Nat.land mask (Nat.lor y (Nat.shiftRight y 1)))

/-- For the periods 1, 2, …: the steps that lead from runs of length 1 to runs of length `P`. -/
def steps : List (Nat × List Nat) :=
  [(1,[]), (2,[1]), (3,[1,1]), (4,[1,2]), (5,[1,2,1]), (6,[1,2,2]), (7,[1,2,3]), (8,[1,2,4]),
    (9,[1,2,4,1]),
   (10,[1,2,4,2]), (11,[1,2,4,3]), (12,[1,2,4,4]), (13,[1,2,4,5]), (14,[1,2,4,6]), (15,[1,2,4,7]),
   (16,[1,2,4,8]), (17,[1,2,4,8,1]), (18,[1,2,4,8,2]), (19,[1,2,4,8,3])]

/-- `(4^m-1)/3` -/
def mask (m : Nat) : Nat := Nat.div (Nat.pred (Nat.shiftLeft 1 (Nat.mul 2 m))) 3

/-- Has the word `x` of length `n` a square? -/
def sqIn (x n : Nat) : List (Nat × List Nat) → Bool
  | [] => false
  | (P, ds) :: L => match Nat.ble (Nat.mul 2 P) n with
    | false => false
    | true => match Nat.beq (force (agree x P (mask (Nat.sub n P))) (runs ds)) 0 with
      | true => sqIn x n L
      | false => true

/-- The word `p` of length `m` is certainly no kill after the word `h` of length `n` with last
letter 0. -/
def noKill (h n p m : Nat) : Bool :=
  match force (Nat.add (shl h (Nat.pred m)) (shr p 1)) (fun x =>
    sqIn x (Nat.pred (Nat.add n m)) steps) with
  | true => true
  | false => sqIn p (Nat.succ m) steps

/-! ## Names in order of appearance, and the table of upper entries -/

/-- One node: the row for the word read so far (backwards), and the four next letters. -/
inductive Trie where
  | nil
  | node (row : Nat) (a b c d : Trie)

/-- Position of `x` in the list of letters seen, or its length. -/
def idx (x : Nat) : List Nat → Nat
  | [] => 0
  | a :: s => match Nat.beq a x with
    | true => 0
    | false => (idx x s).succ

def add (x : Nat) : List Nat → List Nat
  | [] => [x]
  | a :: s => match Nat.beq a x with
    | true => a :: s
    | false => a :: add x s

def Trie.child : Trie → Nat → Trie
  | .nil, _ => .nil
  | .node _ a _ _ _, 0 => a
  | .node _ _ b _ _, 1 => b
  | .node _ _ _ c _, 2 => c
  | .node _ _ _ _ d, 3 => d
  | .node _ _ _ _ _, _ => .nil

/-- Row of the longest table word at the start of `r`, up to names; `best` is the row found so far.
-/
def look : List Nat → Trie → List Nat → Nat → Nat
  | [], .nil, _, best => best
  | [], .node row _ _ _ _, _, _ => row
  | _ :: _, .nil, _, best => best
  | x :: r, .node row a b c d, seen, _ =>
    look r (Trie.child (.node row a b c d) (idx x seen)) (add x seen) row

/-- The last `k` letters, backwards. -/
def lets : Nat → Nat → List Nat
  | 0, _ => []
  | k+1, x => force (Nat.mod x 4) fun a => a :: force (Nat.div x 4) (lets k)

/-! ## Candidates and terms -/

abbrev Words := List (Nat × Nat)

/-- `c g c` for the given words `c` of length `j`; `g` has length `a`, and `n = 2j+a`. -/
def wrap (g a j n : Nat) : List Nat → Words → Words
  | [], rest => rest
  | c :: cs, rest => (n, Nat.add (shl (Nat.add (shl c a) g) j) c) :: wrap g a j n cs rest

/-- All `c g c` with at most `M` letters, from length `j` of `c` on. -/
def wraps (M g a : Nat) : Nat → List (List Nat) → Words → Words
  | _, [], rest => rest
  | j, cs :: E, rest => force (Nat.add (Nat.mul 2 j) a) fun n => match Nat.ble n M with
    | true => wrap g a j n cs (wraps M g a (Nat.succ j) E rest)
    | false => rest

/-- `g` runs through the ends of `h` with `a+1, …, 2` letters. -/
def form1 (M : Nat) (E : List (List Nat)) (h : Nat) : Nat → Words → Words
  | 0, rest => rest
  | a+1, rest => match Nat.beq a 0 with
    | true => rest
    | false => force (low h (Nat.succ a)) fun g => wraps M g (Nat.succ a) 0 E (form1 M E h a rest)

/-- Continuations forced by an end of `h` with period `P`; `e` is the length of its first `·-P`
letters. -/
def run2 (M h n P : Nat) : Nat → Words → Words
  | 0, rest => rest
  | e+1, rest => match Nat.ble (Nat.add P (Nat.succ e)) n with
    | false => run2 M h n P e rest
    | true => match Nat.beq (low h (Nat.succ e)) (low (shr h P) (Nat.succ e)) with
      | false => run2 M h n P e rest
      | true => match Nat.ble (Nat.sub P (Nat.succ e)) M with
        | false => run2 M h n P e rest
        | true => (Nat.sub P (Nat.succ e), low (shr h (Nat.succ e)) (Nat.sub P (Nat.succ e))) ::
          run2 M h n P e rest

def form2 (M h n : Nat) : Nat → Words → Words
  | 0, rest => rest
  | P+1, rest => run2 M h n (Nat.succ P) P (form2 M h n P rest)

def cands (M : Nat) (E : List (List Nat)) (h n : Nat) : Words :=
  form1 M E h n (form2 M h n n [])

/-- The row for the word `0 p`, `m` the length of `p`: `two` for a single letter `p`, else the row
of the table word that matches the last letters, or `top`. -/
def rowOf (T : Trie) (top two m p : Nat) : Nat :=
  match Nat.beq m 1 with
  | true => two
  | false => look (lets (match Nat.ble m 6 with | true => Nat.succ m | false => 7) p) T [] top

/-- The candidates that are not excluded, with length and row. -/
def terms (T : Trie) (h n top two : Nat) : Words → Words
  | [] => []
  | (m, x) :: ps => force x fun p => match noKill h n p m with
    | true => terms T h n top two ps
    | false => force (rowOf T top two m p) fun row => (m, row) :: terms T h n top two ps

/-! ## Arithmetic -/

/-- Field `j` of a row. -/
def fld (row j : Nat) : Nat := Nat.mod (Nat.shiftRight row (Nat.mul 40 j)) (Nat.shiftLeft 1 40)

/-- Sum of `R n * row (i-n)` over the terms with `n ≤ i`. -/
def total (R i : Nat) : Words → Nat → Nat
  | [], s => s
  | (n, row) :: ts, s => match Nat.ble n i with
    | true => force (Nat.add s (Nat.mul (fld R n) (fld row (Nat.sub i n)))) (total R i ts)
    | false => total R i ts s

/-- The sum stays below `lim`, for the lengths `i`, `i+1`, … with ratio rows `Rs`. Up to `M` nothing
is lost beyond the list, afterwards at most `tl`. `v` is the claimed entry. -/
def allOk (D v tl M : Nat) (ts : Words) : Nat → List Nat → Bool
  | _, [] => true
  | i, R :: Rs => match Nat.ble (total R i ts (Nat.mul D (match Nat.ble i M with
      | true => v
      | false => Nat.add v tl))) (Nat.mul D D) with
    | true => allOk D v tl M ts (Nat.succ i) Rs
    | false => false

/-- One lower entry. -/
def loOk (D : Nat) (T : Trie) (E : List (List Nat)) (Rs : List Nat) (top two h n v M tl : Nat) :
    Bool :=
  allOk D v tl M (terms T h n top two (cands M E h n)) 1 Rs

end LargeLists.Check
