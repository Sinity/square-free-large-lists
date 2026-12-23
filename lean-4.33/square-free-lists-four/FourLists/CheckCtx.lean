module

public import FourLists.CheckFee
public import FourLists.FeeData.CtxBase

/-!
# The checker for what an edge after `0102010` keeps

`c` is the end of the history before `S = 0102010`: its last letter is 4, and other letters that do
not occur in `S z` are 5, 6, …. The program runs through all such `c` with at most five letters,
from the last letter on.
-/

@[expose] public section

namespace LargeLists.Check

/-- Do the two words agree in the first `p` letters? -/
def pre : Nat → List Nat → List Nat → Bool
  | 0, _, _ => true
  | _+1, [], _ => false
  | _+1, _ :: _, [] => false
  | p+1, a :: l, b :: m => match Nat.beq a b with
    | true => pre p l m
    | false => false

/-- Does `r` begin with a square of period at least `p`, if the second word is `r` without its first
`p` letters? -/
def sqHead (r : List Nat) : List Nat → Nat → Bool
  | [], _ => false
  | b :: d, p => match pre p r (b :: d) with
    | true => true
    | false => sqHead r d (Nat.succ p)

/-- A second payer: `δ`, then the word `Z` before it with its length, then its letter. -/
abbrev Front := Nat × List Nat × Nat × Nat

def fronts (c : List Nat) : List Front :=
  (List.range (min 5 c.length)).map fun δ =>
    (δ, Split.cellZ c δ, (Split.cellZ c δ).length, Split.cellT c δ)

/-- Is there a square with this second payer and with `R` between the payers? Then `|Y| = |R| -
|Z|`. -/
def hit (R : List Nat) (f : Front) : Bool :=
  Nat.ble f.2.2.1 R.length && Nat.ble (Nat.add (Nat.sub R.length f.2.2.1) f.1) 4 &&
    pre f.2.2.1 f.2.1 (R.drop (Nat.sub R.length f.2.2.1)) &&
    !(R == [2, 3] && Nat.beq (Nat.add (Nat.sub R.length f.2.2.1) f.1) 2)

/-- The group of `R` and the letter `t`, as `Split.mask`. -/
def maskF (R : List Nat) (t : Nat) : List Front → Nat
  | [] => 0
  | f :: fs => match Nat.beq f.2.2.2 t with
    | false => maskF R t fs
    | true => match hit R f with
      | false => maskF R t fs
      | true => Nat.add (Nat.pow 2 (Nat.add (Nat.mul 5 (Nat.sub R.length f.2.2.1)) f.1))
        (maskF R t fs)

def shareOf (m : Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | y :: l => match Nat.beq y.1 m with
    | true => y.2
    | false => shareOf m l

/-- What the first payer keeps, in units of 1/64. -/
def weightF (x : List Nat × List (Nat × Nat)) (all : List Front) (f : Front) : Nat :=
  match x.1 == [0, 1, 0] with
  | true => 64
  | false => force (maskF x.1 f.2.2.2 all) fun m =>
      Nat.sub 64 (Split.entry (shareOf m x.2) (Nat.sub x.1.length f.2.2.1) f.1)

/-- Collect the terms for one word `R` and pass them on. -/
def inner (x : List Nat × List (Nat × Nat)) (all : List Front) (k : List (Nat × Nat × Nat) → Bool) :
    List Front → List (Nat × Nat × Nat) → Bool
  | [], acc => k acc
  | f :: fs, acc => match hit x.1 f with
    | false => inner x all k fs acc
    | true => force (weightF x all f) fun w => match Nat.beq w 0 with
      | true => inner x all k fs acc
      | false => force (Nat.sub x.1.length f.2.2.1) fun r =>
        force (rowW (Split.S7 ++ 3 :: x.1.take r)) fun row =>
          inner x all k fs ((w, 2 + f.1 + 2 * r, row) :: acc)

def gather (all : List Front) (k : List (Nat × Nat × Nat) → Bool) :
    List (List Nat × List (Nat × Nat)) → List (Nat × Nat × Nat) → Bool
  | [], acc => k acc
  | x :: xs, acc => inner x all (gather all k xs) all acc

/-- `base + terms ≤ 64 D lim` for all lengths. -/
def aboveBase (ts : List (Nat × Nat × Nat)) : Nat → List (Nat × Nat) → List Nat → List Nat → Bool
  | _, [], _, _ => true
  | i, R :: Rs, b :: bs, l :: ls =>
    match Nat.ble (sumT R.1 i ts b) (Nat.mul (Nat.mul 64 Data.D) l) with
    | true => aboveBase ts (Nat.succ i) Rs bs ls
    | false => false
  | _, _ :: _, _, _ => false

/-- The letters before the last one, as far back as they occur in `4 S`, with the names of
`ctxRows`. -/
def keyOf (c : List Nat) : List Nat :=
  ((c.dropLast.reverse.takeWhile fun x => !Nat.beq x 3 && Nat.ble x 4).reverse).map fun x =>
    if x = 4 then 0 else x + 1

def nodeOk (c : List Nat) : Bool :=
  match Data.ctxRows.find? fun x => x.1 == keyOf c with
  | none => false
  | some x => gather (fronts c) (fun ts => aboveBase ts 0 Data.wide Data.ctxBase x.2) Split.table []

/-- All `c` that are extended by at most `d` letters; `fr` is the next unused name. -/
def walk : Nat → List Nat → Nat → Bool
  | 0, c, _ => nodeOk c
  | d+1, c, fr => nodeOk c && (List.range (fr+1)).all fun x =>
      sqHead (x :: (c ++ Split.S7 ++ [3])) (c ++ Split.S7 ++ [3]) 1 ||
        walk d (x :: c) (if x = fr then fr+1 else fr)

/-- The part of `walk (d+1) c fr` that writes `x` before `c`. -/
def branch (d : Nat) (c : List Nat) (fr x : Nat) : Bool :=
  sqHead (x :: (c ++ Split.S7 ++ [3])) (c ++ Split.S7 ++ [3]) 1 ||
    walk d (x :: c) (if x = fr then fr+1 else fr)

theorem walk_of_branches {d : Nat} {c : List Nat} {fr : Nat} (h : nodeOk c = true)
    (h0 : ∀ x < fr+1, x % 4 = 0 → branch d c fr x = true)
    (h1 : ∀ x < fr+1, x % 4 = 1 → branch d c fr x = true)
    (h2 : ∀ x < fr+1, x % 4 = 2 → branch d c fr x = true)
    (h3 : ∀ x < fr+1, x % 4 = 3 → branch d c fr x = true) : walk (d+1) c fr = true := by
  unfold walk
  rw [Bool.and_eq_true]
  refine ⟨h, List.all_eq_true.mpr fun x hx => ?_⟩
  have hx := List.mem_range.mp hx
  have hm : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by omega
  rcases hm with hm | hm | hm | hm
  · exact h0 x hx hm
  · exact h1 x hx hm
  · exact h2 x hx hm
  · exact h3 x hx hm

/-- The table has every word `R` with at most four letters for which `0102010 3 R` is square-free,
once. -/
def tableOk : Bool :=
  ((List.range 5).all fun k => (Split.words k).all fun R => !Split.sqFree (Split.S7 ++ 3 :: R) ||
    (Split.table.map Prod.fst).contains R) && decide (Split.table.map Prod.fst).Nodup

end LargeLists.Check
