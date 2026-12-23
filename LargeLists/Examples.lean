module

public import LargeLists.Equal

@[expose] public section

/-!
# The numbers in the paper

`cnt` counts square-free continuations by a program on lists of numbers that the kernel can
run; `F_eq_cnt` says that it computes `F`. The current word is stored in reverse, so only
squares at the front of the list have to be looked for.
-/

namespace LargeLists

open Finset

/-- `v` and `w` have the same first `p` letters. -/
def same : ℕ → List ℕ → List ℕ → Bool
  | 0, _, _ => true
  | p + 1, a :: v, b :: w => Nat.beq a b && same p v w
  | _ + 1, _, _ => false

/-- `w` begins with a square. -/
def front (w : List ℕ) : Bool :=
  (List.range (w.length / 2)).any fun p => same (p + 1) w (w.drop (p + 1))

/-- The number of ways to put `k` letters below `q` before `w` without making a square. -/
def cnt (q : ℕ) : ℕ → List ℕ → ℕ
  | 0, _ => 1
  | k + 1, w => ((List.range q).map fun a => bif front (a :: w) then 0 else cnt q k (a :: w)).sum

/-- `w` has no square. -/
def free : List ℕ → Bool
  | [] => true
  | a :: w => !front (a :: w) && free w

theorem same_iff {p : ℕ} {v w : List ℕ} :
    same p v w = true ↔ ∃ x y z, x.length = p ∧ v = x ++ y ∧ w = x ++ z := by
  induction p generalizing v w with
  | zero => exact ⟨fun _ => ⟨[], v, w, rfl, rfl, rfl⟩, fun _ => rfl⟩
  | succ p ih =>
    constructor
    · intro h
      match v, w, h with
      | a :: v, b :: w, h =>
        rw [same, Bool.and_eq_true, Nat.beq_eq] at h
        obtain ⟨rfl, x, y, z, rfl, rfl, rfl⟩ := And.imp_right ih.mp h
        exact ⟨a :: x, y, z, rfl, rfl, rfl⟩
    · rintro ⟨x, y, z, hx, rfl, rfl⟩
      match x, hx with
      | a :: x, hx =>
        rw [List.cons_append, List.cons_append, same, Bool.and_eq_true, Nat.beq_eq]
        exact ⟨rfl, ih.mpr ⟨x, y, z, by simpa using hx, rfl, rfl⟩⟩

theorem front_iff {w : List ℕ} : front w = true ↔ ∃ x y, x ≠ [] ∧ w = x ++ x ++ y := by
  rw [front, List.any_eq_true]
  constructor
  · rintro ⟨p, -, h⟩
    obtain ⟨x, y, z, hx, h1, h2⟩ := same_iff.mp h
    rw [h1, ← hx, List.drop_left] at h2
    exact ⟨x, z, by rintro rfl; simp at hx, by rw [h1, h2, List.append_assoc]⟩
  · rintro ⟨x, y, hx, rfl⟩
    have := List.length_pos_iff.mpr hx
    refine ⟨x.length - 1, ?_, same_iff.mpr ⟨x, x ++ y, y, by omega, List.append_assoc .., ?_⟩⟩
    · rw [List.mem_range, List.length_append, List.length_append]
      omega
    · rw [Nat.sub_add_cancel this, List.append_assoc, List.drop_left]

theorem good_cons {a : ℕ} {w : List ℕ} :
    Good (a :: w) ↔ front (a :: w) = false ∧ Good w := by
  rw [← Bool.not_eq_true, front_iff]
  constructor
  · refine fun h => ⟨?_, fun x u y hu e => h (a :: x) u y hu (by rw [e]; rfl)⟩
    rintro ⟨x, y, hx, e⟩
    exact h [] x y hx (by simpa using e)
  · rintro ⟨h1, h2⟩ x u y hu e
    cases x with
    | nil => exact h1 ⟨u, y, hu, by simpa using e⟩
    | cons b x => exact h2 x u y hu (List.cons.inj e).2

theorem good_reverse {α : Type} {w : List α} : Good w.reverse ↔ Good w := by
  have key {w : List α} (h : Good w) : Good w.reverse := by
    intro x u y hu e
    refine h y.reverse u.reverse x.reverse (by simpa using hu) ?_
    rw [← w.reverse_reverse, e]
    simp
  exact ⟨fun h => by simpa using key h, key⟩

theorem free_iff {w : List ℕ} : free w = true ↔ Good w := by
  induction w with
  | nil =>
    refine ⟨fun _ x u y hu e => hu ?_, fun _ => rfl⟩
    simp_all
  | cons a w ih => rw [free, Bool.and_eq_true, Bool.not_eq_true', ih, good_cons]

/-- The history `w` as the program stores it. -/
def store {q : ℕ} (w : List (Fin q)) : List ℕ := (w.map Fin.val).reverse

theorem good_store {q : ℕ} {w : List (Fin q)} : Good (store w) ↔ Good w :=
  good_reverse.trans (good_map fun _ _ _ _ h => Fin.ext h)

theorem F_eq_cnt {q : ℕ} (k : ℕ) {w : List (Fin q)} (hw : Good w) :
    F w k = cnt q k (store w) := by
  induction k generalizing w with
  | zero => rw [F_zero, ite_eq_left hw, cnt]
  | succ k ih =>
    rw [F_succ, cnt]
    have h (a : Fin q) : F (w ++ [a]) k =
        bif front (a.val :: store w) then 0 else cnt q k (a.val :: store w) := by
      have e : store (w ++ [a]) = a.val :: store w := by simp [store]
      by_cases hg : Good (w ++ [a])
      · have := (good_cons.mp (e ▸ good_store.mpr hg)).1
        rw [ih hg, e, this, cond_false]
      · have : front (a.val :: store w) = true := by
          by_contra h
          exact hg (good_store.mp (e ▸ good_cons.mpr ⟨by simpa using h, good_store.mpr hw⟩))
        rw [F_bad hg, this, cond_true]
    rw [sum_congr rfl fun a _ => h a,
      ← sum_range fun a => bif front (a :: store w) then 0 else cnt q k (a :: store w)]
    rfl

/-- `F` for a concrete history. -/
theorem F_eq {q k n : ℕ} {w : List (Fin q)}
    (h : (free (store w) && Nat.beq (cnt q k (store w)) n) = true) : F w k = n := by
  rw [Bool.and_eq_true, Nat.beq_eq] at h
  rw [F_eq_cnt k (good_store.mp (free_iff.mp h.1)), h.2]

/-- Merging the letters 1 and 3 of `01230` gives more continuations by four letters. -/
theorem merging :
    (F ([0,1,2,3,0] : List (Fin 4)) 4 = 53 ∧ F ([0,1,2,1,0] : List (Fin 4)) 4 = 54) ∧
    (F ([0,1,2,3,0] : List (Fin 5)) 4 = 206 ∧ F ([0,1,2,1,0] : List (Fin 5)) 4 = 207) ∧
    F ([0,1,2,3,0] : List (Fin 6)) 4 = 547 ∧ F ([0,1,2,1,0] : List (Fin 6)) 4 = 548 := by
  refine ⟨⟨F_eq ?_, F_eq ?_⟩, ⟨F_eq ?_, F_eq ?_⟩, F_eq ?_, F_eq ?_⟩ <;> decide +kernel

/-- Figure 1: six letters, five more to come. -/
theorem figure :
    F ([0,1,2,3,4,5,0] : List (Fin 6)) 5 = 2639 ∧ F ([0,1,2,3,4,5,1] : List (Fin 6)) 5 = 2636 ∧
    F ([0,1,2,3,4,5,2] : List (Fin 6)) 5 = 2622 ∧ F ([0,1,2,3,4,5,3] : List (Fin 6)) 5 = 2552 ∧
    F ([0,1,2,3,4,5,4] : List (Fin 6)) 5 = 2200 ∧ F ([0,1,2,3,4,5,5] : List (Fin 6)) 5 = 0 ∧
    F ([1,2,3,4,5,0] : List (Fin 6)) 5 = 2640 := by
  refine ⟨F_eq ?_, F_eq ?_, F_eq ?_, F_eq ?_, F_eq ?_, F_bad (fun h => ?_) 5, F_eq ?_⟩
  on_goal 6 => exact h [0,1,2,3,4] [5] [] (by simp) rfl
  all_goals decide +kernel

/-- Each of four letters completes a square after `010201030102010`, of period 1, 2, 4, 8. -/
theorem four_periods : Good [0,1,0,2,0,1,0,3,0,1,0,2,0,1,0] ∧
    ∀ t ∈ [(0, 1), (1, 2), (2, 4), (3, 8)],
      Sq ([0,1,0,2,0,1,0,3,0,1,0,2,0,1,0] ++ [t.1]) (16 - 2 * t.2) t.2 := by
  refine ⟨good_reverse.mp (free_iff.mp (by decide +kernel)), ?_⟩
  unfold Sq
  decide +kernel

end LargeLists
