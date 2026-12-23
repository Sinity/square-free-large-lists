module

public import FourLists.Cover
public import FourLists.FeeRow
public import FourLists.LongStep
public import FourLists.Wide

/-!
# Fee and gap, for words over 0, 1, 2, 3

`S` is square-free over 1, 2, 3, the new letter is 0 and the history ends in `0 S`. A fee that fits
into the row of `S` is at most the difference between the continuations after `S 0` and after the
history with any letter `y`.
-/

@[expose] public section

namespace LargeLists.Check.Data

open LargeLists Finset
open scoped Classical

theorem feeInput : FeeInput where
  upper := upperValid
  wide := fun _ _ h1 h2 => (wide_valid h1 h2).1
  pow := W_pow
  first := firstW_eq

/-! ## The tables for the gaps -/

theorem gapRows_valid : GapRows D gapRows := by
  intro j l m h1 h2 h3 h4
  set i := j - l with hi
  obtain ⟨c1, c2⟩ := gapRows_ok (min i 44) (by omega)
  rcases Nat.le_total l m with h | h
  · have a1 := c1 (m-l) (by omega) (by omega)
    have a2 := (wide_valid (i := i) (n := m-l) (by omega) (by omega)).2
    rw [show m - l + 4 = m + 4 - l by omega] at a1
    rw [show i - (m-l) = j - m by omega] at a2
    rw [Nat.mul_comm D]
    exact (Nat.mul_le_mul_right _ a1).trans a2
  · rcases Nat.eq_or_lt_of_le h with rfl | h
    · have a1 := c1 0 (by omega) (by omega)
      have a2 := (wide_valid (i := i) (n := 0) (by omega) (by omega)).2
      rw [Nat.zero_add] at a1
      rw [Nat.sub_zero] at a2
      rw [Nat.add_sub_cancel_left, ← hi, Nat.mul_comm D]
      exact (Nat.mul_le_mul_right _ a1).trans a2
    · have a1 := c2 (l-m) (by omega) (by omega)
      have a2 := (wide_valid (i := i + (l-m)) (n := l-m) (by omega) (by omega)).1
      rw [show min (i + (l-m)) 44 = min (min i 44 + (l-m)) 44 by omega, Nat.add_sub_cancel,
        show i + (l-m) = j - m by omega] at a2
      rw [show 4 - (l-m) = m + 4 - l by omega] at a1
      refine Nat.le_of_mul_le_mul_right ?_ D_pos
      calc _ = fld (gapRows.getD (min i 44) 0) (m + 4 - l) * (W (Fin 4) i * D) := by ring
        _ ≤ fld (gapRows.getD (min i 44) 0) (m + 4 - l) * (_ * W (Fin 4) (j-m)) :=
          Nat.mul_le_mul_left _ a2
        _ = _ * W (Fin 4) (j-m) := (Nat.mul_assoc _ _ _).symm
        _ ≤ D * D * W (Fin 4) (j-m) := Nat.mul_le_mul_right _ a1
        _ = _ := by ring

theorem longValid : LowerValid D lowerLong := by
  refine lower_valid D_pos (listed_words long_good) fun k => ?_
  intro w hne hg
  exact lower_of_link long_link longAll_ok k w hne hg

/-! ## Any letter -/

/-- The fee `f` fits, for the letter `y` after the history `x 0 S`. -/
def Covers (S x : List (Fin 4)) (f : ℝ) (j : ℕ) (y : Fin 4) : Prop :=
  (F (x ++ 0 :: S ++ [y]) j : ℝ) + f ≤ F (S ++ [0]) j

theorem hist (S x : List (Fin 4)) (y : Fin 4) (j : ℕ) : F (x ++ 0 :: S ++ [y]) j ≤
    F (S ++ [y]) j := by
  rw [show x ++ 0 :: S ++ [y] = x ++ [0] ++ (S ++ [y]) by simp]; exact F_append _ _ _

/-- With less than `|S|` letters to come there is no fee. -/
theorem covers_short {S x : List (Fin 4)} (hS : Good S) (h0 : 0 ∉ S) {f : ℝ} (hf : f ≤ 0) (j : ℕ)
    (y : Fin 4) :
    Covers S x f j y := by
  have h1 := (hist S x y j).trans (exchange_all hS h0 y j)
  have : (F (x ++ 0 :: S ++ [y]) j : ℝ) ≤ F (S ++ [0]) j := by exact_mod_cast h1
  unfold Covers; linarith

theorem covers_nat {S x : List (Fin 4)} {f : ℝ} {j r w : ℕ} {y : Fin 4} (hf : f * D ≤ r * w)
    (h : F (x ++ 0 :: S ++ [y]) j * D + r * w ≤ F (S ++ [0]) j * D) : Covers S x f j y := by
  have hD : (0:ℝ) < D := by exact_mod_cast D_pos
  have h : (F (x ++ 0 :: S ++ [y]) j : ℝ) * D + r * w ≤ F (S ++ [0]) j * D := by exact_mod_cast h
  unfold Covers
  refine le_of_mul_le_mul_right ?_ hD
  linarith

/-- A letter that cannot follow `S` is no problem once the letter 0 is settled. -/
theorem covers_bad {S x : List (Fin 4)} {f : ℝ} {j : ℕ} {y : Fin 4} (h : Covers S x f j 0)
    (hy : ¬ Good (S ++ [y])) :
    Covers S x f j y := by
  have h1 := hist S x y j
  rw [F_bad hy, Nat.le_zero] at h1
  have : (0:ℝ) ≤ F (x ++ 0 :: S ++ [0]) j := Nat.cast_nonneg _
  unfold Covers at h ⊢
  rw [h1, Nat.cast_zero]; linarith

/-! ## At most nine letters -/

theorem rowAt_min (l : List (List ℕ × List ℕ)) (S : List ℕ) (i : ℕ) : rowAt l S (min i 44) =
    rowAt l S i := by
  unfold rowAt
  split
  · rfl
  · rw [show min (min i 44) 44 = min i 44 by omega]

theorem feeAt_min (n s i : ℕ) : feeAt n s (min i 44) = feeAt n s i := by
  unfold feeAt
  cases Nat.ble n 8 with
  | true => simp only; unfold feeRow; rw [rowAt_min, rowAt_min]
  | false => simp only [show min (min i 44) 44 = min i 44 by omega]

/-- The fee for an old letter. -/
theorem old_short {S : List (Fin 4)} (hl : S.length ≤ 9) (hS : Good S) (h0 : 0 ∉ S) {y : Fin 4}
    (hy : y ∈ S)
    (hSy : Good (S ++ [y])) {j : ℕ} (hj : S.length ≤ j) :
    F (S ++ [y]) j * D + feeAt S.length (enc S) (j - S.length) * W (Fin 4) (j - S.length) ≤
      F (S ++ [0]) j * D := by
  obtain ⟨seen, gs, h1, ⟨y', K, h2⟩, h3, h4⟩ := exchange_entry hl hS h0 hy hSy
  have hk : ∀ i, feeAt S.length (enc (S.map (nm seen))) i = feeAt S.length (enc S) i := by
    have hl : (S.map (nm seen)).length = S.length := List.length_map _
    have e : key S.length (enc (S.map (nm seen))) = key S.length (enc S) := by
      conv_lhs => rw [← hl]
      rw [key_eq, key_eq, List.map_map]
      congr 1
      refine names_map (K := S) (f := Fin.val ∘ nm seen) (g := Fin.val) (fun a ha b hb h => ?_)
        (fun a _ b _ h => Fin.ext h) S [] (fun _ h => h) (by simp)
      exact nm_inj h1 a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb) (Fin.ext h)
    intro i
    unfold feeAt
    rw [e]
  rcases Nat.lt_or_ge j 10 with h | h
  · rw [← hk]; exact h4 j hj (by omega)
  refine le_trans (Nat.add_le_add_left ?_ _) (h3 j h)
  have h5 := List.all_eq_true.mp exchange_long_fee _ h2
  unfold longEntry at h5
  simp only [force_eq] at h5
  have h6 := Nat.le_of_ble_eq_true (List.all_eq_true.mp h5 (min j 59 - 10)
    (List.mem_range.mpr (by omega)))
  have e1 : Nat.add (min j 59 - 10) 10 = min j 59 := by show min j 59 - 10 + 10 = _; omega
  have e2 : feeAt S.length (enc (S.map (nm seen))) (Nat.sub (min j 59) S.length) =
      feeAt S.length (enc S) (j - S.length) := by
    rw [hk, ← feeAt_min, ← feeAt_min _ _ (j - S.length)]
    congr 1
    show min (min j 59 - S.length) 44 = _
    omega
  rw [e1, e2, show min (min j 59) 44 =
    min j 44 by omega, show min (min j 59 - 10) 16 = min j 26 - 10 by omega] at h6
  have h7 := (wide_valid (i := j) (n := S.length) hj (by omega)).1
  refine Nat.le_of_mul_le_mul_right ?_ D_pos
  calc _ = feeAt S.length (enc S) (j - S.length) * (W (Fin 4) (j - S.length) * D) := by ring
    _ ≤ feeAt S.length (enc S) (j - S.length) * (_ * W (Fin 4) j) := Nat.mul_le_mul_left _ h7
    _ = _ * W (Fin 4) j := (Nat.mul_assoc _ _ _).symm
    _ ≤ D * gs.getD (min j 26 - 10) 0 * W (Fin 4) j := Nat.mul_le_mul_right _ h6
    _ = _ := by ring

/-- The listed words `S` with at most nine letters. -/
theorem covers_listed {S : List (Fin 4)} (hk : S.map Fin.val ∈ loses.map Prod.fst)
    (hl : S.length ≤ 9) (hS : Good S)
    (h0 : 0 ∉ S) (hc : ∀ y, y ≠ 0 → y ∈ S) (x : List (Fin 4)) {f : ℝ} {j : ℕ} (hj : S.length ≤ j)
    (hf : f * D ≤ feeAt S.length (enc S) (j - S.length) * W (Fin 4) (j - S.length)) (y : Fin 4) :
      Covers S x f j y := by
  obtain ⟨⟨k, K⟩, h1, h2⟩ := List.mem_map.mp hk
  simp only at h2
  subst h2
  have h3 := List.all_eq_true.mp loses_ok _ h1
  simp only [List.length_map, ofLetters_eq] at h3
  have h4 := gap_of_check D_pos lowerValid gapRows_valid gapRows_length firstW_eq (c := []) h3 x hj
  rw [feeAt_min, List.nil_append] at h4
  have z := covers_nat hf h4
  by_cases hy : y = 0
  · rw [hy]; exact z
  by_cases hg : Good (S ++ [y])
  · refine covers_nat hf (le_trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ (hist S x y j)) _)
      ?_)
    exact old_short hl hS h0 (hc y hy) hg hj
  · exact covers_bad z hg

/-- The type `0102010`; `c` is the end of the history before `0 S`. -/
theorem covers_seven {c S : List (Fin 4)} (hS : S.map Fin.val = [1,2,1,3,1,2,1])
    (hc : c.map Fin.val ∈ losesSeven.map Prod.fst) (x : List (Fin 4)) {f : ℝ} {j : ℕ}
      (hj : S.length ≤ j)
    (hf : f * D ≤ rowAt ctxRows (c.map Fin.val) (j - S.length) * W (Fin 4) (j - S.length))
      (y : Fin 4) :
    Covers S (x ++ c) f j y := by
  obtain ⟨⟨k, K⟩, h1, h2⟩ := List.mem_map.mp hc
  simp only at h2
  subst h2
  have h3 := List.all_eq_true.mp losesSeven_ok _ h1
  simp only at h3
  rw [← hS] at h3
  have h4 := gap_of_check D_pos lowerValid gapRows_valid gapRows_length firstW_eq h3 x hj
  rw [rowAt_min, ← List.append_assoc] at h4
  have z := covers_nat hf h4
  by_cases hy : y = 0
  · rw [hy]; exact z
  refine covers_bad z ?_
  have e : S = [1,2,1,3,1,2,1] := List.map_injective_iff.mpr Fin.val_injective hS
  subst e
  have : y = 1 ∨ y = 2 ∨ y = 3 := by
    have := y.isLt
    have : y.val ≠ 0 := fun h => hy (Fin.ext h)
    rcases (by omega : y.val = 1 ∨ y.val = 2 ∨ y.val = 3) with h | h | h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Or.inl (Fin.ext h))
    · exact Or.inr (Or.inr (Fin.ext h))
  intro hg
  rcases this with rfl | rfl | rfl
  · exact hg [1,2,1,3,1,2] [1] [] (by simp) (by simp)
  · exact hg [1,2,1,3] [1,2] [] (by simp) (by simp)
  · exact hg [] [1,2,1,3] [] (by simp) (by simp)

/-! ## At least ten letters -/

/-- For an old letter after at least nine letters the general margin suffices. -/
theorem old_long {S : List (Fin 4)} (hl : 10 ≤ S.length) (hS : Good S) (h0 : 0 ∉ S) {y : Fin 4}
    (hy : y ∈ S)
    (hSy : Good (S ++ [y])) {j : ℕ} (hj : S.length ≤ j) {r : ℕ} (hr : r ≤ 400000000) :
    F (S ++ [y]) j * D + r * W (Fin 4) (j - S.length) ≤ F (S ++ [0]) j * D := by
  have h1 := (exchange_many hS h0 hy (by omega : 10 ≤ j)).resolve_right fun h => h hSy
  have hW : (0:ℝ) ≤ W (Fin 4) j := Nat.cast_nonneg _
  have h2 : (W (Fin 4) (j - S.length) : ℝ) ≤ ((B:ℝ)/D)^10 * W (Fin 4) j :=
    (W_pow j _ hj).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one (by positivity) (by norm_num [B, D]) hl) hW)
  have h3 : (400000000 : ℝ) * ((B:ℝ)/D)^10 ≤ 39/10000 * D := by norm_num [B, D]
  have h4 : (r : ℝ) ≤ 400000000 := by exact_mod_cast hr
  have h5 := mul_le_mul_of_nonneg_right h3 hW
  have h6 : (r : ℝ) * W (Fin 4) (j - S.length) ≤ 400000000 * (((B:ℝ)/D)^10 * W (Fin 4) j) :=
    mul_le_mul h4 h2 (Nat.cast_nonneg _) (by norm_num)
  have h7 := mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg (α := ℝ) D)
  have : (F (S ++ [y]) j : ℝ) * D + r * W (Fin 4) (j - S.length) ≤ F (S ++ [0]) j * D := by linarith
  exact_mod_cast this

theorem field_six (i : ℕ) (h : 2 ≤ i) : fld (gapRows.getD (min i 44) 0) 6 * W (Fin 4) i ≤ D *
    W (Fin 4) (i-2) := by
  have := gapRows_valid i 0 2 (by omega) h (by omega) (by omega)
  simpa using this

theorem oneRow_le : ∀ i < 45, oneRow.getD i 0 ≤ 400000000 := by decide +kernel

/-- Some letter can follow a long word `S`; `Y` holds such letters. -/
theorem covers_live {S : List (Fin 4)} (hl : 10 ≤ S.length) (hS : Good S) (h0 : 0 ∉ S)
    (hc : ∀ y, y ≠ 0 → y ∈ S)
    (x : List (Fin 4)) (Y : Finset (Fin 4)) (hY : ∀ y ∈ Y, y ≠ 0 ∧ Good (S ++ [y])) {f : ℝ} {j : ℕ}
      (hj : S.length ≤ j)
    {r : ℕ} (hr : r ≤ 400000000)
    (hrY : D * r ≤ if 2 ≤ min (j - S.length) 44 then
      Y.card * (fld (gapRows.getD (min (j - S.length) 44) 0) 6 * nineGap) else 0)
    (hf : f * D ≤ r * W (Fin 4) (j - S.length)) (y : Fin 4) : Covers S x f j y := by
  have z : Covers S x f j 0 := by
    split at hrY
    · rename_i h2
      have h3 := gap_live hl h0 x Y hY (j := j) (by omega)
      refine covers_nat hf (le_trans (Nat.add_le_add_left ?_ _) h3)
      have h4 := field_six (j - S.length) (by omega)
      refine Nat.le_of_mul_le_mul_left ?_ D_pos
      calc _ = D * r * W (Fin 4) (j - S.length) := by ring
        _ ≤ Y.card * (fld (gapRows.getD (min (j - S.length) 44) 0) 6 * nineGap) *
          W (Fin 4) (j - S.length) :=
          Nat.mul_le_mul_right _ hrY
        _ = Y.card * nineGap * (fld (gapRows.getD (min (j - S.length) 44) 0) 6 *
          W (Fin 4) (j - S.length)) := by ring
        _ ≤ Y.card * nineGap * (D * W (Fin 4) (j - S.length - 2)) := Nat.mul_le_mul_left _ h4
        _ = _ := by ring
    · have hr0 : r = 0 := by
        rcases Nat.eq_zero_or_pos r with h | h
        · exact h
        · have := Nat.mul_pos D_pos h; omega
      rw [hr0, Nat.cast_zero, zero_mul] at hf
      have hD : (0:ℝ) < D := by exact_mod_cast D_pos
      exact covers_short hS h0 (by by_contra hc; push Not at hc; have := mul_pos hc hD; linarith) j
        0
  by_cases hy : y = 0
  · rw [hy]; exact z
  by_cases hg : Good (S ++ [y])
  · refine covers_nat hf (le_trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ (hist S x y j)) _)
      ?_)
    exact old_long hl hS h0 (hc y hy) hg hj hr
  · exact covers_bad z hg

/-- No letter can follow `S`, and the history repeats an end of `S`. -/
theorem covers_repeat {C Z : List (Fin 4)} (hL : 11 ≤ (C ++ Z).length) (h0 : 0 ∉ C ++ Z)
    (hS : Good (C ++ Z))
    (hZ : 1 ≤ Z.length) (hZ3 : Z.length ≤ 3) (hD : ∀ y, y ≠ 0 → ¬ Good (C ++ Z ++ [y]))
      (x : List (Fin 4)) {f : ℝ}
    {j : ℕ} (hj : (C ++ Z).length ≤ j)
    (hf : f * D ≤ deadAllRow.getD (min (j - (C ++ Z).length) 44) 0 *
      W (Fin 4) (j - (C ++ Z).length)) (y : Fin 4) :
    Covers (C ++ Z) (x ++ Z) f j y := by
  have h1 := gap_repeat hL h0 hS hZ hZ3 x hj
  have h2 := deadAll_fee (min (j - (C ++ Z).length) 44) (by omega)
  have z : Covers (C ++ Z) (x ++ Z) f j 0 :=
    covers_nat hf (le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ h2) _) h1)
  by_cases hy : y = 0
  · rw [hy]; exact z
  · exact covers_bad z (hD y hy)

theorem covers_dead {S : List (Fin 4)} (hL : 11 ≤ S.length) (h0 : 0 ∉ S) (hS : Good S)
    (hD : ∀ y, y ≠ 0 → ¬ Good (S ++ [y])) (x : List (Fin 4)) {f : ℝ} {j : ℕ} (hj : S.length ≤ j)
    (hf : f * D ≤ deadRow.getD (min (j - S.length) 44) 0 * W (Fin 4) (j - S.length)) (y : Fin 4) :
      Covers S x f j y := by
  have z : Covers S x f j 0 := covers_nat hf (gap_dead longValid gapRows_valid hL h0 hS x hj)
  by_cases hy : y = 0
  · rw [hy]; exact z
  · exact covers_bad z (hD y hy)

end LargeLists.Check.Data
