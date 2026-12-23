module

public import FourLists.ExchangeStep
public import FourLists.FeeBound
public import FourLists.FeeData.RowsOk
public import FourLists.FeeData.SplitOk

/-!
# The fees as numbers

The bounds of `FeeBound.lean` are evaluated with the tables: for an edge after a word with the last
block `S`, the fee is at most `row i / D * W i`, where `i = j - |S|` and `j` letters follow the
edge. The rows are in `FeeData/Rows.lean`; the kernel has checked them with the programs of
`CheckFee.lean`.
-/

@[expose] public section

namespace LargeLists.Check

open LargeLists Finset Data
open scoped Classical

/-- What is used from the tables. -/
structure FeeInput : Prop where
  upper : UpperValid D upper top
  wide : ∀ i n, n ≤ i → n ≤ 34 →
    W (Fin 4) (i-n) * D ≤ fld (wide.getD (min i 44) (0, 0)).1 n * W (Fin 4) i
  pow : ∀ k, ∀ i ≤ k, (W (Fin 4) (k-i) : ℝ) ≤ ((B:ℝ)/D)^i * W (Fin 4) k
  first : ∀ j ≤ 10, firstW.getD j 0 = W (Fin 4) j

/-! ## The programs -/

theorem ble_false {m n : ℕ} (h : Nat.ble m n = false) : n < m := by
  by_contra hc
  rw [show Nat.ble m n = true from Nat.ble_eq_true_of_le (by omega)] at h; cases h

theorem sumT_eq (R i : ℕ) : ∀ (l : List (ℕ × ℕ × ℕ)) (s : ℕ), sumT R i l s =
    s + (l.map fun t => if t.2.1 ≤ i then t.1 * (fld R t.2.1 * fldc t.2.2 (i - t.2.1)) else 0).sum
  | [], s => by simp [sumT]
  | (c, e, row) :: l, s => by
    unfold sumT
    split
    · rename_i h
      have h := ble_false h
      rw [sumT_eq R i l]; simp [show ¬ e ≤ i by omega]
    · rename_i h
      have h := Nat.le_of_ble_eq_true h
      rw [force_eq, sumT_eq R i l]
      have fin : ∀ z, z = fldc row (i-e) → Nat.add s (Nat.mul c (Nat.mul (fld R e) z)) +
          (l.map fun t =>
            if t.2.1 ≤ i then t.1 * (fld R t.2.1 * fldc t.2.2 (i - t.2.1)) else 0).sum =
          s + (((c, e, row) :: l).map fun t =>
            if t.2.1 ≤ i then t.1 * (fld R t.2.1 * fldc t.2.2 (i - t.2.1)) else 0).sum := by
        rintro z rfl
        simp only [List.map_cons, List.sum_cons, h, if_true]
        show s + c * (fld R e * _) + _ = _; ring
      cases hb : Nat.ble (Nat.sub i e) 10 with
      | true =>
        have h2 : i - e ≤ 10 := Nat.le_of_ble_eq_true hb
        exact fin _ (by unfold fldc; rw [min_eq_left h2]; rfl)
      | false =>
        have h2 : 10 < i - e := ble_false hb
        exact fin _ (by unfold fldc; rw [min_eq_right (by omega)])

theorem belowFrom_spec {rest : ℕ} {ts : List (ℕ × ℕ × ℕ)} : ∀ (Rs : List (ℕ × ℕ))
    (ls : List ℕ) (i : ℕ),
    belowFrom rest ts i Rs ls = true → ∀ κ < Rs.length,
      sumT (Rs.getD κ (0, 0)).1 (i+κ) ts (if 22 ≤ i+κ then rest else 0) ≤ 64 * D * ls.getD κ 0
  | [], _, _, _, κ, hκ => by simp at hκ
  | _ :: _, [], _, h, _, _ => by simp [belowFrom] at h
  | R :: Rs, l :: ls, i, h, κ, hκ => by
    unfold belowFrom at h
    split at h
    · rename_i h1
      cases κ with
      | zero =>
        have h1 := Nat.le_of_ble_eq_true h1
        cases hb : Nat.ble 22 i with
        | true =>
          rw [hb] at h1
          simpa [Nat.le_of_ble_eq_true hb] using h1
        | false =>
          rw [hb] at h1
          simpa [not_le.mpr (ble_false hb)] using h1
      | succ κ =>
        have := belowFrom_spec Rs ls (i+1) h κ (by simpa using hκ)
        rw [show i + 1 + κ = i + (κ + 1) by omega] at this
        simpa using this
    · cases h

/-! ## Costs -/

/-- A term at an edge after a word with a block of `n` letters, `j` letters before the end. -/
noncomputable def termVal (j n : ℕ) (t : ℕ × ℕ × ℕ) : ℝ :=
  if n + t.2.1 ≤ j then
    (t.1 * (fld (wide.getD (min (j-n) 44) (0, 0)).1 t.2.1 * fldc t.2.2 (j - n - t.2.1)) : ℕ) *
      W (Fin 4) (j-n)
  else 0

noncomputable def vals (j n : ℕ) (ts : List (ℕ × ℕ × ℕ)) : ℝ := (ts.map (termVal j n)).sum

noncomputable def restAt (j n rest : ℕ) : ℝ := if n + 22 ≤ j then rest * W (Fin 4) (j-n) else 0

/-- The bound `x` for a fee fits into the row. -/
def Fits (j n : ℕ) (x : ℝ) (row : List ℕ) : Prop :=
  (n ≤ j → x * D ≤ row.getD (min (j-n) 44) 0 * W (Fin 4) (j-n)) ∧ (j < n → x ≤ 0)

theorem fits_nonpos {j n : ℕ} {x : ℝ} {row : List ℕ} (h : x ≤ 0) : Fits j n x row :=
  ⟨fun _ => (mul_nonpos_of_nonpos_of_nonneg h (Nat.cast_nonneg _)).trans (by positivity),
    fun _ => h⟩

theorem termVal_nonneg (j n : ℕ) (t : ℕ × ℕ × ℕ) : 0 ≤ termVal j n t := by
  unfold termVal; split <;> positivity

theorem termVal_mul (j n c e row : ℕ) : termVal j n (c, e, row) = c * termVal j n (1, e, row) := by
  unfold termVal
  simp only
  split
  · push_cast; ring
  · ring

theorem fits_of_sums {rest : ℕ} {ts : List (ℕ × ℕ × ℕ)} {row : List ℕ}
    (h : ∀ κ < 45, sumT (wide.getD κ (0, 0)).1 κ ts (if 22 ≤ κ then rest else 0) ≤
      64 * D * row.getD κ 0)
    (hts : ∀ t ∈ ts, t.2.1 ≤ 34) {j n : ℕ} {x : ℝ}
    (hx : x * (64 * (D * D)) ≤ vals j n ts + restAt j n rest) : Fits j n x row := by
  have hD : (0:ℝ) < D := by norm_num [D]
  constructor
  · intro hn
    set i := j - n with hi
    have h1 := h (min i 44) (by omega)
    rw [sumT_eq] at h1
    have h2 : vals j n ts + restAt j n rest =
      ((if 22 ≤ min i 44 then rest else 0) + (ts.map fun t =>
        if t.2.1 ≤ min i 44 then t.1 * (fld (wide.getD (min i 44) (0, 0)).1 t.2.1 *
          fldc t.2.2 (min i 44 - t.2.1)) else 0).sum : ℕ) * W (Fin 4) i := by
      have e1 : restAt j n rest = ((if 22 ≤ min i 44 then rest else 0 : ℕ) : ℝ) * W (Fin 4) i := by
        unfold restAt
        by_cases c : n + 22 ≤ j
        · rw [if_pos c, if_pos (by omega)]
        · rw [if_neg c, if_neg (by omega)]; simp
      have e2 : ∀ l : List (ℕ × ℕ × ℕ), (∀ t ∈ l, t.2.1 ≤ 34) → vals j n l = ((l.map fun t =>
          if t.2.1 ≤ min i 44 then t.1 * (fld (wide.getD (min i 44) (0, 0)).1 t.2.1 *
            fldc t.2.2 (min i 44 - t.2.1)) else 0).sum : ℕ) * W (Fin 4) i := by
        intro l
        induction l with
        | nil => intro _; simp [vals]
        | cons t l ih =>
          intro hl
          have h3 := hl t (by simp)
          have h4 := ih fun t ht => hl t (by simp [ht])
          unfold vals at h4 ⊢
          rw [List.map_cons, List.sum_cons, h4, List.map_cons, List.sum_cons]
          push_cast
          rw [add_mul]
          congr 1
          unfold termVal
          by_cases c : n + t.2.1 ≤ j
          · have h5 : fldc t.2.2 (j - n - t.2.1) = fldc t.2.2 (min i 44 - t.2.1) := by
              unfold fldc; congr 1; omega
            rw [if_pos c, if_pos (by omega), h5]
            push_cast; rfl
          · rw [if_neg c, if_neg (by omega)]; simp
      rw [e1, e2 ts hts]
      push_cast; ring
    rw [h2] at hx
    have h3 : (((if 22 ≤ min i 44 then rest else 0) + (ts.map fun t =>
        if t.2.1 ≤ min i 44 then t.1 * (fld (wide.getD (min i 44) (0, 0)).1 t.2.1 *
          fldc t.2.2 (min i 44 - t.2.1)) else 0).sum : ℕ) : ℝ) ≤
        64 * D * row.getD (min i 44) 0 := by
      exact_mod_cast h1
    have h4 := hx.trans (mul_le_mul_of_nonneg_right h3 (Nat.cast_nonneg (W (Fin 4) i)))
    have h5 : (64 * (D:ℝ)) * (x * D) ≤ (64 * D) * (row.getD (min i 44) 0 * W (Fin 4) i) := by
      linarith
    exact le_of_mul_le_mul_left h5 (by positivity)
  · intro hn
    have h1 : vals j n ts = 0 := by
      unfold vals
      apply List.sum_eq_zero
      intro y hy
      obtain ⟨t, -, rfl⟩ := List.mem_map.mp hy
      unfold termVal; rw [if_neg (by omega)]
    rw [h1, restAt, if_neg (by omega), add_zero] at hx
    by_contra hc
    have := mul_pos (not_le.mp hc) (show (0:ℝ) < 64 * (D * D) by positivity)
    linarith

theorem fits_of_below {rest : ℕ} {ts : List (ℕ × ℕ × ℕ)} {row : List ℕ}
    (h : below rest ts row = true)
    (hts : ∀ t ∈ ts, t.2.1 ≤ 34) {j n : ℕ} {x : ℝ}
    (hx : x * (64 * (D * D)) ≤ vals j n ts + restAt j n rest) : Fits j n x row :=
  fits_of_sums (fun κ hκ => by
    have := belowFrom_spec _ _ 0 h κ (by rw [wide_length]; exact hκ)
    rwa [Nat.zero_add] at this) hts hx

theorem rowAny_eq (s : List (Fin 4)) : rowAny upper top s.length (enc s) =
    rowW (s.map Fin.val) := by
  unfold rowAny rowW
  show look _ _ _ _ = look ((code s).take 7) _ _ _
  congr 1
  cases h : Nat.ble s.length 7 with
  | true =>
    have h := Nat.le_of_ble_eq_true h
    simp only
    rw [lets_enc _ _ le_rfl, List.take_of_length_le (by rw [code_length]),
      List.take_of_length_le (by rw [code_length]; exact h)]
  | false =>
    have h := ble_false h
    simp only
    rw [lets_enc _ _ (by omega)]

section Cost
variable {α : Type} (I : FeeInput)
include I

/-- From a bound at the end to a term. -/
theorem termVal_of_count {j n e k row : ℕ} {y : ℝ} (hj : n + e ≤ j) (he : e ≤ 34)
    (hk : k = j - n - e)
    (hy : y * D ≤ fldc row k * W (Fin 4) k) : y * (D * D) ≤ termVal j n (1, e, row) := by
  subst hk
  have h1 := I.wide (j-n) e (by omega) he
  have h1 : (W (Fin 4) (j-n-e) : ℝ) * D ≤ fld (wide.getD (min (j-n) 44) (0, 0)).1 e *
      W (Fin 4) (j-n) := by
    exact_mod_cast h1
  have hD : (0:ℝ) ≤ D := Nat.cast_nonneg _
  unfold termVal
  rw [if_pos hj]
  push_cast
  calc y * (D * D) = y * D * D := by ring
    _ ≤ fldc row (j-n-e) * W (Fin 4) (j-n-e) * D := mul_le_mul_of_nonneg_right hy hD
    _ = fldc row (j-n-e) * (W (Fin 4) (j-n-e) * D) := by ring
    _ ≤ fldc row (j-n-e) * (fld (wide.getD (min (j-n) 44) (0, 0)).1 e * W (Fin 4) (j-n)) :=
        mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
    _ = _ := by ring

/-- The cost of a word with given names. -/
theorem cost_exact {x : List α} (hx : x ≠ []) {f : α → ℕ} (hf : ∀ a ∈ x, ∀ b ∈ x, f a = f b → a = b)
    (h3 : ∀ a ∈ x, f a ≤ 3) (j n : ℕ) {e : ℕ} (he : e ≤ 34) :
    costAt (Fin 4) j (n+e) x * (D * D) ≤ termVal j n (1, e, rowW (x.map f)) := by
  unfold costAt
  split
  swap
  · rw [zero_mul]; exact termVal_nonneg _ _ _
  rename_i hj
  apply termVal_of_count I hj he (k := j - (n+e)) (by omega)
  set g : α → Fin 4 := fun a => Fin.ofNat 4 (f a) with hg
  have hgv : ∀ a ∈ x, (g a).val = f a := fun a ha => Nat.mod_eq_of_lt (by have := h3 a ha; omega)
  have hgi : ∀ a ∈ x, ∀ b ∈ x, g a = g b → a = b := fun a ha b hb h =>
    hf a ha b hb (by rw [← hgv a ha, ← hgv b hb, h])
  have hc : x.toFinset.card ≤ Fintype.card (Fin 4) := by
    rw [← card_univ]
    exact card_le_card_of_injOn g (fun _ _ => mem_coe.mpr (mem_univ _)) fun a ha b hb h =>
      hgi a (List.mem_toFinset.mp (mem_coe.mp ha)) b (List.mem_toFinset.mp (mem_coe.mp hb)) h
  rw [Pot_eq (suf_self hc) hgi]
  have e1 : (x.map g).map Fin.val = x.map f := by
    rw [List.map_map]; exact List.map_congr_left hgv
  by_cases h : Good (x.map g)
  · have := I.upper (x.map g) (by simpa using hx) h (j-(n+e))
    rw [rowAny_eq, e1] at this
    exact_mod_cast this
  · rw [F_bad h]; simp only [Nat.cast_zero, zero_mul]; positivity

theorem W_mono_succ (k : ℕ) : W (Fin 4) k ≤ W (Fin 4) (k+1) := by
  have h := I.pow (k+1) 1 (by omega)
  rw [Nat.add_sub_cancel, pow_one] at h
  have : (W (Fin 4) k : ℝ) ≤ W (Fin 4) (k+1) := h.trans
    (mul_le_of_le_one_left (Nat.cast_nonneg _) (by norm_num [B, D]))
  exact_mod_cast this

theorem row3_le {k l : ℕ} (h : k ≤ l) :
    fldc row3 k * W (Fin 4) k ≤ fldc row3 l * W (Fin 4) l := by
  induction l, h using Nat.le_induction with
  | base => exact le_rfl
  | succ l _ ih =>
    refine ih.trans ?_
    unfold fldc
    rcases Nat.lt_or_ge l 10 with h | h
    · have := row3_mono l h
      rw [I.first l (by omega), I.first (l+1) (by omega)] at this
      rwa [min_eq_left (by omega), min_eq_left (by omega)]
    · rw [min_eq_right h, min_eq_right (by omega)]
      exact Nat.mul_le_mul_left _ (W_mono_succ I l)

/-- The cost of any word whose last three letters contain no square. -/
theorem cost_end {x : List α} {a b c : α} (hs : [a, b, c] <:+ x) (hab : a ≠ b)
    (hbc : b ≠ c) (j n : ℕ)
    {e e' : ℕ} (h : n + e ≤ e') (he : e ≤ 34) :
    costAt (Fin 4) j e' x * (D * D) ≤ termVal j n (1, e, row3) := by
  unfold costAt
  split
  swap
  · rw [zero_mul]; exact termVal_nonneg _ _ _
  rename_i hj
  apply termVal_of_count I (by omega) he rfl
  have h1 := row3_le I (show j - e' ≤ j - n - e by omega)
  have h1 : (fldc row3 (j-e') : ℝ) * W (Fin 4) (j-e') ≤ fldc row3 (j-n-e) * W (Fin 4) (j-n-e) := by
    exact_mod_cast h1
  refine le_trans ?_ h1
  have hg3 : Good [a, b, c] := by
    rintro x u y hu h
    have hl := congrArg List.length h
    rcases u with _ | ⟨p, _ | ⟨q, u⟩⟩
    · exact hu rfl
    · rcases x with _ | ⟨x1, _ | ⟨x2, x⟩⟩
      · simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
        exact hab (h.1.trans h.2.1.symm)
      · simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
        exact hbc (h.2.1.trans h.2.2.1.symm)
      · simp at hl; omega
    · simp at hl; omega
  have hc : ([a, b, c] : List α).toFinset.card ≤ Fintype.card (Fin 4) :=
    (List.toFinset_card_le _).trans (by simp)
  obtain ⟨g, hgi⟩ := exists_naming (β := Fin 4) _ hc
  have h2 := Pot_suffix (β := Fin 4) hs (j-e')
  rw [Pot_eq (w := [a, b, c]) (suf_self hc) hgi] at h2
  have h3 := I.upper ([a, b, c].map g) (by simp) ((good_map hgi).mpr hg3) (j-e')
  rw [rowAny_eq] at h3
  have h4 := (((row3_ok (g a).val (g a).isLt (g b).val (g b).isLt (g c).val (g c).isLt).resolve_left
    fun h => hab (hgi a (by simp) b (by simp) (Fin.ext h))).resolve_left
    fun h => hbc (hgi b (by simp) c (by simp) (Fin.ext h))) (min (j-e') 10) (by omega)
  have h5 : Pot (Fin 4) (j-e') x * D ≤ fldc row3 (j-e') * W (Fin 4) (j-e') :=
    (Nat.mul_le_mul_right _ h2).trans (h3.trans (Nat.mul_le_mul_right _ h4))
  exact_mod_cast h5

/-- The cost of any square-free word with at least three letters. -/
theorem cost_long {x : List α} (hg : Good x) (hl : 3 ≤ x.length) (j n : ℕ) {e e' : ℕ}
    (h : n + e ≤ e')
    (he : e ≤ 34) : costAt (Fin 4) j e' x * (D * D) ≤ termVal j n (1, e, row3) := by
  obtain ⟨p, a, b, c, rfl⟩ : ∃ p a b c, x = p ++ [a, b, c] := by
    have h2 : (x.drop (x.length - 3)).length = 3 := by rw [List.length_drop]; omega
    match hd : x.drop (x.length - 3), h2 with
    | [a, b, c], _ => exact ⟨x.take (x.length - 3), a, b, c, by rw [← hd, List.take_append_drop]⟩
  have hg3 : Good [a, b, c] := hg.right
  refine cost_end I (List.suffix_append _ _) ?_ ?_ j n h he
  · rintro rfl; exact hg3 [] [a] [c] (by simp) (by simp)
  · rintro rfl; exact hg3 [a] [b] [] (by simp) (by simp)

omit I in
theorem cost_bad {x : List α} (hc : x.toFinset.card ≤ 4) (hg : ¬ Good x) (j e : ℕ) :
    costAt (Fin 4) j e x = 0 := by
  unfold costAt
  split
  · rw [Pot_bad (by rw [suf_self (by simpa using hc)]; exact hg)]; simp
  · rfl

/-! ## Kept -/

omit I in
theorem weights_sum {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) (N : ℕ) :
    ∑ k ∈ range N, ((k:ℝ) + 21) * x^k ≤ 20/(1-x) + 1/(1-x)^2 := by
  have h2 : (0:ℝ) < 1 - x := by linarith
  have key : ∑ k ∈ range N, ((k:ℝ) + 21) * x^k + x^N * ((N + 20)/(1-x) + 1/(1-x)^2) =
      20/(1-x) + 1/(1-x)^2 := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [sum_range_succ, ← ih]
      push_cast
      field_simp
      ring
  have : 0 ≤ x^N * ((N + 20)/(1-x) + 1/(1-x)^2) := by positivity
  linarith

theorem keep_vals {S : List α} {z : α} {j ρ row : ℕ} (hρ : ρ ≤ 20)
    (h : ∀ m < 20, costAt (Fin 4) j (S.length + (m + 2)) (S ++ [z]) * (D * D) ≤
      termVal j S.length (1, m+2, row)) :
    LargeLists.keep (Fin 4) j ρ S z * (64 * (D * D)) ≤
      vals j S.length (keepTerms ρ row) + restAt j S.length keepRest := by
  set n := S.length with hn
  set g : ℕ → ℝ := fun m => ((m:ℝ) + 1) * costAt (Fin 4) j (n + 2 + m) (S ++ [z]) with hg
  have g0 : ∀ m, 0 ≤ g m := fun m => mul_nonneg (by positivity) (costAt_nonneg _ _ _)
  have h1 : LargeLists.keep (Fin 4) j ρ S z ≤ ∑ k ∈ range (20-ρ), g (ρ+k) +
      ∑ k ∈ range (j+1-20), g (20+k) := by
    rw [← sum_Ico_eq_sum_range, ← sum_Ico_eq_sum_range]
    rw [← sum_union (disjoint_left.mpr fun a ha hb => by
      have := mem_Ico.mp ha; have := mem_Ico.mp hb; omega)]
    unfold LargeLists.keep
    apply sum_le_sum_of_subset_of_nonneg
    · intro m hm
      obtain ⟨a1, a2⟩ := mem_filter.mp hm
      have := mem_range.mp a1
      rw [mem_union, mem_Ico, mem_Ico]; omega
    · intro m _ _; exact g0 m
  have h2 : (∑ k ∈ range (20-ρ), g (ρ+k)) * (64 * (D * D)) ≤ vals j n (keepTerms ρ row) := by
    have e : vals j n (keepTerms ρ row) =
        ∑ k ∈ range (20-ρ), termVal j n (64 * (k + ρ + 1), k + ρ + 2, row) := by
      unfold vals keepTerms
      rw [List.map_map, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
      rfl
    rw [e, sum_mul]
    apply sum_le_sum
    intro k hk
    have := mem_range.mp hk
    have h3 := h (k+ρ) (by omega)
    rw [termVal_mul, hg]
    simp only
    rw [show n + 2 + (ρ + k) = n + (k + ρ + 2) by omega]
    push_cast
    calc
      _ = (64 * ((k:ℝ) + ρ + 1)) * (costAt (Fin 4) j (n + (k+ρ+2)) (S ++ [z]) * (D * D)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by positivity)
  have h3 : (∑ k ∈ range (j+1-20), g (20+k)) * (64 * (D * D)) ≤ restAt j n keepRest := by
    by_cases hc : n + 22 ≤ j
    swap
    · rw [sum_eq_zero, zero_mul, restAt, if_neg hc]
      intro k _
      simp only [hg]
      unfold costAt; rw [if_neg (by omega), mul_zero]
    set x : ℝ := (B:ℝ)/D with hx
    have x0 : 0 ≤ x := by positivity
    have x1 : x < 1 := by norm_num [hx, B, D]
    have h4 : ∑ k ∈ range (j+1-20), g (20+k) ≤
        (∑ k ∈ range (j+1-20), ((k:ℝ) + 21) * x^k) * (x^22 * W (Fin 4) (j-n)) := by
      rw [sum_mul]
      apply sum_le_sum
      intro k _
      have h5 : costAt (Fin 4) j (n + 2 + (20 + k)) (S ++ [z]) ≤ x^(22+k) * W (Fin 4) (j-n) := by
        unfold costAt
        split
        · have h6 := Pot_le_W (β := Fin 4) (by simp) (w := S ++ [z]) (by simp) (j - (n+2+(20+k)))
          have h7 := I.pow (j-n) (22+k) (by omega)
          rw [show j - n - (22+k) = j - (n+2+(20+k)) by omega] at h7
          exact le_trans (by exact_mod_cast h6) h7
        · positivity
      simp only [hg]
      push_cast
      calc
        _ ≤ (20 + (k:ℝ) + 1) * (x^(22+k) * W (Fin 4) (j-n)) :=
          mul_le_mul_of_nonneg_left h5 (by positivity)
        _ = _ := by rw [pow_add]; ring
    have h5 := h4.trans (mul_le_mul_of_nonneg_right (weights_sum x0 x1 _) (by positivity))
    have h6 := mul_le_mul_of_nonneg_right h5 (show (0:ℝ) ≤ 64 * (D * D) by positivity)
    refine h6.trans ?_
    unfold restAt
    rw [if_pos hc]
    have h7 : (20/(1-x) + 1/(1-x)^2) * x^22 * (64 * (D * D)) ≤ keepRest := by
      norm_num [hx, B, D, keepRest]
    calc _ = (20/(1-x) + 1/(1-x)^2) * x^22 * (64 * (D * D)) * W (Fin 4) (j-n) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h7 (Nat.cast_nonneg _)
  have h4 := mul_le_mul_of_nonneg_right h1 (show (0:ℝ) ≤ 64 * (D * D) by positivity)
  rw [add_mul] at h4
  linarith

end Cost

/-! ## Names -/

section Names
variable {α : Type}

theorem idx_map {f g : α → ℕ} {x : α} : ∀ (s : List α), (∀ a ∈ s, (f a = f x ↔ a = x)) →
    (∀ a ∈ s, (g a = g x ↔ a = x)) → idx (f x) (s.map f) = idx (g x) (s.map g) ∧
      ∃ s' : List α, add (f x) (s.map f) = s'.map f ∧ add (g x) (s.map g) = s'.map g ∧
        ∀ a ∈ s', a = x ∨ a ∈ s
  | [], _, _ => ⟨rfl, [x], rfl, rfl, by simp⟩
  | a :: s, hf, hg => by
    obtain ⟨h1, s', h2, h3, h4⟩ := idx_map s (fun a ha => hf a (by simp [ha]))
      (fun a ha => hg a (by simp [ha]))
    by_cases h : a = x
    · subst h
      simp only [List.map_cons, idx, add, Nat.beq_refl]
      exact ⟨trivial, a :: s, rfl, rfl, fun b hb => Or.inr hb⟩
    · have f1 : Nat.beq (f a) (f x) = false := by
        rw [← Bool.not_eq_true]; exact fun hc => h ((hf a (by simp)).mp (Nat.eq_of_beq_eq_true hc))
      have g1 : Nat.beq (g a) (g x) = false := by
        rw [← Bool.not_eq_true]; exact fun hc => h ((hg a (by simp)).mp (Nat.eq_of_beq_eq_true hc))
      simp only [List.map_cons, idx, add, f1, g1]
      refine ⟨by rw [h1], a :: s', by rw [h2, List.map_cons], by rw [h3, List.map_cons], ?_⟩
      intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · simp
      · rcases h4 b hb with h | h
        · exact Or.inl h
        · simp [h]

theorem names_map {f g : α → ℕ} {K : List α} (hf : ∀ a ∈ K, ∀ b ∈ K, f a = f b → a = b)
    (hg : ∀ a ∈ K, ∀ b ∈ K, g a = g b → a = b) : ∀ (l s : List α), (∀ a ∈ l, a ∈ K) →
      (∀ a ∈ s, a ∈ K) →
      names (l.map f) (s.map f) = names (l.map g) (s.map g)
  | [], _, _, _ => rfl
  | x :: l, s, hl, hs => by
    have hx := hl x (by simp)
    obtain ⟨h1, s', h2, h3, h4⟩ := idx_map (f := f) (g := g) (x := x) s
      (fun a ha => ⟨hf a (hs a ha) x hx, fun h => by rw [h]⟩)
      (fun a ha => ⟨hg a (hs a ha) x hx, fun h => by rw [h]⟩)
    simp only [List.map_cons, names]
    rw [h1, h2, h3, names_map hf hg l s' (fun a ha => hl a (by simp [ha])) fun a ha => ?_]
    rcases h4 a ha with rfl | h
    · exact hx
    · exact hs a h

theorem suf_map {γ : Type} {e : α → γ} (m : ℕ) : ∀ l : List α,
    (∀ a ∈ l, ∀ b ∈ l, e a = e b → a = b) →
    suf m (l.map e) = (suf m l).map e
  | [], _ => rfl
  | a :: l, h => by
    have hc : ((a :: l).map e).toFinset.card = (a :: l).toFinset.card := by
      have : ((a :: l).map e).toFinset = (a :: l).toFinset.image e := by ext x; simp
      rw [this]
      exact card_image_of_injOn fun x hx y hy hxy =>
        h x (List.mem_toFinset.mp (mem_coe.mp hx)) y (List.mem_toFinset.mp (mem_coe.mp hy)) hxy
    rw [List.map_cons] at hc ⊢
    unfold suf
    rw [hc]
    split
    · rfl
    · exact suf_map m l fun x hx y hy => h x (by simp [hx]) y (by simp [hy])

theorem letters_spec (l : List ℕ) : (letters l).Nodup ∧ ∀ y, y ∈ letters l ↔ y ∈ l := by
  induction l with
  | nil => simp [letters]
  | cons a l ih =>
    obtain ⟨h1, h2, h3, h4⟩ := add_spec a (letters l) ih.1
    refine ⟨h1, fun y => ?_⟩
    rw [List.mem_cons, ← ih.2 y]
    constructor
    · exact h4 y
    · rintro (rfl | h)
      · exact List.mem_of_getElem? h3
      · exact h2.subset h

theorem suf3_eq : ∀ l : List ℕ, suf3 l = suf 3 l
  | [] => rfl
  | a :: l => by
    unfold suf3 suf
    rw [suf3_eq l]
    obtain ⟨h1, h2⟩ := letters_spec (a :: l)
    have : ∀ I : DecidableEq ℕ, (@List.toFinset ℕ I (a :: l)).card = (letters (a :: l)).length := by
      intro I
      rw [← @List.toFinset_card_of_nodup ℕ I _ h1]
      congr 1
      ext y; rw [List.mem_toFinset, List.mem_toFinset, h2]
    rw [this]

end Names

/-! ## The rows -/

theorem rowAt_spec {rows : List (List ℕ × List ℕ)} {S : List ℕ} (h : S ∈ rows.map Prod.fst)
    (i : ℕ) :
    ∃ row, (S, row) ∈ rows ∧ rowAt rows S i = row.getD (min i 44) 0 := by
  unfold rowAt
  split
  · rename_i h1
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
    have := List.find?_eq_none.mp h1 x hx
    simp at this
  · rename_i x h1
    have h2 := List.find?_some h1
    simp only [beq_iff_eq] at h2
    exact ⟨x.2, by rw [← h2]; exact List.mem_of_find?_eq_some h1, rfl⟩

theorem keys_letters : ∀ S ∈ keptRows.map Prod.fst, ∀ a ∈ S, 1 ≤ a ∧ a ≤ 3 := by decide +kernel

theorem keys_shape : ∀ S ∈ keptRows.map Prod.fst, S.length ≤ 8 ∧ S.getD 0 0 ≠ S.getD 1 0 := by
  decide +kernel

theorem keys_eq : recvRows.map Prod.fst = keptRows.map Prod.fst := by decide +kernel

theorem seven_dead {α : Type} {S : List α} (h : Seven S) : Dead S := by
  obtain ⟨a, b, c, rfl⟩ := h
  intro y hy hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
  have h1 : y = a ∨ y = b ∨ y = c := by tauto
  rcases h1 with rfl | rfl | rfl
  · exact hg [y, b, y, c, y, b] [y] [] (by simp) (by simp)
  · exact hg [a, y, a, c] [a, y] [] (by simp) (by simp)
  · exact hg [] [a, b, a, y] [] (by simp) (by simp)

section Rows
variable {α : Type} [Nonempty α] (I : FeeInput) {choices : List α → Finset α} {n : ℕ}
include I

omit [Nonempty α] in
/-- The names of `S` and 0 for `z`. -/
theorem cost_named {S : List α} {z : α} {e : α → ℕ} (hz : z ∉ S)
    (he : ∀ a ∈ S, ∀ b ∈ S, e a = e b → a = b)
    (h3 : ∀ a ∈ S, 1 ≤ e a ∧ e a ≤ 3) (j : ℕ) {k : ℕ} (hk : k ≤ 34) :
    costAt (Fin 4) j (S.length + k) (S ++ [z]) * (D * D) ≤
      termVal j S.length (1, k, rowW (S.map e ++ [0])) := by
  set f : α → ℕ := fun a => if a = z then 0 else e a with hf
  have hfz : f z = 0 := by simp [hf]
  have hfS : ∀ a ∈ S, f a = e a := fun a ha => if_neg (c := a = z) fun h => hz (by rwa [← h])
  have h1 : (S ++ [z]).map f = S.map e ++ [0] := by
    rw [List.map_append, List.map_singleton, hfz, List.map_congr_left hfS]
  rw [← h1]
  apply cost_exact I (by simp) _ _ _ _ hk
  · intro a ha b hb hab
    simp only [List.mem_append, List.mem_singleton] at ha hb
    rcases ha with ha | rfl <;> rcases hb with hb | rfl
    · rw [hfS a ha, hfS b hb] at hab; exact he a ha b hb hab
    · rw [hfS a ha, hfz] at hab; have := h3 a ha; omega
    · rw [hfS b hb, hfz] at hab; have := h3 b hb; omega
    · rfl
  · intro a ha
    simp only [List.mem_append, List.mem_singleton] at ha
    rcases ha with ha | rfl
    · rw [hfS a ha]; exact (h3 a ha).2
    · rw [hfz]; omega

omit I [Nonempty α] in
theorem keepTerms_le {ρ row : ℕ} : ∀ t ∈ keepTerms ρ row, t.2.1 ≤ 34 := by
  intro t ht
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp ht
  have := List.mem_range.mp hk
  simp only; omega

/-- What an edge keeps after a word with 3 to 8 letters that is not dead. -/
theorem kept_fits {u : List α} {z : α} {e : α → ℕ} {row : List ℕ} (hz : z ∉ suf 3 u)
    (hD : ¬ Dead (suf 3 u))
    (he : ∀ a ∈ suf 3 u, ∀ b ∈ suf 3 u, e a = e b → a = b)
    (hr : ((suf 3 u).map e, row) ∈ keptRows) :
    Fits (n - (u.length+1)) (suf 3 u).length (kept (Fin 4) choices n (u ++ [z])) row := by
  have hq : Fintype.card (Fin 4) = 4 := Fintype.card_fin 4
  have hl := keys_letters _ (List.mem_map_of_mem (f := Prod.fst) hr)
  have hl : ∀ a ∈ suf 3 u, 1 ≤ e a ∧ e a ≤ 3 := fun a ha => hl _ (List.mem_map_of_mem ha)
  have hc := List.all_eq_true.mp kept_ok _ hr
  simp only [keptOk, force_eq] at hc
  have key : ∀ ρ ≤ 20, _ := fun ρ hρ =>
    keep_vals I (S := suf 3 u) (z := z) (j := n - (u.length+1)) hρ
    (row := rowW ((suf 3 u).map e ++ [0])) fun m hm => cost_named I hz he hl _ (by omega)
  split at hc
  · rename_i hh
    have hH : Half (suf 3 u) := by
      simp only [isHalf, Bool.and_eq_true, beq_iff_eq, List.length_map] at hh
      obtain ⟨h1, h2⟩ := hh
      match hS : suf 3 u, h1 with
      | [a, b, c, d], _ =>
        rw [hS] at h2 he
        have : b = d := he b (by simp) d (by simp) (by simpa using h2)
        exact ⟨a, b, c, by rw [this]⟩
    refine fits_of_below hc ?_ ?_
    · intro t ht
      rcases List.mem_cons.mp ht with rfl | ht
      · norm_num
      · exact keepTerms_le t ht
    · have h1 := kept_half (n := n) (choices := choices) hq (z := z) hH
      have h2 := key 1 (by norm_num)
      have h3 := cost_named I hz he hl (n - (u.length+1)) (k := 2) (by norm_num)
      have h4 : (suf 3 u).length = 4 := by obtain ⟨a, b, c, h⟩ := hH; rw [h]; rfl
      rw [show (suf 3 u).length + 2 = 6 by omega] at h3
      have h5 := mul_le_mul_of_nonneg_right h1 (show (0:ℝ) ≤ 64 * (D * D) by positivity)
      have h6 : ∀ l t, vals (n - (u.length+1)) (suf 3 u).length (t :: l) =
        termVal (n - (u.length+1)) (suf 3 u).length t +
          vals (n - (u.length+1)) (suf 3 u).length l :=
        fun l t => by simp [vals]
      rw [h6, termVal_mul]
      push_cast
      linarith
  · split at hc
    · refine fits_of_below hc keepTerms_le ?_
      exact (mul_le_mul_of_nonneg_right (kept_short hq u z) (by positivity)).trans
        (key 0 (by norm_num))
    · rename_i h4
      have h4 := ble_false h4
      rw [List.length_map] at h4
      refine fits_of_below hc keepTerms_le ?_
      exact (mul_le_mul_of_nonneg_right (kept_live hq (fun h => hD (seven_dead h)) hD h4)
        (by positivity)).trans
        (key 1 (by norm_num))

/-! ### Long words -/

omit [Nonempty α] in
theorem keep_long {S : List α} {z : α} (hg : Good (S ++ [z])) (hl : 2 ≤ S.length)
    (j : ℕ) {ρ : ℕ} (hρ : ρ ≤ 20) :
    LargeLists.keep (Fin 4) j ρ S z * (64 * (D * D)) ≤
      vals j S.length (keepTerms ρ row3) + restAt j S.length keepRest :=
  keep_vals I hρ fun m hm => cost_long I hg (by simp; omega) _ _ le_rfl (by omega)

theorem live_fits {u : List α} {z : α} (hg : Good (suf 3 u ++ [z])) (hD : ¬ Dead (suf 3 u))
    (hl : 5 ≤ (suf 3 u).length) :
    Fits (n - (u.length+1)) (suf 3 u).length (kept (Fin 4) choices n (u ++ [z])) liveRow := by
  have hc := long_ok
  simp only [longOk, Bool.and_eq_true] at hc
  refine fits_of_below hc.1.1.1 keepTerms_le ?_
  exact (mul_le_mul_of_nonneg_right (kept_live (Fintype.card_fin 4)
    (fun h => hD (seven_dead h)) hD hl)
    (by positivity)).trans (keep_long I hg (by omega) _ (by norm_num))

theorem one_fits {u : List α} {z : α} (hg : Good (suf 3 u ++ [z])) (hD : ¬ Dead (suf 3 u))
    (hl : 10 ≤ (suf 3 u).length)
    (h1 : ((suf 3 u).toFinset.filter fun y => Good (suf 3 u ++ [y])).card = 1) :
    Fits (n - (u.length+1)) (suf 3 u).length (kept (Fin 4) choices n (u ++ [z])) oneRow := by
  have hc := long_ok
  simp only [longOk, Bool.and_eq_true] at hc
  refine fits_of_below hc.1.1.2 keepTerms_le ?_
  exact (mul_le_mul_of_nonneg_right (kept_live_one (Fintype.card_fin 4)
    (fun h => hD (seven_dead h)) hD hl h1)
    (by positivity)).trans (keep_long I hg (by omega) _ (by norm_num))

/-- Dead, at least eleven letters. The smaller row holds if no `Z t S` with `1 ≤ |Z| ≤ 3` ends the
history. -/
theorem dead_fits {u : List α} {z : α} (hg : ∀ r ≤ 3, Good (suf 3 u ++ z ::
      ((suf 3 u).drop ((suf 3 u).length - 3)).take r)) (hD : Dead (suf 3 u))
    (hl : 11 ≤ (suf 3 u).length) :
    Fits (n - (u.length+1)) (suf 3 u).length (kept (Fin 4) choices n (u ++ [z])) deadAllRow ∧
    ((∀ r < 3, ¬ ∃ t, ((suf 3 u).drop ((suf 3 u).length - 3)).drop r ++ t :: suf 3 u <:+ suf 4 u) →
      Fits (n - (u.length+1)) (suf 3 u).length (kept (Fin 4) choices n (u ++ [z])) deadRow) := by
  have hc := long_ok
  simp only [longOk, Bool.and_eq_true] at hc
  have h7 : ¬ Seven (suf 3 u) := by rintro ⟨a, b, c, h⟩; rw [h] at hl; simp at hl
  have h1 := kept_dead (n := n) (choices := choices) (β := Fin 4) (Fintype.card_fin 4)
    (z := z) h7 hD
  have h2 := keep_long I (z := z) (hg 0 (by omega)) (by omega) (n - (u.length+1))
    (ρ := 5) (by norm_num)
  have h3 : ∀ r ≤ 3, costAt (Fin 4) (n - (u.length+1)) ((suf 3 u).length + r + 5)
      (suf 3 u ++ z :: ((suf 3 u).drop ((suf 3 u).length - 3)).take r) * (D * D) ≤
        termVal (n - (u.length+1)) (suf 3 u).length (1, r+5, row3) := fun r hr =>
    cost_long I (hg r hr) (by rw [List.length_append]; omega) _ _ (by omega) (by omega)
  have h6 : ∀ l t, vals (n - (u.length+1)) (suf 3 u).length (t :: l) =
    termVal (n - (u.length+1)) (suf 3 u).length t + vals (n - (u.length+1)) (suf 3 u).length l :=
    fun l t => by simp [vals]
  have h5 := mul_le_mul_of_nonneg_right h1 (show (0:ℝ) ≤ 64 * (D * D) by positivity)
  constructor
  · refine fits_of_below hc.2 ?_ ?_
    · intro t ht
      simp only [List.mem_cons] at ht
      rcases ht with rfl | rfl | rfl | rfl | ht
      iterate 4 norm_num
      exact keepTerms_le t ht
    · have h8 := sum_le_sum_of_subset_of_nonneg (filter_subset
          (fun r => ∃ t, ((suf 3 u).drop ((suf 3 u).length - 3)).drop r ++ t :: suf 3 u <:+ suf 4 u)
            (range 4))
        (f := fun r => costAt (Fin 4) (n - (u.length+1)) ((suf 3 u).length + r + 5)
          (suf 3 u ++ z :: ((suf 3 u).drop ((suf 3 u).length - 3)).take r))
        fun r _ _ => costAt_nonneg _ _ _
      have h9 := mul_le_mul_of_nonneg_right h8 (show (0:ℝ) ≤ 64 * (D * D) by positivity)
      simp only [sum_range_succ, sum_range_zero, zero_add] at h9
      have a0 := h3 0 (by omega)
      have a1 := h3 1 (by omega)
      have a2 := h3 2 (by omega)
      have a3 := h3 3 (by omega)
      rw [h6, h6, h6, h6, termVal_mul _ _ 64 5, termVal_mul _ _ 64 6, termVal_mul _ _ 64 7,
        termVal_mul _ _ 64 8]
      push_cast
      linarith
  · intro hno
    refine fits_of_below hc.1.2 ?_ ?_
    · intro t ht
      rcases List.mem_cons.mp ht with rfl | ht
      · norm_num
      · exact keepTerms_le t ht
    · have h8 : ∑ r ∈ (range 4).filter (fun r => ∃ t,
        ((suf 3 u).drop ((suf 3 u).length - 3)).drop r ++
          t :: suf 3 u <:+ suf 4 u), costAt (Fin 4) (n - (u.length+1)) ((suf 3 u).length + r + 5)
          (suf 3 u ++ z :: ((suf 3 u).drop ((suf 3 u).length - 3)).take r) ≤
          ∑ r ∈ {3}, costAt (Fin 4) (n - (u.length+1)) ((suf 3 u).length + r + 5)
          (suf 3 u ++ z :: ((suf 3 u).drop ((suf 3 u).length - 3)).take r) := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro r hr
          obtain ⟨a1, a2⟩ := mem_filter.mp hr
          have := mem_range.mp a1
          rw [mem_singleton]
          by_contra hc
          exact hno r (by omega) a2
        · intro r _ _; exact costAt_nonneg _ _ _
      rw [sum_singleton] at h8
      have h9 := mul_le_mul_of_nonneg_right h8 (show (0:ℝ) ≤ 64 * (D * D) by positivity)
      have a3 := h3 3 (by omega)
      rw [h6, termVal_mul]
      push_cast
      linarith

/-! ### Received -/

omit I in
theorem mem_cellPairs {m s : ℕ} {x : ℕ × ℕ} : x ∈ cellPairs m s ↔ x ∈ cellsOf m s := by
  unfold cellPairs cellsOf
  simp only [List.mem_filter, List.mem_flatMap, List.mem_map, List.mem_range,
    Bool.and_eq_true, Nat.ble_eq,
    mem_filter, mem_product, mem_range]
  constructor
  · rintro ⟨⟨r, h1, d, h2, rfl⟩, h3⟩; exact ⟨⟨h1, h2⟩, h3⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨x.1, h1, x.2, h2, rfl⟩, h3⟩

omit I in
theorem cellPairs_nodup : ∀ m < 5, ∀ s < 5, (cellPairs m s).Nodup := by decide

omit I in
theorem sum_cells {m s : ℕ} (hm : m ≤ 4) (hs : s ≤ 4) (f : ℕ × ℕ → ℝ) :
    ∑ x ∈ cellsOf m s, f x = ((cellPairs m s).map f).sum := by
  rw [← List.sum_toFinset _ (cellPairs_nodup m (by omega) s (by omega))]
  apply sum_congr _ fun _ _ => rfl
  ext x; rw [List.mem_toFinset, mem_cellPairs]

omit [Nonempty α] in
theorem arrive_fits {S : List α} {z : α} {E : List α} (hg : Good (S ++ z :: E)) {l s : ℕ}
    (hl : l ≤ S.length)
    (h2 : 2 ≤ l) (hE : E.length ≤ s) (hs : s ≤ 4) {k : ℕ} (hk : k + E.length ≤ l + 1)
    {row : List ℕ} {j : ℕ} {x : ℝ}
    (hl' : l ≤ 11) (hc : below 0 (fromLong l E.length s k) row = true)
    (hx : x ≤ arrive (Fin 4) j S z E s fun _ => 1) : Fits j k x row := by
  refine fits_of_below hc ?_ ?_
  · intro t ht
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp ht
    obtain ⟨-, h1⟩ := mem_filter.mp (mem_cellPairs.mp hy)
    simp only; omega
  · have h1 := mul_le_mul_of_nonneg_right hx (show (0:ℝ) ≤ 64 * (D * D) by positivity)
    refine h1.trans ?_
    have h0 : restAt j k 0 = 0 := by unfold restAt; split <;> simp
    rw [h0, add_zero]
    unfold arrive vals fromLong
    rw [List.map_map, ← sum_cells (by omega) hs, sum_mul]
    apply sum_le_sum
    intro y hy
    obtain ⟨-, h3⟩ := mem_filter.mp hy
    simp only [Function.comp]
    rw [termVal_mul]
    have h4 := cost_long I (x := S ++ z :: E.take y.1) (by
        obtain ⟨t, ht⟩ := List.take_prefix y.1 E
        apply Good.left (y := t)
        rw [List.append_assoc, List.cons_append, ht]; exact hg)
      (by rw [List.length_append, List.length_cons]; omega) j k
      (e := l + 1 + y.2 + 2 * y.1 - E.length - k) (e' := S.length + 1 + y.2 + 2 * y.1 - E.length)
      (by omega) (by omega)
    push_cast
    linarith

omit I [Nonempty α] in
/-- The place of `z` in the last block. -/
theorem new_of_sender {v S : List α} {z : α} {E : List α} (h : Sender v S z E) {e : α → ℕ}
    (he : ∀ a ∈ suf 3 v, ∀ b ∈ suf 3 v, e a = e b → a = b) :
    new ((suf 3 v).map e) E.length = true := by
  unfold new
  rw [Bool.or_eq_true]
  by_cases hc : (suf 3 v).length ≤ E.length
  · left; rw [List.length_map]; exact Nat.ble_eq_true_of_le hc
  right
  have h1 : suf 3 v <:+ S ++ z :: E := by rw [h.U]; exact suf_suffix _ _
  obtain ⟨T, hT, hTS⟩ : ∃ T, suf 3 v = T ++ z :: E ∧ T <:+ S := by
    have h2 : z :: E <:+ suf 3 v :=
      List.suffix_of_suffix_length_le ⟨S, rfl⟩ h1 (by rw [List.length_cons]; omega)
    obtain ⟨T, hT⟩ := h2
    obtain ⟨y, hy⟩ := h1
    refine ⟨T, hT.symm, y, ?_⟩
    rw [← hT, ← List.append_assoc] at hy
    exact List.append_cancel_right hy
  rw [hT] at he ⊢
  rw [List.map_append, List.map_cons]
  have h3 : (T.map e ++ e z :: E.map e).length - 1 - E.length = (T.map e).length := by
    simp only [List.length_append, List.length_cons, List.length_map]; omega
  rw [h3, List.take_left, List.getD_eq_getElem?_getD, List.getElem?_append_right le_rfl]
  simp only [Nat.sub_self, List.getElem?_cons_zero, Option.getD_some, Bool.not_eq_true']
  rw [← Bool.not_eq_true, List.contains_iff_mem]
  intro h4
  obtain ⟨a, ha, h5⟩ := List.mem_map.mp h4
  have := he a (by simp [ha]) z (by simp) h5
  exact h.new (this ▸ hTS.subset ha)

omit [Nonempty α] in
theorem received_fits {j : ℕ} {v : List α} {x : ℝ} (h : Received (Fin 4) j v x)
    {e : α → ℕ} {row : List ℕ}
    (he : ∀ a ∈ suf 3 v, ∀ b ∈ suf 3 v, e a = e b → a = b)
    (hr : ((suf 3 v).map e, row) ∈ recvRows) :
    Fits j (suf 3 v).length x row := by
  obtain ⟨h8, hne⟩ := keys_shape _ (keys_eq ▸ List.mem_map_of_mem (f := Prod.fst) hr)
  rw [List.length_map] at h8
  have hc := List.all_eq_true.mp recv_ok _ hr
  simp only [recvOk, Bool.and_eq_true, List.length_map] at hc
  obtain ⟨⟨c1, c2⟩, c3⟩ := hc
  have h0 : ∀ j k, restAt j k 0 = 0 := fun j k => by unfold restAt; split <;> simp
  have hM : (0:ℝ) ≤ 64 * (D * D) := by positivity
  -- the block is short if a word with few letters stands between the payers
  have long : ∀ {S : List α} {z : α} {E : List α}, Sender v S z E → E.length ≤ 4 →
      below 0 (fromLong 11 E.length 4 (suf 3 v).length) row = true ∧
      (E.length ≤ 1 → below 0 (fromLong 10 E.length 1 (suf 3 v).length) row = true) ∧
      (E.length = 0 → below 0 (fromLong 5 0 0 (suf 3 v).length) row = true) := by
    intro S z E hs hE
    have := List.all_eq_true.mp c1 E.length (List.mem_range.mpr (by omega))
    rw [new_of_sender hs he] at this
    simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true,
      Bool.not_eq_true'] at this
    obtain ⟨⟨d1, d2⟩, d3⟩ := this
    refine ⟨d1, fun h => d2.resolve_left ?_, fun h => d3.resolve_left ?_⟩
    · rw [show Nat.ble E.length 1 = true from Nat.ble_eq_true_of_le h]; simp
    · rw [h]; simp
  -- `z E` has at most `|S| + 1` letters in the last block
  have block : ∀ {S : List α} {z : α} {E : List α}, Sender v S z E →
      (suf 3 v).length ≤ E.length + 4 := by
    intro S z E hs
    by_contra hc
    have h1 : suf 3 v <:+ S ++ z :: E := by rw [hs.U]; exact suf_suffix _ _
    have h2 : z :: E <:+ suf 3 v := List.suffix_of_suffix_length_le ⟨S, rfl⟩ h1
      (by rw [List.length_cons]; omega)
    obtain ⟨T, hT⟩ := h2
    have hTS : T <:+ S := by
      obtain ⟨y, hy⟩ := h1
      refine ⟨y, ?_⟩
      rw [← hT, ← List.append_assoc] at hy
      exact List.append_cancel_right hy
    have h3 : 4 ≤ T.length := by
      have := congrArg List.length hT
      simp only [List.length_append, List.length_cons] at this; omega
    have h4 : z ∉ T := fun h => hs.new (hTS.subset h)
    have h5 : T.toFinset.card ≤ 2 := by
      have h6 := suf_card 3 v
      rw [← hT] at h6
      have h7 : insert z T.toFinset ⊆ (T ++ z :: E).toFinset := by
        intro a ha
        rcases mem_insert.mp ha with rfl | ha
        · simp
        · simp [List.mem_toFinset.mp ha]
      have h8 := card_le_card h7
      rw [card_insert_of_notMem (by simpa using h4)] at h8
      omega
    have h6 : Good T := by
      obtain ⟨y, hy⟩ := hTS
      have := hs.good.left
      rw [← hy] at this
      exact this.right
    have h7 := length_le_three h6 h5
    omega
  cases h with
  | none h => exact fits_nonpos h.le
  | live S z h hD h5 hx =>
    obtain ⟨-, -, d⟩ := long h (by simp)
    have := block h
    exact arrive_fits I h.good h5 (by norm_num) le_rfl (by norm_num)
      (by simpa using by simp at this; omega)
      (by norm_num) (d rfl) hx
  | liveOne S z E h hD h10 hE hx =>
    obtain ⟨-, d, -⟩ := long h (by omega)
    have := block h
    exact arrive_fits I h.good h10 (by norm_num) hE (by norm_num) (by omega) (by norm_num) (d hE) hx
  | dead S z E h hD h11 hE hx =>
    obtain ⟨d, -, -⟩ := long h hE
    have := block h
    exact arrive_fits I h.good h11 (by norm_num) hE le_rfl (by omega) le_rfl d hx
  | half a b c z h hx =>
    have hg := h.good
    have hz := h.new
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hz
    obtain ⟨z1, z2, z3, -⟩ := hz
    have n1 : b ≠ c := by rintro rfl; exact hg [a] [b] [b, z] (by simp) (by simp)
    have n2 : a ≠ b := by rintro rfl; exact hg [] [a] [c, a, z] (by simp) (by simp)
    have n3 : a ≠ c := by
      rintro rfl
      exact hg [] [a, b] [z] (by simp) (by simp)
    have hU : [b, c, b, z] = suf 3 v := by
      have s1 : [b, c, b, z] <:+ suf 3 v := by
        rw [h.U]
        apply suf_max ⟨[a], by simp⟩
        have : ([b, c, b, z] : List α).toFinset ⊆ {b, c, z} := by intro y; simp; tauto
        exact (card_le_card this).trans card_le_three
      have s2 := block h
      exact s1.eq_of_length (le_antisymm s1.length_le (by simpa using s2))
    have hn : (suf 3 v).length = 4 := by rw [← hU]; rfl
    have d := (Bool.or_eq_true _ _).mp c3
    rw [← hU] at d
    simp only [List.length_cons, List.length_nil, List.map_cons, List.map_nil, List.getD_cons_zero,
      List.getD_cons_succ, beq_self_eq_true, Bool.and_self, Bool.not_true, Bool.false_eq_true,
      false_or,
      Bool.and_eq_true] at d
    refine fits_of_below d.1 (by simp) ?_
    set f : α → ℕ := fun x =>
      if x = a then 1 else if x = b then 2 else if x = c then 3 else 0 with hf
    have fa : f a = 1 := by simp [hf]
    have fb : f b = 2 := by simp [hf, n2.symm]
    have fc : f c = 3 := by simp [hf, n3.symm, n1.symm]
    have fz : f z = 0 := by simp [hf, z1, z2, z3]
    have h1 := cost_exact I (x := [a, b, c, b, z]) (by simp) (f := f) (by
      intro p hp q hq hpq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp hq
      rcases hp with rfl | rfl | rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl | rfl | rfl <;>
        first | rfl | (simp only [fa, fb, fc, fz] at hpq; omega)) (by
      intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl <;>
        simp only [fa, fb, fc, fz] <;> omega) j 4 (e := 1) (by norm_num)
    simp only [List.map_cons, List.map_nil, fa, fb, fc, fz] at h1
    rw [h0, add_zero, hn]
    simp only [vals, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [termVal_mul]
    have h2 := mul_le_mul_of_nonneg_right hx hM
    push_cast
    linarith
  | split S z E h e' hS hz he' row' hrow m p hp hx =>
    have hall := List.all_eq_true.mp split_ok _ hrow
    simp only [splitOk, Bool.and_eq_true] at hall
    obtain ⟨hR, hall⟩ := hall
    have hR : ∀ a ∈ E.map e', a ≤ 3 := fun a ha =>
      Nat.le_of_ble_eq_true (List.all_eq_true.mp hR a ha)
    have hin : ∀ a ∈ S ++ z :: E, a ∈ S ++ [z] := by
      intro a ha
      rcases List.mem_append.mp ha with ha | ha
      · exact List.mem_append_left _ ha
      · rcases List.mem_cons.mp ha with rfl | ha
        · simp
        · exact h.old a ha
    have hU : suf3 (Split.S7 ++ 3 :: E.map e') = (suf 3 v).map e' := by
      rw [suf3_eq, h.U, ← suf_map 3 _ fun a ha b hb => he' a (hin a ha) b (hin b hb)]
      rw [List.map_append, List.map_cons, hS, hz]
    have hUin : ∀ a ∈ suf 3 v, a ∈ S ++ [z] := fun a ha => by
      rw [h.U] at ha; exact hin a ((suf_suffix _ _).subset ha)
    have hnames : names ((suf 3 v).map e) [] = names ((suf 3 v).map e') [] :=
      names_map (K := suf 3 v) he (fun a ha b hb => he' a (hUin a ha) b (hUin b hb)) _ []
        (fun _ h => h) (by simp)
    have h1 := List.all_eq_true.mp hall ((suf 3 v).map e, row) (List.mem_filter.mpr ⟨hr, by
      simp only; rw [hU, hnames]; exact beq_self_eq_true _⟩)
    have h1 := List.all_eq_true.mp h1 (m, p) hp
    simp only [List.length_map] at h1
    by_cases hE : E.length ≤ 4
    swap
    · refine fits_nonpos (hx.trans (le_of_eq ?_))
      unfold arrive
      apply sum_eq_zero
      intro y hy
      obtain ⟨-, h2⟩ := mem_filter.mp hy
      rw [List.length_map] at h2; omega
    refine fits_of_below h1 ?_ ?_
    · intro t ht
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp ht
      obtain ⟨-, h2⟩ := mem_filter.mp (mem_cellPairs.mp hy)
      simp only; omega
    · refine (mul_le_mul_of_nonneg_right hx hM).trans ?_
      rw [h0, add_zero]
      unfold arrive vals splitTerms
      rw [List.map_map, ← sum_cells (by rw [List.length_map]; exact hE) le_rfl, sum_mul]
      apply sum_le_sum
      intro y hy
      obtain ⟨-, h3⟩ := mem_filter.mp hy
      simp only [Function.comp]
      rw [termVal_mul]
      have h4 := cost_exact I (x := Split.S7 ++ 3 :: (E.map e').take y.1) (by simp) (f := id)
        (fun _ _ _ _ h => h) (by
          intro a ha
          rcases List.mem_append.mp ha with ha | ha
          · simp only [Split.S7, List.mem_cons, List.not_mem_nil, or_false] at ha
            simp only [id]; omega
          · rcases List.mem_cons.mp ha with rfl | ha
            · simp
            · exact hR a (List.mem_of_mem_take ha)) j (suf 3 v).length
        (e := 8 + y.2 + 2 * y.1 - (E.map e').length - (suf 3 v).length) (by omega)
      rw [List.map_id, show (suf 3 v).length + (8 + y.2 + 2 * y.1 - (E.map e').length -
        (suf 3 v).length) =
        Split.S7.length + 1 + y.2 + 2 * y.1 - (E.map e').length by
          rw [show Split.S7.length = 7 from rfl]; omega] at h4
      have h5 := mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg (α := ℝ) (Split.entry p y.1 y.2))
      linarith
  | third S a b z y Y h11 hv hS hY hz hx =>
    have hn : (suf 3 v).length = 4 := by rw [hv]; rfl
    have hab : a ≠ b := by
      rintro rfl
      apply hne; rw [hv]; simp
    have hza : z ≠ a := fun h => hz (hS.subset (by simp [h]))
    have hzb : z ≠ b := fun h => hz (hS.subset (by simp [h]))
    have d := (Bool.or_eq_true _ _).mp c3
    rw [hv] at d
    simp only [List.length_cons, List.length_nil, List.map_cons, List.map_nil, List.getD_cons_zero,
      List.getD_cons_succ, beq_self_eq_true, Bool.and_self, Bool.not_true, Bool.false_eq_true,
      false_or,
      Bool.and_eq_true] at d
    refine fits_of_below d.2 (by simp) ?_
    have h1 : costAt (Fin 4) j (S.length + 1 + Y.length) (S ++ z :: Y) * (D * D) ≤
      termVal j 4 (1, 8, row3) := by
      obtain ⟨A, rfl⟩ := hS
      have hY' : Y = [] ∨ Y = [a] ∨ Y = [a, b] ∨ Y = [a, b, a] := by
        have h2 := List.prefix_iff_eq_take.mp hY
        have h3 := hY.length_le
        simp only [List.length_cons, List.length_nil] at h3
        generalize Y.length = l at h2 h3
        interval_cases l <;> simp_all
      rcases hY' with rfl | rfl | rfl | rfl
      · exact cost_end I (a := b) (b := a) (c := z) ⟨A ++ [a], by simp⟩
          hab.symm hza.symm _ _ (by omega) (by norm_num)
      · exact cost_end I (a := a) (b := z) (c := a) ⟨A ++ [a, b], by simp⟩
          hza.symm hza _ _ (by omega) (by norm_num)
      · exact cost_end I (a := z) (b := a) (c := b) ⟨A ++ [a, b, a], by simp⟩ hza hab _ _ (by omega)
          (by norm_num)
      · exact cost_end I (a := a) (b := b) (c := a) ⟨A ++ [a, b, a, z], by simp⟩
          hab hab.symm _ _ (by omega)
          (by norm_num)
    rw [h0, add_zero, hn]
    simp only [vals, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [termVal_mul]
    have h2 := mul_le_mul_of_nonneg_right hx hM
    push_cast
    linarith
  | fourth a b c z y Y hv hY hz hx =>
    have hn : (suf 3 v).length = 3 := by rw [hv]; rfl
    have d := (Bool.or_eq_true _ _).mp c2
    rw [hn] at d
    simp only [beq_self_eq_true, Bool.not_true, Bool.false_eq_true, false_or, List.all_cons,
      List.all_nil,
      Bool.and_true, Bool.and_eq_true] at d
    obtain ⟨d1, d2, d3⟩ := d
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hz
    obtain ⟨z1, z2, -, z3, -⟩ := hz
    have hY' : Y = [] ∨ Y = [c] ∨ Y = [c, z] := by
      have h2 := List.prefix_iff_eq_take.mp hY
      have h3 := hY.length_le
      simp only [List.length_cons, List.length_nil] at h3
      generalize Y.length = l at h2 h3
      interval_cases l <;> simp_all
    have hsub : ∀ p ∈ [a, b, a, c, a, b, a] ++ z :: Y, p = a ∨ p = b ∨ p = c ∨ p = z := by
      intro p hp
      rcases hY' with rfl | rfl | rfl <;> simp at hp <;> tauto
    rw [hn]
    by_cases hg : Good ([a, b, a, c, a, b, a] ++ z :: Y)
    swap
    · have hc : ([a, b, a, c, a, b, a] ++ z :: Y).toFinset.card ≤ 4 := by
        have : ([a, b, a, c, a, b, a] ++ z :: Y).toFinset ⊆ {a, b, c, z} := by
          intro p hp
          have := hsub p (List.mem_toFinset.mp hp)
          simpa using this
        exact (card_le_card this).trans card_le_four
      rw [cost_bad hc hg] at hx
      exact fits_nonpos hx
    have n1 : a ≠ b := by
      rintro rfl; exact hg [] [a] ([a, c, a, a, a] ++ z :: Y) (by simp) (by simp)
    have n2 : a ≠ c := by rintro rfl; exact hg [a, b] [a] ([a, b, a] ++ z :: Y) (by simp) (by simp)
    have n3 : b ≠ c := by rintro rfl; exact hg [] [a, b] ([a, b, a] ++ z :: Y) (by simp) (by simp)
    set f : α → ℕ := fun x =>
      if x = a then 1 else if x = b then 2 else if x = c then 3 else 0 with hf
    have fa : f a = 1 := by simp [hf]
    have fb : f b = 2 := by simp [hf, n1.symm]
    have fc : f c = 3 := by simp [hf, n2.symm, n3.symm]
    have fz : f z = 0 := by simp [hf, z1, z2, z3]
    have hl : Y.length ≤ 2 := hY.length_le
    have h1 := cost_exact I (x := [a, b, a, c, a, b, a] ++ z :: Y) (by simp) (f := f) (by
      intro p hp q hq hpq
      rcases hsub p hp with rfl | rfl | rfl | rfl <;>
        rcases hsub q hq with rfl | rfl | rfl | rfl <;>
        first | rfl | (simp only [fa, fb, fc, fz] at hpq; omega)) (by
      intro p hp
      rcases hsub p hp with rfl | rfl | rfl | rfl <;> simp only [fa, fb, fc, fz] <;> omega) j 3
      (e := 3 + Y.length) (by omega)
    rw [show 3 + (3 + Y.length) = 6 + Y.length by omega] at h1
    have fin : below 0 [(64, 3 + Y.length, rowW (([a, b, a, c, a, b, a] ++ z :: Y).map f))]
      row = true →
        Fits j 3 x row := by
      intro hb
      refine fits_of_below hb (by simp; omega) ?_
      rw [h0, add_zero]
      simp only [vals, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      rw [termVal_mul]
      have h2 := mul_le_mul_of_nonneg_right hx hM
      push_cast
      linarith
    apply fin
    rcases hY' with rfl | rfl | rfl <;>
      simp only [List.map_append, List.map_cons, List.map_nil, fa, fb, fc, fz]
    · exact d1
    · exact d2
    · exact d3

end Rows

end LargeLists.Check
