module

public import FourLists.FeeData.CtxOk1
public import FourLists.FeeData.CtxOk2
public import FourLists.FeeData.CtxOk3
public import FourLists.FeeRow

/-!
# The fee of an edge after `0102010`

`seven_fits`: what such an edge keeps is at most the row of `ctxRows` for the letters before `S`. It
receives nothing, since `S` is dead.
-/

@[expose] public section

namespace LargeLists.Check

open LargeLists Finset Data
open scoped Classical

/-! ## Second payers -/

theorem pre_spec : ∀ (p : ℕ) (l m : List ℕ),
    pre p l m = true ↔ p ≤ l.length ∧ p ≤ m.length ∧ l.take p = m.take p
  | 0, _, _ => by simp [pre]
  | p+1, [], m => by simp [pre]
  | p+1, a :: l, [] => by simp [pre]
  | p+1, a :: l, b :: m => by
    unfold pre
    by_cases h : a = b
    · subst h
      rw [Nat.beq_refl]
      simp only
      rw [pre_spec p l m]
      simp
    · have : Nat.beq a b = false := by
        rw [← Bool.not_eq_true]; exact fun hc => h (Nat.eq_of_beq_eq_true hc)
      rw [this]; simp [h]

theorem cut {A Z X : List ℕ} {t T : ℕ} (hA : ∀ a ∈ A, a ≤ 3) (hZ : ∀ a ∈ Z, a ≤ 3)
    (ht : 3 < t) (hT : 3 < T)
    (h : A ++ [t] <+: Z ++ T :: X) : A = Z ∧ t = T := by
  induction A generalizing Z with
  | nil =>
    cases Z with
    | nil => exact ⟨rfl, by simpa using h⟩
    | cons b Z =>
      have : t = b := by simpa using h
      have := hZ b (by simp); omega
  | cons a A ih =>
    cases Z with
    | nil =>
      simp only [List.cons_append, List.nil_append, List.cons_prefix_cons] at h
      have := hA a (by simp); omega
    | cons b Z =>
      simp only [List.cons_append, List.cons_prefix_cons] at h
      obtain ⟨h1, h2⟩ := ih (fun a ha => hA a (by simp [ha])) (fun a ha => hZ a (by simp [ha])) h.2
      exact ⟨by rw [h.1, h1], h2⟩

section Context
variable {c : List ℕ} (hc : ∃ C, c = C ++ [4]) (hl : c.length ≤ 5)
include hc

theorem front_split {δ : ℕ} (hδ : δ < c.length) :
    (∃ X, Split.front c δ = Split.cellZ c δ ++ Split.cellT c δ :: X) ∧
    (∀ a ∈ Split.cellZ c δ, a ≤ 3) ∧ 3 < Split.cellT c δ ∧ (Split.cellZ c δ).length ≤ δ := by
  have h4 : 4 ∈ Split.front c δ := by
    obtain ⟨C, rfl⟩ := hc
    unfold Split.front
    rw [List.length_append, List.length_singleton] at hδ ⊢
    rw [List.drop_append_of_le_length (by omega)]; simp
  have hlen : (Split.front c δ).length = δ + 1 := by
    unfold Split.front; rw [List.length_drop]; omega
  have hZ : ∀ a ∈ Split.cellZ c δ, a ≤ 3 := fun a ha => by
    have := List.mem_takeWhile_imp ha
    simpa [Nat.ble_eq] using this
  obtain ⟨Y, hY⟩ := List.takeWhile_prefix (l := Split.front c δ) fun x => Nat.ble x 3
  have hY : Split.cellZ c δ ++ Y = Split.front c δ := hY
  cases Y with
  | nil =>
    rw [List.append_nil] at hY
    have := hZ 4 (by rw [hY]; exact h4); omega
  | cons b Y =>
    have hT : Split.cellT c δ = b := by
      unfold Split.cellT; rw [← hY, List.drop_left]; rfl
    refine ⟨⟨Y, by rw [hT, hY]⟩, hZ, ?_, ?_⟩
    · rw [hT]
      by_contra hb
      have h5 : Split.cellZ c δ ++ [b] <+: Split.cellZ c δ := by
        unfold Split.cellZ
        have e : Split.front c δ = (Split.cellZ c δ ++ [b]) ++ Y := by rw [← hY]; simp
        conv_rhs => rw [e]
        rw [List.takeWhile_append_of_pos]
        · exact List.prefix_append _ _
        · intro a ha
          rcases List.mem_append.mp ha with ha | ha
          · simpa [Nat.ble_eq] using hZ a ha
          · rw [List.mem_singleton.mp ha]; simpa [Nat.ble_eq] using not_lt.mp hb
      have := h5.length_le
      simp at this
    · have := congrArg List.length hY
      rw [hlen, List.length_append, List.length_cons] at this; omega

/-- The second payer for `δ`. -/
def frontAt (c : List ℕ) (δ : ℕ) : Front :=
  (δ, Split.cellZ c δ, (Split.cellZ c δ).length, Split.cellT c δ)

omit hc in
theorem hit_iff {R : List ℕ} {δ : ℕ} : hit R (frontAt c δ) = true ↔
    (Split.cellZ c δ).length ≤ R.length ∧
    R.length - (Split.cellZ c δ).length + δ ≤ 4 ∧
    R.drop (R.length - (Split.cellZ c δ).length) = Split.cellZ c δ ∧
    ¬ (R = [2, 3] ∧ R.length - (Split.cellZ c δ).length + δ = 2) := by
  unfold hit frontAt
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.ble_eq, pre_spec, and_assoc,
    Nat.sub_eq, Nat.add_eq]
  apply and_congr_right
  intro h1
  apply and_congr Iff.rfl
  have h2 : (R.drop (R.length - (Split.cellZ c δ).length)).length = (Split.cellZ c δ).length := by
    rw [List.length_drop]; omega
  constructor
  · rintro ⟨-, -, h3, h4⟩
    rw [List.take_length, List.take_of_length_le h2.le] at h3
    refine ⟨h3.symm, fun h => ?_⟩
    rw [← Bool.not_eq_true, Bool.and_eq_true] at h4
    exact h4 ⟨beq_iff_eq.mpr h.1, by simpa only [h.2] using Nat.beq_refl 2⟩
  · rintro ⟨h3, h4⟩
    refine ⟨le_rfl, h2.ge, by rw [h3], ?_⟩
    rw [← Bool.not_eq_true, Bool.and_eq_true]
    exact fun h => h4 ⟨beq_iff_eq.mp h.1, Nat.eq_of_beq_eq_true h.2⟩

theorem group_iff {R : List ℕ} (hR : ∀ a ∈ R, a ≤ 3) {t : ℕ} (ht : 3 < t) (r δ : ℕ) :
    Split.inGroup c R t r δ = true ↔
      δ < c.length ∧ Split.cellT c δ = t ∧ hit R (frontAt c δ) = true ∧
      r = R.length - (Split.cellZ c δ).length := by
  unfold Split.inGroup
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.ble_eq, List.isPrefixOf_iff_prefix, and_assoc]
  have h23 : ∀ m, ((R == [2, 3] && m == 2) = false) ↔ ¬ (R = [2, 3] ∧ m = 2) := by
    intro m; rw [← Bool.not_eq_true, Bool.and_eq_true, beq_iff_eq, beq_iff_eq]
  rw [h23, hit_iff]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    obtain ⟨⟨X, hX⟩, k1, k2, k3⟩ := front_split hc (δ := δ) (by omega)
    have h5 : R.drop r ++ [t] <+: Split.cellZ c δ ++ Split.cellT c δ :: X := by rw [← hX]; exact h5
    obtain ⟨h7, h8⟩ := cut (fun a ha => hR a (List.mem_of_mem_drop ha)) k1 ht k2 h5
    have h9 := congrArg List.length h7
    rw [List.length_drop] at h9
    have h10 : R.length - (Split.cellZ c δ).length = r := by omega
    rw [h10]
    exact ⟨by omega, h8.symm, ⟨by omega, h4, h7, h6⟩, rfl⟩
  · rintro ⟨h1, h2, ⟨h3, h4, h5, h6⟩, rfl⟩
    obtain ⟨⟨X, hX⟩, k1, k2, k3⟩ := front_split hc h1
    refine ⟨h1, by omega, by omega, h4, ?_, h6⟩
    rw [h5]
    show _ <+: Split.front c δ
    rw [hX, h2]; exact ⟨X, by simp⟩

omit hc in
theorem maskF_sum (R : List ℕ) (t : ℕ) : ∀ fs : List Front, maskF R t fs = (fs.map fun f =>
    if f.2.2.2 = t ∧ hit R f = true then 2^(5 * (R.length - f.2.2.1) + f.1) else 0).sum
  | [] => rfl
  | f :: fs => by
    unfold maskF
    rw [maskF_sum R t fs, List.map_cons, List.sum_cons]
    split
    · rename_i h
      rw [if_neg (fun hc => by rw [hc.1, Nat.beq_refl] at h; cases h), zero_add]
    · rename_i h
      have h := Nat.eq_of_beq_eq_true h
      split
      · rename_i h2; rw [if_neg (by simp [h2]), zero_add]
      · rename_i h2; rw [if_pos ⟨h, h2⟩]; rfl

include hl in
theorem mask_eq {R : List ℕ} (hR : ∀ a ∈ R, a ≤ 3) {t : ℕ} (ht : 3 < t) :
    Split.mask c R t = maskF R t (fronts c) := by
  have e1 : ∀ (l : List (ℕ × ℕ)) (s : ℕ), l.foldl (fun m x => m + 2^(5 * x.1 + x.2)) s =
      s + (l.map fun x => 2^(5 * x.1 + x.2)).sum := by
    intro l
    induction l with
    | nil => simp
    | cons x l ih => intro s; rw [List.foldl_cons, ih, List.map_cons, List.sum_cons]; ring
  have e2 : ∀ (l : List (ℕ × ℕ)) (q : ℕ × ℕ → Bool),
    ((l.filter q).map fun x => 2^(5 * x.1 + x.2)).sum =
      (l.map fun x => if q x = true then 2^(5 * x.1 + x.2) else 0).sum := by
    intro l q
    induction l with
    | nil => rfl
    | cons x l ih =>
      by_cases h : q x = true
      · rw [List.filter_cons_of_pos h, List.map_cons, List.sum_cons, ih, List.map_cons,
          List.sum_cons, if_pos h]
      · rw [List.filter_cons_of_neg h, ih, List.map_cons, List.sum_cons, if_neg h, zero_add]
  have e3 : Split.mask c R t = ∑ δ ∈ range 5, ∑ r ∈ range (5-δ),
      if Split.inGroup c R t r δ = true then 2^(5*r+δ) else 0 := by
    unfold Split.mask
    rw [e1, e2, zero_add]
    simp only [Split.cells, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sum_range_succ,
      sum_range_zero, zero_add, Nat.sub_zero, show 5-1 = 4 from rfl, show 5-2 = 3 from rfl,
      show 5-3 = 2 from rfl, show 5-4 = 1 from rfl]
    ring
  have e4 : maskF R t (fronts c) = ∑ δ ∈ range (min 5 c.length),
      if Split.cellT c δ = t ∧ hit R (frontAt c δ) = true then
        2^(5 * (R.length - (Split.cellZ c δ).length) + δ) else 0 := by
    rw [maskF_sum]
    unfold fronts
    rw [List.map_map, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
    rfl
  rw [e3, e4]
  have e5 : ∑ δ ∈ range (min 5 c.length), (if Split.cellT c δ = t ∧ hit R (frontAt c δ) = true then
        2^(5 * (R.length - (Split.cellZ c δ).length) + δ) else 0) =
      ∑ δ ∈ range 5, if δ < c.length ∧ Split.cellT c δ = t ∧ hit R (frontAt c δ) = true then
        2^(5 * (R.length - (Split.cellZ c δ).length) + δ) else 0 := by
    rw [show min 5 c.length = c.length by omega]
    rw [← sum_subset (range_subset_range.mpr hl)]
    · apply sum_congr rfl
      intro δ hδ
      have := mem_range.mp hδ
      simp only [this, true_and]
    · intro δ _ hδ
      rw [if_neg]
      rintro ⟨h, -⟩; exact hδ (mem_range.mpr h)
  rw [e5]
  apply sum_congr rfl
  intro δ _
  by_cases h : δ < c.length ∧ Split.cellT c δ = t ∧ hit R (frontAt c δ) = true
  · rw [if_pos h, sum_eq_single_of_mem (R.length - (Split.cellZ c δ).length)]
    · rw [if_pos ((group_iff hc hR ht _ _).mpr ⟨h.1, h.2.1, h.2.2, rfl⟩)]
    · have := (hit_iff.mp h.2.2).2.1
      rw [mem_range]; omega
    · intro r _ hr
      rw [if_neg]
      intro h2
      exact hr ((group_iff hc hR ht _ _).mp h2).2.2.2
  · rw [if_neg h]
    apply sum_eq_zero
    intro r _
    rw [if_neg]
    intro h2
    have := (group_iff hc hR ht _ _).mp h2
    exact h ⟨this.1, this.2.1, this.2.2.1⟩

omit hc in
theorem shareOf_eq (m : ℕ) : ∀ l : List (ℕ × ℕ), (match l.find? fun y => y.1 == m with
    | none => 0
    | some y => y.2) = shareOf m l
  | [] => rfl
  | y :: l => by
    unfold shareOf
    by_cases h : y.1 = m
    · rw [List.find?_cons_of_pos (by simpa using h),
        show Nat.beq y.1 m = true by rw [h]; exact Nat.beq_refl m]
    · rw [List.find?_cons_of_neg (by simpa using h), shareOf_eq m l,
        show Nat.beq y.1 m = false by
          rw [← Bool.not_eq_true]; exact fun hc => h (Nat.eq_of_beq_eq_true hc)]

omit hc in
theorem find_of_nodup {ι κ : Type} [BEq ι] [LawfulBEq ι] : ∀ {l : List (ι × κ)},
    (l.map Prod.fst).Nodup →
    ∀ {x : ι × κ}, x ∈ l → l.find? (fun y => y.1 == x.1) = some x
  | [], _, _, h => by simp at h
  | y :: l, hn, x, h => by
    rw [List.map_cons, List.nodup_cons] at hn
    rcases List.mem_cons.mp h with rfl | h
    · exact List.find?_cons_of_pos (by simp)
    · rw [List.find?_cons_of_neg, find_of_nodup hn.2 h]
      simp only [beq_iff_eq]
      intro he
      exact hn.1 (he ▸ List.mem_map_of_mem h)

omit hc in
theorem table_spec : (∀ R : List ℕ, R.length ≤ 4 → (∀ a ∈ R, a ≤ 3) →
    Split.sqFree (Split.S7 ++ 3 :: R) = true →
    ∃ ps, (R, ps) ∈ Split.table) ∧ (Split.table.map Prod.fst).Nodup := by
  have h := table_ok
  simp only [tableOk, Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨fun R h1 h2 h3 => ?_, h.2⟩
  have h4 := List.all_eq_true.mp
    (List.all_eq_true.mp h.1 R.length (List.mem_range.mpr (by omega))) R
    (mem_words.mpr ⟨rfl, h2⟩)
  rw [h3, Bool.not_true, Bool.false_or, List.contains_iff_mem] at h4
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h4
  exact ⟨x.2, hx⟩

include hl in
theorem weight_eq {R Y : List ℕ} {ps : List (ℕ × ℕ)} {δ : ℕ} (hR : ∀ a ∈ R, a ≤ 3)
    (hx : (R, ps) ∈ Split.table)
    (hδ : δ < c.length) (hY : Y ++ Split.cellZ c δ = R) :
    Split.weight c (δ, Y) = weightF (R, ps) (fronts c) (frontAt c δ) := by
  have hr : R.length - (Split.cellZ c δ).length = Y.length := by
    rw [← hY, List.length_append]; omega
  have hp : ∀ m, Split.packed R m = shareOf m ps := by
    intro m
    unfold Split.packed
    rw [find_of_nodup table_spec.2 hx]
    exact shareOf_eq m ps
  unfold Split.weight weightF
  simp only [hY]
  by_cases h : R = [0, 1, 0]
  · rw [if_pos h, h]; rfl
  · rw [if_neg h, show (R == [0, 1, 0]) = false by simpa using h]
    simp only [force_eq, frontAt, Nat.sub_eq, hr]
    unfold Split.share
    rw [mask_eq hc hl hR (front_split hc hδ).2.2.1, hp]
    rfl

end Context

/-! ## The program for one context -/

/-- The term for `R` and one second payer. -/
def termF (x : List ℕ × List (ℕ × ℕ)) (all : List Front) (f : Front) : ℕ × ℕ × ℕ :=
  (weightF x all f, 2 + f.1 + 2 * (x.1.length - f.2.2.1),
    rowW (Split.S7 ++ 3 :: x.1.take (x.1.length - f.2.2.1)))

theorem inner_spec (x : List ℕ × List (ℕ × ℕ)) (all : List Front) (k : List (ℕ × ℕ × ℕ) → Bool) :
    ∀ (fs : List Front) (acc : List (ℕ × ℕ × ℕ)), inner x all k fs acc = true → ∃ ts, k ts = true ∧
      (∀ g : ℕ × ℕ × ℕ → ℝ, (∀ e row, g (0, e, row) = 0) → (ts.map g).sum = (acc.map g).sum +
        (fs.map fun f => if hit x.1 f = true then g (termF x all f) else 0).sum) ∧
      ∀ t ∈ ts, t ∈ acc ∨ ∃ f ∈ fs, hit x.1 f = true ∧ t = termF x all f
  | [], acc, h => ⟨acc, h, fun g _ => by simp, fun t ht => Or.inl ht⟩
  | f :: fs, acc, h => by
    unfold inner at h
    split at h
    · rename_i h1
      obtain ⟨ts, h2, h3, h4⟩ := inner_spec x all k fs acc h
      refine ⟨ts, h2, fun g hg => by rw [h3 g hg]; simp [h1], fun t ht => ?_⟩
      rcases h4 t ht with h | ⟨f', a, b⟩
      · exact Or.inl h
      · exact Or.inr ⟨f', by simp [a], b⟩
    · rename_i h1
      simp only [force_eq] at h
      split at h
      · rename_i h5
        have h5 := Nat.eq_of_beq_eq_true h5
        obtain ⟨ts, h2, h3, h4⟩ := inner_spec x all k fs acc h
        refine ⟨ts, h2, fun g hg => ?_, fun t ht => ?_⟩
        · rw [h3 g hg, List.map_cons, List.sum_cons, if_pos h1]
          unfold termF; rw [h5, hg]; ring
        · rcases h4 t ht with h | ⟨f', a, b⟩
          · exact Or.inl h
          · exact Or.inr ⟨f', by simp [a], b⟩
      · obtain ⟨ts, h2, h3, h4⟩ := inner_spec x all k fs _ h
        refine ⟨ts, h2, fun g hg => ?_, fun t ht => ?_⟩
        · rw [h3 g hg, List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, if_pos h1]
          show g (termF x all f) + _ + _ = _
          ring
        · rcases h4 t ht with h | ⟨f', a, b⟩
          · rcases List.mem_cons.mp h with rfl | h
            · exact Or.inr ⟨f, by simp, h1, rfl⟩
            · exact Or.inl h
          · exact Or.inr ⟨f', by simp [a], b⟩

theorem gather_spec (all : List Front) (k : List (ℕ × ℕ × ℕ) → Bool) :
    ∀ (xs : List (List ℕ × List (ℕ × ℕ))) (acc : List (ℕ × ℕ × ℕ)),
      gather all k xs acc = true → ∃ ts, k ts = true ∧
      (∀ g : ℕ × ℕ × ℕ → ℝ, (∀ e row, g (0, e, row) = 0) → (ts.map g).sum = (acc.map g).sum +
        (xs.map fun x => (all.map fun f =>
          if hit x.1 f = true then g (termF x all f) else 0).sum).sum) ∧
      ∀ t ∈ ts, t ∈ acc ∨ ∃ x ∈ xs, ∃ f ∈ all, hit x.1 f = true ∧ t = termF x all f
  | [], acc, h => ⟨acc, h, fun g _ => by simp, fun t ht => Or.inl ht⟩
  | x :: xs, acc, h => by
    unfold gather at h
    obtain ⟨ts, h1, h2, h3⟩ := inner_spec x all _ all acc h
    obtain ⟨ts', h4, h5, h6⟩ := gather_spec all k xs ts h1
    refine ⟨ts', h4, fun g hg => ?_, fun t ht => ?_⟩
    · rw [h5 g hg, h2 g hg, List.map_cons, List.sum_cons]; ring
    · rcases h6 t ht with h | ⟨y, a, b⟩
      · rcases h3 t h with h | ⟨f, a, b⟩
        · exact Or.inl h
        · exact Or.inr ⟨x, by simp, f, a, b⟩
      · exact Or.inr ⟨y, by simp [a], b⟩

theorem aboveBase_spec {ts : List (ℕ × ℕ × ℕ)} : ∀ (Rs : List (ℕ × ℕ)) (bs ls : List ℕ) (i : ℕ),
    aboveBase ts i Rs bs ls = true → ∀ κ < Rs.length,
      sumT (Rs.getD κ (0, 0)).1 (i+κ) ts (bs.getD κ 0) ≤ 64 * D * ls.getD κ 0
  | [], _, _, _, _, κ, hκ => by simp at hκ
  | _ :: _, [], _, _, h, _, _ => by simp [aboveBase] at h
  | _ :: _, _ :: _, [], _, h, _, _ => by simp [aboveBase] at h
  | R :: Rs, b :: bs, l :: ls, i, h, κ, hκ => by
    unfold aboveBase at h
    split at h
    · rename_i h1
      cases κ with
      | zero => simpa using Nat.le_of_ble_eq_true h1
      | succ κ =>
        have := aboveBase_spec Rs bs ls (i+1) h κ (by simpa using hκ)
        rw [show i + 1 + κ = i + (κ + 1) by omega] at this
        simpa using this
    · cases h

theorem sqFree_right {l m : List ℕ} (h : Split.sqFree (l ++ m) = true) : Split.sqFree m = true := by
  induction l with
  | nil => exact h
  | cons a l ih =>
    apply ih
    rw [List.cons_append] at h
    unfold Split.sqFree at h
    exact (Bool.and_eq_true _ _ ▸ h).2

/-- The terms found by the program cover all cells. -/
theorem node_spec {c : List ℕ} (hc : ∃ C, c = C ++ [4]) (hl : c.length ≤ 5) (h : nodeOk c = true) :
    ∃ row ts, (keyOf c, row) ∈ ctxRows ∧ aboveBase ts 0 wide ctxBase row = true ∧
      (∀ t ∈ ts, t.2.1 ≤ 34) ∧
      ∀ g : ℕ × ℕ × ℕ → ℝ, (∀ e row, g (0, e, row) = 0) → (∀ t, 0 ≤ g t) →
        ∑ x ∈ (Split.cellList c).toFinset,
          g (Split.weight c x, 2 + x.1 + 2 * x.2.length, rowW (Split.S7 ++ 3 :: x.2)) ≤
            (ts.map g).sum := by
  unfold nodeOk at h
  split at h
  · cases h
  rename_i x hx
  have hkey := List.find?_some hx
  simp only [beq_iff_eq] at hkey
  obtain ⟨ts, h1, h2, h3⟩ := gather_spec _ _ _ _ h
  refine ⟨x.2, ts, by rw [← hkey]; exact List.mem_of_find?_eq_some hx, h1, ?_, ?_⟩
  · intro t ht
    rcases h3 t ht with h | ⟨y, hy, f, hf, a, rfl⟩
    · simp at h
    · obtain ⟨δ, -, rfl⟩ := List.mem_map.mp hf
      have := (hit_iff (c := c)).mp a
      show 2 + δ + 2 * (y.1.length - (Split.cellZ c δ).length) ≤ 34
      omega
  · intro g g0 gn
    rw [h2 g g0, List.map_nil, List.sum_nil, zero_add]
    have hn : Split.table.Nodup := List.Nodup.of_map _ table_spec.2
    have e : ∀ y : List ℕ × List (ℕ × ℕ), ((fronts c).map fun f =>
        if hit y.1 f = true then g (termF y (fronts c) f) else 0).sum =
          ∑ δ ∈ range (min 5 c.length),
          if hit y.1 (frontAt c δ) = true then g (termF y (fronts c) (frontAt c δ)) else 0 := by
      intro y
      conv_lhs => unfold fronts
      rw [List.map_map, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
      rfl
    simp only [e]
    rw [← List.sum_toFinset _ hn, ← sum_product']
    -- each cell gives its word `R = Y Z` and `δ`
    have cell : ∀ x ∈ (Split.cellList c).toFinset, ∃ ps,
      (x.2 ++ Split.cellZ c x.1, ps) ∈ Split.table ∧
        x.1 < min 5 c.length ∧ hit (x.2 ++ Split.cellZ c x.1) (frontAt c x.1) = true ∧
        ∀ a ∈ x.2 ++ Split.cellZ c x.1, a ≤ 3 := by
      intro x hx
      obtain ⟨a1, a2⟩ := List.mem_filter.mp (List.mem_toFinset.mp hx)
      simp only [List.mem_flatMap, List.mem_map, List.mem_range] at a1
      obtain ⟨δ, a3, Y, ⟨r, a4, a5⟩, rfl⟩ := a1
      obtain ⟨a6, a7⟩ := mem_words.mp a5
      simp only [Split.cellOk, Bool.and_eq_true, Bool.not_eq_true'] at a2
      obtain ⟨b1, b2⟩ := a2
      obtain ⟨-, k1, -, k3⟩ := front_split hc (δ := δ) (by omega)
      have b3 : ∀ a ∈ Y ++ Split.cellZ c δ, a ≤ 3 := by
        intro a ha
        rcases List.mem_append.mp ha with ha | ha
        · exact a7 a ha
        · exact k1 a ha
      rw [List.append_assoc] at b1
      obtain ⟨ps, hps⟩ := table_spec.1 _ (by rw [List.length_append]; omega) b3 (sqFree_right b1)
      refine ⟨ps, hps, a3, hit_iff.mpr ⟨by simp, by simp; omega, by simp, ?_⟩, b3⟩
      rintro ⟨c1, c2⟩
      rw [List.length_append, Nat.add_sub_cancel] at c2
      rw [← Bool.not_eq_true, Bool.and_eq_true] at b2
      exact b2 ⟨beq_iff_eq.mpr c1, beq_iff_eq.mpr c2⟩
    choose! ps p1 p2 p3 p4 using cell
    apply sum_le_of_injOn (fun x => ((x.2 ++ Split.cellZ c x.1, ps x), x.1))
      (g := fun x => if hit x.1.1 (frontAt c x.2) = true then
        g (termF x.1 (fronts c) (frontAt c x.2)) else 0)
    · intro x hx
      simp only [mem_product, List.mem_toFinset, mem_range]
      exact ⟨p1 x hx, p2 x hx⟩
    · intro x _ y _ hxy
      obtain ⟨h4, h5⟩ := Prod.mk.inj hxy
      have h4 := (Prod.mk.inj h4).1
      have h5 : x.1 = y.1 := h5
      rw [h5] at h4
      exact Prod.ext h5 (List.append_cancel_right h4)
    · intro x hx
      simp only
      rw [if_pos (p3 x hx)]
      apply le_of_eq
      congr 1
      have h4 : (x.2 ++ Split.cellZ c x.1).length - (Split.cellZ c x.1).length = x.2.length := by
        simp
      unfold termF
      rw [← weight_eq hc hl (p4 x hx) (p1 x hx) (by have := p2 x hx; omega) rfl]
      simp only [frontAt, h4, List.take_left]
    · intro x _
      split
      · exact gn _
      · exact le_rfl

/-! ## All contexts -/

theorem not_good_of_sqHead {r : List ℕ} : ∀ (d : List ℕ) (p : ℕ), 1 ≤ p → r.drop p = d →
    sqHead r d p = true →
    ¬ Good r
  | [], _, _, _, h => by simp [sqHead] at h
  | b :: d, p, hp, hd, h => by
    unfold sqHead at h
    split at h
    · rename_i h1
      obtain ⟨h2, h3, h4⟩ := (pre_spec _ _ _).mp h1
      intro hg
      apply hg [] (r.take p) ((r.drop p).drop p)
      · intro hc
        have := congrArg List.length hc
        rw [List.length_take, List.length_nil] at this; omega
      · rw [List.nil_append]
        conv_lhs => rw [← List.take_append_drop p r, ← List.take_append_drop p (r.drop p)]
        rw [hd, ← h4, List.append_assoc]
    · exact not_good_of_sqHead d (p+1) (by omega) (by rw [← List.drop_drop, hd]; rfl) h

theorem walk_node {d : ℕ} {c : List ℕ} {fr : ℕ} (h : walk d c fr = true) : nodeOk c = true := by
  cases d with
  | zero => exact h
  | succ d => unfold walk at h; exact (Bool.and_eq_true _ _ ▸ h).1

/-- The history read backwards gets names that the program has seen. -/
theorem walk_spec {α : Type} : ∀ (l : List α) (d : ℕ) (c : List ℕ) (fr : ℕ) (e : α → ℕ)
    (K w : List α),
    l.length ≤ d → walk d c fr = true → w.map e = c ++ Split.S7 ++ [3] → (∀ a ∈ w, a ∈ K) →
    (∀ a ∈ K, ∀ b ∈ K, e a = e b → a = b) → (∀ a ∈ K, e a < fr) → Good (l.reverse ++ w) →
    ∃ e' : α → ℕ, (∀ a ∈ K, e' a = e a) ∧ (∀ a ∈ l ++ K, ∀ b ∈ l ++ K, e' a = e' b → a = b) ∧
      (∀ a ∈ l, a ∉ K → fr ≤ e' a) ∧ nodeOk (l.reverse.map e' ++ c) = true
  | [], d, c, fr, e, K, w, _, h, _, _, hi, _, _ =>
    ⟨e, fun _ _ => rfl, by simpa using hi, by simp, by simpa using walk_node h⟩
  | x :: l, 0, _, _, _, _, _, hd, _, _, _, _, _, _ => by simp at hd
  | x :: l, d+1, c, fr, e, K, w, hd, h, hw, hK, hi, hf, hg => by
    unfold walk at h
    obtain ⟨-, h⟩ := Bool.and_eq_true _ _ ▸ h
    have hg' : Good (l.reverse ++ (x :: w)) := by simpa using hg
    -- one step with a name for `x`
    have step : ∀ (e₁ : α → ℕ), (∀ a ∈ K, e₁ a = e a) →
      (∀ a ∈ x :: K, ∀ b ∈ x :: K, e₁ a = e₁ b → a = b) →
        e₁ x ≤ fr → walk d (e₁ x :: c) (if e₁ x = fr then fr+1 else fr) = true ∧
          (x :: w).map e₁ = (e₁ x :: c) ++ Split.S7 ++ [3] := by
      intro e₁ h1 h2 h3
      have hw₁ : (x :: w).map e₁ = e₁ x :: (c ++ Split.S7 ++ [3]) := by
        rw [List.map_cons, ← hw, List.map_congr_left fun a ha => h1 a (hK a ha)]
      refine ⟨?_, hw₁⟩
      have h4 := List.all_eq_true.mp h (e₁ x) (List.mem_range.mpr (by omega))
      rcases (Bool.or_eq_true _ _).mp h4 with h5 | h5
      · exfalso
        refine not_good_of_sqHead _ 1 le_rfl rfl h5 ?_
        rw [← hw₁]
        refine (good_map fun a ha b hb => h2 a ?_ b ?_).mpr hg'.right
        · rcases List.mem_cons.mp ha with rfl | ha
          · simp
          · simp [hK a ha]
        · rcases List.mem_cons.mp hb with rfl | hb
          · simp
          · simp [hK b hb]
      · exact h5
    by_cases hx : x ∈ K
    · have hfx := hf x hx
      obtain ⟨h1, h2⟩ := step e (fun _ _ => rfl) (by
        intro a ha b hb
        have ha' : a ∈ K := by rcases List.mem_cons.mp ha with rfl | h; exacts [hx, h]
        have hb' : b ∈ K := by rcases List.mem_cons.mp hb with rfl | h; exacts [hx, h]
        exact hi a ha' b hb') hfx.le
      rw [if_neg (by omega)] at h1
      obtain ⟨e', a1, a2, a3, a4⟩ := walk_spec l d _ fr e K (x :: w) (by simpa using hd) h1 h2
        (fun a ha => by rcases List.mem_cons.mp ha with rfl | h; exacts [hx, hK a h]) hi hf hg'
      refine ⟨e', a1, ?_, ?_, ?_⟩
      · intro a ha b hb
        have m : ∀ a ∈ x :: l ++ K, a ∈ l ++ K := by
          intro a ha
          rcases List.mem_cons.mp ha with rfl | h
          · exact List.mem_append_right _ hx
          · exact h
        exact a2 a (m a ha) b (m b hb)
      · intro a ha haK
        rcases List.mem_cons.mp ha with rfl | h
        · exact absurd hx haK
        · exact a3 a h haK
      · rw [List.reverse_cons, List.map_append, List.map_singleton, a1 x hx, List.append_assoc]
        exact a4
    · set e₁ := Function.update e x fr with he₁
      have hx₁ : e₁ x = fr := by simp [he₁]
      have hK₁ : ∀ a ∈ K, e₁ a = e a := fun a ha => by
        rw [he₁, Function.update_of_ne]; rintro rfl; exact hx ha
      have hi₁ : ∀ a ∈ x :: K, ∀ b ∈ x :: K, e₁ a = e₁ b → a = b := by
        intro a ha b hb hab
        rcases List.mem_cons.mp ha with rfl | h <;> rcases List.mem_cons.mp hb with rfl | h'
        · rfl
        · rw [hx₁, hK₁ b h'] at hab; have := hf b h'; omega
        · rw [hx₁, hK₁ a h] at hab; have := hf a h; omega
        · rw [hK₁ a h, hK₁ b h'] at hab; exact hi a h b h' hab
      obtain ⟨h1, h2⟩ := step e₁ hK₁ hi₁ hx₁.le
      rw [if_pos hx₁] at h1
      obtain ⟨e', a1, a2, a3, a4⟩ := walk_spec l d _ (fr+1) e₁ (x :: K) (x :: w)
        (by simpa using hd) h1 h2
        (fun a ha => by
          rcases List.mem_cons.mp ha with rfl | h
          · simp
          · simp [hK a h]) hi₁ (fun a ha => by
          rcases List.mem_cons.mp ha with rfl | h
          · omega
          · rw [hK₁ a h]; have := hf a h; omega) hg'
      refine ⟨e', fun a ha => (a1 a (by simp [ha])).trans (hK₁ a ha), ?_, ?_, ?_⟩
      · intro a ha b hb
        have m : ∀ a ∈ x :: l ++ K, a ∈ l ++ x :: K := by
          intro a ha
          simp only [List.cons_append, List.mem_cons, List.mem_append] at ha ⊢
          tauto
        exact a2 a (m a ha) b (m b hb)
      · intro a ha haK
        by_cases hax : a = x
        · rw [hax, a1 x (by simp), hx₁]
        · rcases List.mem_cons.mp ha with h | h
          · exact absurd h hax
          · have := a3 a h (by simp [hax, haK]); omega
      · rw [List.reverse_cons, List.map_append, List.map_singleton, a1 x (by simp),
          List.append_assoc]
        exact a4

theorem walk_all : walk 4 [4] 5 = true := by
  have h : ∀ x < 6, (sqHead (x :: ([4] ++ Split.S7 ++ [3])) ([4] ++ Split.S7 ++ [3]) 1 ||
      walk 3 (x :: [4]) (if x = 5 then 5+1 else 5)) = true := by
    intro x hx
    rw [Bool.or_eq_true]
    interval_cases x
    · exact Or.inr ctx_ok0
    · exact Or.inr ctx_ok1
    · exact Or.inr ctx_ok2
    · exact Or.inr ctx_ok3
    · exact Or.inl (by decide)
    · exact Or.inr ctx_ok5
  unfold walk
  rw [Bool.and_eq_true]
  exact ⟨ctx_ok, List.all_eq_true.mpr fun x hx => h x (List.mem_range.mp hx)⟩

/-- What an edge after `0102010` keeps. -/
theorem seven_fits {α : Type} [Nonempty α] (I : FeeInput) {choices : List α → Finset α}
    {n : ℕ} {u G : List α}
    {z o : α} {E : α → ℕ} (hg : Good (u ++ [z])) (hz : z ∉ suf 4 u)
    (hu : suf 4 u = G ++ o :: suf 3 u)
    (ho : o ∉ suf 3 u) (hE : ∀ a ∈ suf 4 u, ∀ b ∈ suf 4 u, E a = E b → a = b)
    (hS : (suf 3 u).map E = [1, 2, 1, 3, 1, 2, 1]) (hEo : E o = 0) :
    ∃ row, ((G.drop (G.length - 4)).map E, row) ∈ ctxRows ∧
      Fits (n - (u.length+1)) 7 (kept (Fin 4) choices n (u ++ [z])) row := by
  set S := suf 3 u with hSdef
  have hSlen : S.length = 7 := by simpa using congrArg List.length hS
  have hSmem : ∀ a ∈ S, 1 ≤ E a ∧ E a ≤ 3 := by
    intro a ha
    have := List.mem_map_of_mem (f := E) ha
    rw [hS] at this
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this; omega
  have hS4 : ∀ a ∈ S, a ∈ suf 4 u := fun a ha => by rw [hu]; simp [ha]
  have ho4 : o ∈ suf 4 u := by rw [hu]; simp
  have hzS : z ∉ S := fun h => hz (hS4 z h)
  have hzo : z ≠ o := by rintro rfl; exact hz ho4
  -- the last block of four letters has no other letters
  have h4 : ∀ a ∈ suf 4 u, a = o ∨ a ∈ S := by
    intro a ha
    by_contra hc
    push Not at hc
    have h1 : insert (E a) {0, 1, 2, 3} ⊆ (suf 4 u).toFinset.image E := by
      intro x hx
      have h2 : ∀ y ∈ S.map E, y ∈ (suf 4 u).toFinset.image E := by
        intro y hy
        obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hy
        exact mem_image_of_mem _ (List.mem_toFinset.mpr (hS4 b hb))
      rw [hS] at h2
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact mem_image_of_mem _ (List.mem_toFinset.mpr ha)
      · rw [← hEo]; exact mem_image_of_mem _ (List.mem_toFinset.mpr ho4)
      · exact h2 1 (by simp)
      · exact h2 2 (by simp)
      · exact h2 3 (by simp)
    have h3 : E a ∉ ({0, 1, 2, 3} : Finset ℕ) := by
      intro h
      have h2 : E a = 0 ∨ E a ∈ S.map E := by
        rw [hS]; simp only [mem_insert, mem_singleton] at h; simp; tauto
      rcases h2 with h2 | h2
      · exact hc.1 (hE a ha o ho4 (h2.trans hEo.symm))
      · obtain ⟨b, hb, hab⟩ := List.mem_map.mp h2
        exact hc.2 (hE b (hS4 b hb) a ha hab ▸ hb)
    have h5 := (card_le_card h1).trans (card_image_le.trans (suf_card 4 u))
    rw [card_insert_of_notMem h3] at h5
    simp at h5
  obtain ⟨X, hX⟩ := suf_suffix 4 u
  rw [hu] at hX
  set C := (X ++ G).drop ((X ++ G).length - 4) with hC
  have hctx : ctxOf u = C ++ [o] := by
    unfold ctxOf
    rw [← hSdef]
    have h1 : u.take (u.length - S.length) = X ++ G ++ [o] := by
      have : u = (X ++ G ++ [o]) ++ S := by rw [← hX]; simp
      conv_lhs => rw [this]
      rw [List.length_append, Nat.add_sub_cancel, List.take_left]
    simp only [h1]
    rw [show (X ++ G ++ [o]).length - 5 = (X ++ G).length - 4 by
      rw [List.length_append (as := X ++ G), List.length_singleton]; omega]
    rw [List.drop_append_of_le_length (by omega)]
  set e₀ : α → ℕ := fun a => if a = z then 3 else if a = o then 4 else E a - 1 with he₀
  have e0z : e₀ z = 3 := by simp [he₀]
  have e0o : e₀ o = 4 := by simp [he₀, hzo.symm]
  have e0S : ∀ a ∈ S, e₀ a = E a - 1 := by
    intro a ha
    simp only [he₀]
    rw [if_neg (fun h : a = z => hzS (h ▸ ha)), if_neg (fun h : a = o => ho (h ▸ ha))]
  have e0map : S.map e₀ = Split.S7 := by
    rw [List.map_congr_left e0S, show (fun a => E a - 1) = (fun x => x - 1) ∘ E from rfl,
      ← List.map_map, hS]
    rfl
  set K := [o] ++ S ++ [z] with hK
  have hKmem : ∀ a ∈ K, a = o ∨ a ∈ S ∨ a = z := by
    intro a ha; simp only [hK, List.mem_append, List.mem_singleton] at ha; tauto
  have hgu : Good (C ++ K) := by
    have : u ++ [z] = (X ++ G).take ((X ++ G).length - 4) ++ (C ++ K) := by
      rw [hC, hK, ← hX]
      conv_lhs => rw [show X ++ (G ++ o :: S) ++ [z] = (X ++ G) ++ ([o] ++ S ++ [z]) by simp]
      conv_lhs => rw [← List.take_append_drop ((X ++ G).length - 4) (X ++ G)]
      rw [List.append_assoc]
    rw [this] at hg
    exact hg.right
  obtain ⟨e, a1, a2, a3, a4⟩ := walk_spec C.reverse 4 [4] 5 e₀ K K
    (by rw [List.length_reverse, hC, List.length_drop]; omega) walk_all
    (by rw [hK, List.map_append, List.map_append, e0map]; simp [e0z, e0o]) (fun _ h => h) (by
      intro a ha b hb hab
      rcases hKmem a ha with rfl | h | rfl <;> rcases hKmem b hb with rfl | h' | rfl
      · rfl
      · rw [e0o, e0S b h'] at hab; have := hSmem b h'; omega
      · rw [e0o, e0z] at hab; omega
      · rw [e0o, e0S a h] at hab; have := hSmem a h; omega
      · rw [e0S a h, e0S b h'] at hab
        have := hSmem a h; have := hSmem b h'
        exact hE a (hS4 a h) b (hS4 b h') (by omega)
      · rw [e0z, e0S a h] at hab; have := hSmem a h; omega
      · rw [e0o, e0z] at hab; omega
      · rw [e0z, e0S b h'] at hab; have := hSmem b h'; omega
      · rfl) (by
      intro a ha
      rcases hKmem a ha with rfl | ha | rfl
      · rw [e0o]; omega
      · rw [e0S a ha]; have := hSmem a ha; omega
      · rw [e0z]; omega) (by rw [List.reverse_reverse]; exact hgu)
  rw [List.reverse_reverse] at a4
  have eo : e o = 4 := (a1 o (by simp [hK])).trans e0o
  have ez : e z = 3 := (a1 z (by simp [hK])).trans e0z
  have eS : ∀ a ∈ S, e a = E a - 1 := fun a ha => (a1 a (by simp [hK, ha])).trans (e0S a ha)
  have emap : S.map e = Split.S7 := by
    rw [← e0map]; exact List.map_congr_left fun a ha => a1 a (by simp [hK, ha])
  have hcm : (ctxOf u).map e = C.map e ++ [4] := by
    rw [hctx, List.map_append, List.map_singleton, eo]
  have hnames : EdgeNames u z e := by
    refine ⟨emap, ez, ?_⟩
    have m : ∀ a ∈ ctxOf u ++ suf 3 u ++ [z], a ∈ C.reverse ++ K := by
      intro a ha
      rw [hctx, ← hSdef] at ha
      simp only [hK, List.mem_append, List.mem_singleton, List.mem_reverse] at ha ⊢
      tauto
    exact fun a ha b hb => a2 a (m a ha) b (m b hb)
  have hClen : C.length ≤ 4 := by rw [hC, List.length_drop]; omega
  have hlen : ((ctxOf u).map e).length ≤ 5 := by
    rw [hcm, List.length_append, List.length_map, List.length_singleton]; omega
  obtain ⟨row, ts, b1, b2, b3, b4⟩ := node_spec (c := (ctxOf u).map e) ⟨_, hcm⟩ hlen
    (by rw [hcm]; exact a4)
  -- the key
  have hkey : keyOf ((ctxOf u).map e) = (G.drop (G.length - 4)).map E := by
    rw [hcm]
    unfold keyOf
    rw [List.dropLast_concat, ← List.map_reverse]
    have hG : ∀ a ∈ G, (e a ≠ 3 ∧ e a ≤ 4) ∧ (if e a = 4 then 0 else e a + 1) = E a := by
      intro a ha
      rcases h4 a (by rw [hu]; simp [ha]) with rfl | h
      · rw [eo, hEo]; simp
      · rw [eS a h]; have := hSmem a h
        refine ⟨by omega, ?_⟩
        rw [if_neg (by omega)]; omega
    have hsplit : ∃ X', C = X' ++ G.drop (G.length - 4) ∧ ∀ a, X'.getLast? = some a →
      a ∉ suf 4 u ∧ a ∈ C := by
      rcases Nat.lt_or_ge G.length 4 with h | h
      · refine ⟨X.drop (X.length - (4 - G.length)), ?_, ?_⟩
        · rw [hC, show G.length - 4 = 0 by omega, List.drop_zero,
            show (X ++ G).length - 4 = X.length - (4 - G.length) by rw [List.length_append]; omega,
            List.drop_append_of_le_length (by omega)]
        · intro a ha
          obtain ⟨A, hA⟩ : ∃ A, X.drop (X.length - (4 - G.length)) = A ++ [a] := by
            rw [List.getLast?_eq_some_iff] at ha; exact ha
          refine ⟨fun h5 => ?_, ?_⟩
          · -- otherwise the block would be longer
            have h6 : a :: suf 4 u <:+ u := by
              refine ⟨X.take (X.length - (4 - G.length)) ++ A, ?_⟩
              conv_rhs => rw [← hX, ← List.take_append_drop (X.length - (4 - G.length)) X, hA]
              rw [hu]; simp
            have h7 := suf_max h6 (m := 4) (by
              rw [List.toFinset_cons, insert_eq_of_mem (List.mem_toFinset.mpr h5)]
              exact suf_card 4 u)
            have := h7.length_le
            simp at this
          · rw [hC,
              show (X ++ G).length - 4 = X.length - (4 - G.length) by
                rw [List.length_append]; omega,
              List.drop_append_of_le_length (by omega), hA]
            simp
      · refine ⟨[], ?_, by simp⟩
        rw [hC, List.nil_append, List.length_append,
          show X.length + G.length - 4 = X.length + (G.length - 4) by omega,
          ← List.drop_drop, List.drop_left]
    obtain ⟨X', hX', hlast⟩ := hsplit
    rw [hX', List.reverse_append, List.map_append, List.takeWhile_append_of_pos]
    · have hstop : (X'.reverse.map e).takeWhile (fun x => !Nat.beq x 3 && Nat.ble x 4) = [] := by
        rcases List.eq_nil_or_concat X' with h | ⟨A, a, h⟩
        · rw [h]; rfl
        · obtain ⟨h5, h6⟩ := hlast a (by rw [h]; simp)
          rw [h]
          simp only [List.concat_eq_append, List.reverse_append, List.reverse_cons,
            List.reverse_nil,
            List.nil_append, List.singleton_append, List.map_cons]
          apply List.takeWhile_cons_of_neg
          simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.ble_eq, not_and, not_le]
          intro h7
          have h8 : a ≠ z := by rintro rfl; rw [ez] at h7; simp at h7
          have h9 : a ∉ K := by
            intro h
            rcases hKmem a h with rfl | h | h
            · exact h5 ho4
            · exact h5 (hS4 a h)
            · exact h8 h
          have := a3 a (List.mem_reverse.mpr h6) h9
          omega
      rw [hstop, List.append_nil, List.map_reverse, List.map_reverse, List.map_reverse,
        List.reverse_reverse, List.map_map]
      apply List.map_congr_left
      intro a ha
      exact (hG a (List.mem_of_mem_drop ha)).2
    · intro x hx
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
      obtain ⟨⟨h5, h6⟩, -⟩ := hG a (List.mem_of_mem_drop (List.mem_reverse.mp ha))
      simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.ble_eq]
      refine ⟨?_, h6⟩
      rw [← Bool.not_eq_true]; exact fun h => h5 (Nat.eq_of_beq_eq_true h)
  rw [hkey] at b1
  refine ⟨row, b1, ?_⟩
  -- the costs
  set j := n - (u.length + 1) with hj
  have k1 := kept_seven (n := n) (choices := choices) (β := Fin 4) (Fintype.card_fin 4) hnames
  have k2 := keep_vals I (S := S) (z := z) (j := j) (ρ := 5) (row := rowW [0, 1, 0, 2, 0, 1, 0, 3])
    (by norm_num)
    fun m hm => by
      have := cost_exact I (x := S ++ [z]) (by simp) (f := e) (by
        have m : ∀ a ∈ S ++ [z], a ∈ C.reverse ++ K := by
          intro a ha
          simp only [hK, List.mem_append, List.mem_singleton, List.mem_reverse] at ha ⊢
          tauto
        exact fun a ha b hb => a2 a (m a ha) b (m b hb)) (by
        intro a ha
        rcases List.mem_append.mp ha with ha | ha
        · rw [eS a ha]; have := hSmem a ha; omega
        · rw [List.mem_singleton.mp ha, ez]) j S.length (e := m + 2) (by omega)
      rwa [List.map_append, emap, List.map_singleton, ez] at this
  rw [hSlen] at k2
  have k3 := b4 (termVal j 7) (fun e row => by rw [termVal_mul]; simp) (termVal_nonneg j 7)
  have hM : (0:ℝ) ≤ 64 * (D * D) := by positivity
  apply fits_of_sums (rest := keepRest) (ts := keepTerms 5 (rowW [0, 1, 0, 2, 0, 1, 0, 3]) ++ ts)
  · intro κ hκ
    have h1 := aboveBase_spec _ _ _ 0 b2 κ (by rw [wide_length]; exact hκ)
    have h2 := base_ok κ hκ
    rw [Nat.zero_add, sumT_eq] at h1
    rw [sumT_eq] at h2 ⊢
    rw [List.map_append, List.sum_append]
    omega
  · intro t ht
    rcases List.mem_append.mp ht with ht | ht
    · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp ht
      have := List.mem_range.mp hk
      simp only; omega
    · exact b3 t ht
  · have k4 := mul_le_mul_of_nonneg_right k1 hM
    refine k4.trans ?_
    unfold vals at k2 ⊢
    rw [List.map_append, List.sum_append, add_mul]
    have k5 : (∑ x ∈ (Split.cellList ((ctxOf u).map e)).toFinset,
      (Split.weight ((ctxOf u).map e) x : ℝ) / 64 *
        costAt (Fin 4) j (9 + x.1 + 2 * x.2.length) (Split.S7 ++ 3 :: x.2)) * (64 * (D * D)) ≤
        (ts.map (termVal j 7)).sum := by
      refine le_trans ?_ k3
      rw [sum_mul]
      apply sum_le_sum
      intro x hx
      obtain ⟨c1, -⟩ := List.mem_filter.mp (List.mem_toFinset.mp hx)
      simp only [List.mem_flatMap, List.mem_map, List.mem_range] at c1
      obtain ⟨δ, c3, Y, ⟨r, c4, c5⟩, rfl⟩ := c1
      obtain ⟨c6, c7⟩ := mem_words.mp c5
      have h5 := cost_exact I (x := Split.S7 ++ 3 :: Y) (by simp) (f := id) (fun _ _ _ _ h => h) (by
        intro a ha
        rcases List.mem_append.mp ha with ha | ha
        · simp only [Split.S7, List.mem_cons, List.not_mem_nil, or_false] at ha
          simp only [id]; omega
        · rcases List.mem_cons.mp ha with rfl | ha
          · simp
          · exact c7 a ha) j 7 (e := 2 + δ + 2 * Y.length) (by omega)
      rw [List.map_id, show 7 + (2 + δ + 2 * Y.length) = 9 + δ + 2 * Y.length by omega] at h5
      simp only
      rw [termVal_mul]
      have h6 := mul_le_mul_of_nonneg_left h5
        (Nat.cast_nonneg (α := ℝ) (Split.weight ((ctxOf u).map e) (δ, Y)))
      linarith
    linarith

end LargeLists.Check
