module

public import FourLists.Payers
public import FourLists.Split.Share

/-!
# The share of the second payer after `0102010`

`theta` reads the share from the table. It depends only on which letters are equal, so it can be
computed with any names of the letters (`theta_eq`). A missing entry gives the share 0, so nothing
has to be proved about the completeness of the table.
-/

@[expose] public section

namespace LargeLists

open scoped Classical

variable {α : Type}

namespace Parts

/-- The last five letters before `S`, or all of them. -/
noncomputable def ctx (d : Parts α) : List α :=
  let front := d.u.take (d.u.length - d.S.length)
  front.drop (front.length - 5)

/-- `r = |Y|` and `δ = |B| - |S| - 1` give the cell of the square. -/
noncomputable def δ (d : Parts α) : ℕ := d.B.length - d.S.length - 1

/-- Names for the letters: 0, 1, 2 in `S`, then 3 for `z`, 4 for `t` and 5 for all others. -/
noncomputable def name (d : Parts α) (x : α) : ℕ :=
  if d.S[0]? = some x then 0 else if d.S[1]? = some x then 1 else if d.S[3]? = some x then 2
  else if x = d.z then 3 else if x = d.t then 4 else 5

end Parts

/-- The part of the cost that the second payer takes in the row `split`. -/
noncomputable def theta (d : Parts α) : ℝ :=
  Split.share (d.ctx.map d.name) ((d.Y ++ d.Z).map d.name) (d.name d.t) d.Y.length d.δ / 64

theorem theta_mem (d : Parts α) : 0 ≤ theta d ∧ theta d ≤ 1 := by
  unfold theta
  constructor
  · positivity
  · rw [div_le_one (by norm_num)]
    exact_mod_cast Nat.min_le_left _ _

theorem Split.packed_mem (R : List ℕ) (m : ℕ) : Split.packed R m = 0 ∨
    ∃ row, (R, row) ∈ Split.table ∧ (m, Split.packed R m) ∈ row := by
  unfold Split.packed
  split
  · exact Or.inl rfl
  · rename_i x hx
    split
    · exact Or.inl rfl
    · rename_i y hy
      right
      have h1 := List.find?_some hx
      have h2 := List.find?_some hy
      simp only [beq_iff_eq] at h1 h2
      refine ⟨x.2, ?_, ?_⟩
      · rw [← h1]; exact List.mem_of_find?_eq_some hx
      · rw [← h2]; exact List.mem_of_find?_eq_some hy

/-! ## Independence of the names -/

-- the table is never evaluated below
attribute [local irreducible] Split.packed

/-- `e` names the letters of `S` and `z` as in the table, and tells the letters of `S z t` apart
from all others that matter. -/
structure TableNames (d : Parts α) (e : α → ℕ) : Prop where
  S : d.S.map e = [0, 1, 0, 2, 0, 1, 0]
  z : e d.z = 3
  inj : ∀ x ∈ d.ctx ++ d.S ++ [d.z, d.t], ∀ y ∈ d.S ++ [d.z, d.t], e x = e y → x = y

theorem isPrefixOf_map {e : α → ℕ} (P X : List α)
    (h : ∀ x ∈ X, ∀ y ∈ P, e x = e y → x = y) :
    (P.map e).isPrefixOf (X.map e) = true ↔ P <+: X := by
  induction P generalizing X with
  | nil => simp
  | cons p P ih =>
    cases X with
    | nil => simp
    | cons x X =>
      have h1 := ih X fun x hx y hy => h x (by simp [hx]) y (by simp [hy])
      have h2 : e p = e x ↔ p = x :=
        ⟨fun h3 => (h x (by simp) p (by simp) h3.symm).symm, fun h3 => by rw [h3]⟩
      simp only [List.map_cons, List.isPrefixOf, Bool.and_eq_true, beq_iff_eq, h1, h2,
        List.cons_prefix_cons]

section
variable {w : List α} {d : Parts α}

theorem name_tableNames (h : IsParts w d) (h7 : Seven d.S) : TableNames d d.name := by
  obtain ⟨a, b, c, hS⟩ := h7
  obtain ⟨o, -, -, -, k4, k5⟩ := h.split_u
  have ht := h.new
  rw [hS] at k4 k5 ht
  obtain ⟨n1, n2, n3⟩ := ne_of_seven k5
  simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false, not_or] at k4 ht
  obtain ⟨z1, z2, -, z3, -⟩ := k4
  obtain ⟨⟨t1, t2, -, t3, -⟩, t4⟩ := ht
  have hn : ∀ x, d.name x = if a = x then 0 else if b = x then 1 else if c = x then 2
      else if x = d.z then 3 else if x = d.t then 4 else 5 := by
    intro x; unfold Parts.name; rw [hS]; simp
  have ea : d.name a = 0 := by rw [hn]; simp
  have eb : d.name b = 1 := by rw [hn]; simp [n1]
  have ec : d.name c = 2 := by rw [hn]; simp [n2, n3]
  have ez : d.name d.z = 3 := by rw [hn]; simp [Ne.symm z1, Ne.symm z2, Ne.symm z3]
  have et : d.name d.t = 4 := by rw [hn]; simp [Ne.symm t1, Ne.symm t2, Ne.symm t3, t4]
  refine ⟨by rw [hS]; simp [ea, eb, ec], ez, fun x _ y hy hxy => ?_⟩
  have hy' : y = a ∨ y = b ∨ y = c ∨ y = d.z ∨ y = d.t := by
    rw [hS] at hy
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with (q | q | q | q | q | q | q) | q | q <;> simp [q]
  rw [hn x] at hxy
  rcases hy' with rfl | rfl | rfl | rfl | rfl
  · rw [ea] at hxy; split_ifs at hxy; symm; assumption
  · rw [eb] at hxy; split_ifs at hxy <;> first | omega | (symm; assumption)
  · rw [ec] at hxy; split_ifs at hxy <;> first | omega | (symm; assumption)
  · rw [ez] at hxy; split_ifs at hxy <;> omega
  · rw [et] at hxy; split_ifs at hxy <;> omega

/-- Membership in a group, without names. -/
theorem inGroup_iff (h : IsParts w d) {e : α → ℕ} (he : TableNames d e) (r δ : ℕ) :
    Split.inGroup (d.ctx.map e) ((d.Y ++ d.Z).map e) (e d.t) r δ = true ↔
      δ + 1 ≤ d.ctx.length ∧ r ≤ (d.Y ++ d.Z).length ∧ (d.Y ++ d.Z).length ≤ r + δ ∧ r + δ ≤ 4 ∧
      (d.Y ++ d.Z).drop r ++ [d.t] <+: d.ctx.drop (d.ctx.length - (δ + 1)) ∧
      ¬ ((d.Y ++ d.Z).map e = [2, 3] ∧ r + δ = 2) := by
  have h1 : ((d.Y ++ d.Z).map e).drop r ++ [e d.t] = ((d.Y ++ d.Z).drop r ++ [d.t]).map e := by
    simp [List.map_drop]
  have h2 := isPrefixOf_map (e := e) ((d.Y ++ d.Z).drop r ++ [d.t])
    (d.ctx.drop (d.ctx.length - (δ + 1))) (by
      intro x hx y hy
      refine he.inj x (by simp [List.mem_of_mem_drop hx]) y ?_
      rcases List.mem_append.mp hy with hy | hy
      · have := h.old y (List.mem_of_mem_drop hy)
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at this ⊢
        tauto
      · rw [List.mem_singleton.mp hy]; simp)
  unfold Split.inGroup
  rw [h1, List.length_map, List.length_map, ← List.map_drop]
  simp only [Bool.and_eq_true, Nat.ble_eq, h2, Bool.not_eq_true', Bool.and_eq_false_iff,
    beq_eq_false_iff_ne, and_assoc, not_and_or, ne_eq]

theorem map_eq (h : IsParts w d) {e e' : α → ℕ} (he : TableNames d e) (he' : TableNames d e') :
    (d.Y ++ d.Z).map e = (d.Y ++ d.Z).map e' := by
  apply List.map_congr_left
  intro x hx
  rcases List.mem_append.mp (h.old x hx) with hx | hx
  · exact List.map_inj_left.mp (he.S.trans he'.S.symm) x hx
  · rw [List.mem_singleton.mp hx, he.z, he'.z]

/-- The share can be computed with any names of the letters. -/
theorem theta_eq (h : IsParts w d) (h7 : Seven d.S) {e : α → ℕ} (he : TableNames d e) :
    theta d = Split.share (d.ctx.map e) ((d.Y ++ d.Z).map e) (e d.t) d.Y.length d.δ / 64 := by
  have hn := name_tableNames h h7
  have h1 := map_eq h he hn
  have h2 : ∀ r δ, Split.inGroup (d.ctx.map d.name) ((d.Y ++ d.Z).map d.name) (d.name d.t) r δ =
      Split.inGroup (d.ctx.map e) ((d.Y ++ d.Z).map e) (e d.t) r δ := by
    intro r δ
    rw [Bool.eq_iff_iff, inGroup_iff h hn, inGroup_iff h he, h1]
  unfold theta Split.share Split.mask
  simp only [h2]
  rw [h1]

/-- The square itself belongs to its group. -/
theorem inGroup_of_split (h : IsParts w d) (hr : d.row = .split) {e : α → ℕ}
    (he : TableNames d e) :
    Split.inGroup (d.ctx.map e) ((d.Y ++ d.Z).map e) (e d.t) d.Y.length d.δ = true := by
  obtain ⟨⟨a, b, c, hS⟩, hs, -, hl⟩ := size_of_split hr
  obtain ⟨o, k1, k2, k3, k4, k5⟩ := h.split_u
  obtain ⟨A, h1, h2, h3⟩ := h.second_copy k1
  have hlen := h.len
  have hδ : d.δ = A.length := h2.symm
  have hB : d.B.length = d.S.length + 1 + A.length := by rw [h1]; simp; omega
  have hs' : d.Y.length + A.length ≤ 4 := by rw [h2]; exact hs
  have hZ : d.Z.length ≤ A.length := by omega
  -- the letters before `S` that belong to `B`
  obtain ⟨x, hx⟩ := h.dec.suffix
  have hu : d.u = (x ++ (A ++ [o])) ++ d.S := by rw [← hx, h1]; simp
  have hf : d.u.take (d.u.length - d.S.length) = x ++ (A ++ [o]) := by
    conv_lhs => rw [hu]
    rw [List.length_append, Nat.add_sub_cancel, List.take_left']
    rfl
  have hc : d.ctx = (x ++ (A ++ [o])).drop ((x ++ (A ++ [o])).length - 5) := by
    unfold Parts.ctx; rw [hf]
  have hcl : d.ctx.length = min 5 (x.length + (A.length + 1)) := by rw [hc]; simp; omega
  have hd : d.ctx.drop (d.ctx.length - (A.length + 1)) = A ++ [o] := by
    rw [hcl, hc, List.drop_drop]
    apply List.drop_left'
    simp; omega
  have hp : d.Z ++ [d.t] <+: A ++ [o] := by
    apply List.prefix_of_prefix_length_le (l₃ := A ++ o :: (d.S ++ d.z :: d.Y))
    · rw [h3]; exact ⟨d.R, by simp⟩
    · exact ⟨d.S ++ d.z :: d.Y, by simp⟩
    · simpa using hZ
  rw [inGroup_iff h he, hδ, hd]
  refine ⟨by omega, by simp, by simp; omega, hs', by rw [List.drop_left]; exact hp, ?_⟩
  rintro ⟨h4, h5⟩
  apply hl
  have h6 := congrArg List.length h4
  simp only [List.length_map, List.length_append, List.length_cons, List.length_nil] at h6
  have h7 : d.Z ++ [d.t] = A ++ [o] := hp.eq_of_length (by simp; omega)
  have h8 : d.t = o := by simpa using (List.append_inj' h7 rfl).2
  refine ⟨⟨a, b, c, hS, ?_⟩, by rw [h8]; exact k1, by omega⟩
  have hec : e c = 2 := by have := he.S; rw [hS] at this; simp at this; exact this.2.2.2.1
  have hcS : c ∈ d.S := by rw [hS]; simp
  have hinj : ∀ p ∈ d.Y ++ d.Z, ∀ q ∈ d.S ++ [d.z, d.t], e p = e q → p = q := by
    intro p hp' q hq
    refine he.inj p ?_ q hq
    have := h.old p hp'
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at this ⊢
    tauto
  generalize d.Y ++ d.Z = E at h4 hinj
  rcases E with _ | ⟨p, _ | ⟨q, _ | ⟨s, E⟩⟩⟩ <;> simp at h4
  rw [hinj p (by simp) c (by simp [hcS]) (h4.1.trans hec.symm),
    hinj q (by simp) d.z (by simp) (h4.2.trans he.z.symm)]

/-- Squares with the same second payer have the same group. -/
theorem same_group {w' : List α} {d' : Parts α} (h : IsParts w d) (h' : IsParts w' d')
    (hv : d.v = d'.v) (ht : d.t = d'.t) :
    d.ctx = d'.ctx ∧ d.Y ++ d.Z = d'.Y ++ d'.Z ∧ d.name = d'.name := by
  obtain ⟨h1, h2, h3⟩ := h.last_fresh h'.dec.fresh h'.old (hv.trans h'.v_eq)
  have hS : d.S = d'.S := by unfold Parts.S; rw [h1]
  refine ⟨by unfold Parts.ctx; rw [h1, hS], h3, ?_⟩
  funext x
  unfold Parts.name
  rw [hS, h2, ht]

end

end LargeLists
