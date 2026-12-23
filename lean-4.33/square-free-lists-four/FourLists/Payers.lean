module

public import LargeLists.Main

/-!
# Who pays for an invalid word over lists of four letters

An invalid word `w = u z Y B z Y` has a first payer `u z` and a second payer `v t`
(`Dec`, `Second`). `row` chooses who pays, `pay` the weights; `payers` and `share` have the form
that `countFrom_of_weights` expects. The weight `θ` of the second payer in the case `split` is a
parameter. The word lemmas say which edges are fresh, how many letters follow them, and which
charges can meet at one edge.
-/

@[expose] public section

namespace LargeLists

open Finset
open scoped Classical

variable {α : Type}

/-- The parts of an invalid word: `w = u z Y B z Y` and `w = v t R`, where `v = u z Y Z`. -/
structure Parts (α : Type) where
  (u : List α) (z : α) (Y B v : List α) (t : α) (Z R : List α)

structure IsParts (w : List α) (d : Parts α) : Prop where
  dec : Dec 4 w d.u d.z d.Y d.B
  sec : Second 4 d.v d.t d.u d.z d.Y d.B d.Z d.R
  eq : w = d.v ++ d.t :: d.R

/-- The word has type `0121`. -/
def Half (S : List α) : Prop := ∃ a b c, S = [a, b, c, b]

/-- The word has type `0102010`. -/
def Seven (S : List α) : Prop := ∃ a b c, S = [a, b, a, c, a, b, a]

inductive Row | first | half | second | third | fourth | split

namespace Parts

/-- The last three-letter block before the first payer. -/
noncomputable def S (d : Parts α) : List α := suf 3 d.u

/-- The last three-letter block before the second payer. -/
noncomputable def U (d : Parts α) : List α := suf 3 d.v

/-- `r + δ`, where `r = |Y|` and `δ = |B| - |S| - 1`. -/
noncomputable def size (d : Parts α) : ℕ := d.Y.length + (d.B.length - d.S.length - 1)

/-- The two exceptional squares after `0102010` for which the second fresh edge after `v t` pays. -/
def Late (d : Parts α) : Prop :=
  (∃ a b c, d.S = [a, b, a, c, a, b, a] ∧ d.Y ++ d.Z = [c, d.z]) ∧ d.t :: d.S <:+ d.u ∧
    d.B.length = d.S.length + 1 + d.Z.length

/-- The payment rule. -/
noncomputable def row (d : Parts α) : Row :=
  if Seven d.S then
    if 5 ≤ d.size ∨ Dead d.U then .first else if d.Late then .fourth else .split
  else if Half d.S then if d.size = 0 then .half else .first
  else if d.S.length ≤ 4 then .first
  else if Dead d.S then
    if 5 ≤ d.size then .first else if ¬ Dead d.U then .second
    else if d.B.length = d.S.length + 2 + d.Z.length then .third else .first
  else if d.size = 0 ∨ d.size ≤ 1 ∧ 10 ≤ d.S.length ∧
      (d.S.toFinset.filter fun y => Good (d.S ++ [y])).card = 1 then .second
  else .first

/-- The first payer, the second payer, and the next two edges on the path to `w`. -/
def edge (d : Parts α) : Fin 4 → List α :=
  ![d.u ++ [d.z], d.v ++ [d.t], d.v ++ d.t :: d.R.take 1, d.v ++ d.t :: d.R.take 2]

end Parts

/-- The weights of the four edges. -/
noncomputable def pay (θ : ℝ) : Row → Fin 4 → ℝ
  | .first => ![1, 0, 0, 0]
  | .half => ![1/2, 1/2, 0, 0]
  | .second => ![0, 1, 0, 0]
  | .third => ![0, 0, 1, 0]
  | .fourth => ![0, 0, 0, 1]
  | .split => ![1 - θ, θ, 0, 0]

noncomputable def parts [Nonempty α] (w : List α) : Parts α :=
  haveI : Nonempty (Parts α) := 
    ⟨⟨[], Classical.arbitrary α, [], [], [], Classical.arbitrary α, [], []⟩⟩
  Classical.epsilon (IsParts w)

/-- The edges with a positive weight. -/
noncomputable def payers [Nonempty α] (θ : Parts α → ℝ) (w : List α) : Finset (List α) :=
  (univ.filter fun i => pay (θ (parts w)) (parts w).row i ≠ 0).image (parts w).edge

noncomputable def share [Nonempty α] (θ : Parts α → ℝ) (w p : List α) : ℝ :=
  ∑ i ∈ univ.filter (fun i => (parts w).edge i = p), pay (θ (parts w)) (parts w).row i

/-! ## Weights -/

theorem pay_nonneg {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (c : Row) (i : Fin 4) : 0 ≤ pay θ c i := by
  cases c <;> fin_cases i <;> simp [pay] <;> linarith

theorem sum_pay (θ : ℝ) (c : Row) : ∑ i, pay θ c i = 1 := by
  cases c <;> simp [pay, Fin.sum_univ_four]; norm_num

theorem share_nonneg [Nonempty α] {θ : Parts α → ℝ} (h : ∀ d, 0 ≤ θ d ∧ θ d ≤ 1) (w p : List α) :
    0 ≤ share θ w p :=
  sum_nonneg fun i _ => pay_nonneg (h _).1 (h _).2 _ i

theorem share_of_not_mem [Nonempty α] {θ : Parts α → ℝ} {w p : List α} (h : p ∉ payers θ w)
    {i : Fin 4} (hi : (parts w).edge i = p) : pay (θ (parts w)) (parts w).row i = 0 := by
  by_contra hne
  exact h (mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, hne⟩, hi⟩)

theorem sum_share [Nonempty α] (θ : Parts α → ℝ) (w : List α) :
    ∑ p ∈ payers θ w, share θ w p = 1 := by
  rw [← sum_pay (θ (parts w)) (parts w).row]
  unfold share
  simp only [sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_ite_eq]
  split
  · rfl
  · rename_i h
    exact (share_of_not_mem h rfl).symm

/-! ## Words on two and three letters -/

theorem not_sq_one {s : List α} (h : Good s) {i : ℕ} (hi : i + 1 < s.length) : s[i]? ≠ s[i+1]? := by
  intro he
  refine (good_iff _).mp h i 1 ⟨by omega, by omega, fun j hj => ?_⟩
  obtain rfl : j = 0 := by omega
  simpa using he

theorem not_sq_two {s : List α} (h : Good s) {i : ℕ} (hi : i + 3 < s.length)
    (h0 : s[i]? = s[i+2]?) (h1 : s[i+1]? = s[i+3]?) : False := by
  refine (good_iff _).mp h i 2 ⟨by omega, by omega, fun j hj => ?_⟩
  obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
  · simpa using h0
  · simpa [add_assoc] using h1

/-- A square-free word on two letters has at most three letters. -/
theorem length_le_three {s : List α} (h : Good s) (hc : s.toFinset.card ≤ 2) : s.length ≤ 3 := by
  by_contra hn
  rcases s with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨e, l⟩⟩⟩⟩ <;> simp at hn
  have h1 := not_sq_one h (i := 0) (by simp)
  have h2 := not_sq_one h (i := 1) (by simp)
  have h3 := not_sq_one h (i := 2) (by simp)
  simp at h1 h2 h3
  have key : ∀ x y z : α, x ≠ y → y ≠ z → x ∈ a :: b :: c :: e :: l → y ∈ a :: b :: c :: e :: l →
      z ∈ a :: b :: c :: e :: l → x = z := by
    intro x y z hxy hyz hx hy hz
    by_contra hxz
    have : ({x, y, z} : Finset α) ⊆ (a :: b :: c :: e :: l).toFinset := by
      intro t ht
      simp only [mem_insert, mem_singleton] at ht
      rw [List.mem_toFinset]
      rcases ht with rfl | rfl | rfl <;> assumption
    have := card_le_card this
    rw [card_eq_three.mpr ⟨x, y, z, hxy, hxz, hyz, rfl⟩] at this
    omega
  have e1 := key a b c h1 h2 (by simp) (by simp) (by simp)
  have e2 := key b c e h2 h3 (by simp) (by simp) (by simp)
  exact not_sq_two h (i := 0) (by simp) (by simp [e1]) (by simp [e2])

theorem seven_of_ends {S : List α} {a b c : α} {p q r : ℕ} (hS : Good S) (hl : S.length ≤ 10)
    (hm : ∀ x ∈ S, x = a ∨ x = b ∨ x = c) (ha : Ends S a p) (hb : Ends S b q) (hc : Ends S c r)
    (hpq : p < q) (hqr : q < r) : S = [a, b, a, c, a, b, a] := by
  have h1 := ends_double hS ha hb hpq
  have h2 := ends_double hS hb hc hqr
  obtain ⟨a1, a2, a3, -⟩ := ha
  obtain ⟨b1, b2, b3, b4⟩ := hb
  obtain ⟨c1, c2, c3, c4⟩ := hc
  obtain ⟨rfl, rfl⟩ : p = 1 ∧ q = 2 := by omega
  set n := S.length with hn
  have s3 : S[n-3]? = some a := by
    have := b4 1 le_rfl (by omega)
    rw [a3] at this; rw [this]; congr 1
  have get : ∀ i, i < n → ∃ x, S[i]? = some x ∧ (x = a ∨ x = b ∨ x = c) := fun i hi =>
    ⟨S[i], List.getElem?_eq_getElem hi, hm _ (List.getElem_mem hi)⟩
  obtain rfl | rfl : r = 4 ∨ r = 5 := by omega
  · have s5 : S[n-5]? = some a := by
      have := c4 1 le_rfl (by omega)
      rw [a3] at this; rw [this]; congr 1
    have s6 : S[n-6]? = some b := by
      have := c4 2 (by omega) (by omega)
      rw [b3] at this; rw [this]; congr 1
    have s7 : S[n-7]? = some a := by
      have := c4 3 (by omega) (by omega)
      rw [s3] at this; rw [this]; congr 1
    by_cases h7 : n = 7
    · have g0 : S[0]? = some a := by rw [← s7]; congr 1; omega
      have g1 : S[1]? = some b := by rw [← s6]; congr 1; omega
      have g2 : S[2]? = some a := by rw [← s5]; congr 1; omega
      have g3 : S[3]? = some c := by rw [← c3]; congr 1; omega
      have g4 : S[4]? = some a := by rw [← s3]; congr 1; omega
      have g5 : S[5]? = some b := by rw [← b3]; congr 1; omega
      have g6 : S[6]? = some a := by rw [← a3]; congr 1; omega
      apply List.ext_getElem?
      intro i
      by_cases hi : i < 7
      · interval_cases i <;> assumption
      · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp; omega)]
    · exfalso
      obtain ⟨x, hx, hx'⟩ := get (n-8) (by omega)
      rcases hx' with rfl | rfl | rfl
      · apply not_sq_one hS (i := n-8) (by omega)
        rw [hx, show n-8+1 = n-7 by omega, s7]
      · apply not_sq_two hS (i := n-8) (by omega)
        · rw [hx, show n-8+2 = n-6 by omega, s6]
        · rw [show n-8+1 = n-7 by omega, s7, show n-8+3 = n-5 by omega, s5]
      · refine (good_iff _).mp hS (n-8) 4 ⟨by omega, by omega, fun j hj => ?_⟩
        interval_cases j
        · rw [Nat.add_zero, hx, show n-8+4+0 = n-4 by omega, c3]
        · rw [show n-8+1 = n-7 by omega, s7, show n-8+4+1 = n-3 by omega, s3]
        · rw [show n-8+2 = n-6 by omega, s6, show n-8+4+2 = n-2 by omega, b3]
        · rw [show n-8+3 = n-5 by omega, s5, show n-8+4+3 = n-1 by omega, a3]
  · exfalso
    obtain ⟨x, hx, hx'⟩ := get (n-4) (by omega)
    rcases hx' with rfl | rfl | rfl
    · apply not_sq_one hS (i := n-4) (by omega)
      rw [hx, show n-4+1 = n-3 by omega, s3]
    · apply not_sq_two hS (i := n-4) (by omega)
      · rw [hx, show n-4+2 = n-2 by omega, b3]
      · rw [show n-4+1 = n-3 by omega, s3, show n-4+3 = n-1 by omega, a3]
    · apply not_sq_one hS (i := n-5) (by omega)
      rw [c3, show n-5+1 = n-4 by omega, hx]

/-- The only dead word on three letters with at most ten letters has type `0102010`. -/
theorem seven_of_dead {S : List α} (hS : Good S) (hc : S.toFinset.card = 3) (hD : Dead S)
    (hl : S.length ≤ 10) : Seven S := by
  obtain ⟨a, b, c, hab, hac, hbc, he⟩ := card_eq_three.mp hc
  have hm : ∀ x, x ∈ S ↔ x = a ∨ x = b ∨ x = c := by
    intro x; rw [← List.mem_toFinset, he]; simp
  obtain ⟨p, hp⟩ := exists_ends hS (hD a ((hm a).mpr (by simp)))
  obtain ⟨q, hq⟩ := exists_ends hS (hD b ((hm b).mpr (by simp)))
  obtain ⟨r, hr⟩ := exists_ends hS (hD c ((hm c).mpr (by simp)))
  have ne : ∀ {x y : α} {i j : ℕ}, x ≠ y → Ends S x i → Ends S y j → i ≠ j := by
    rintro x y i j hxy h h' rfl
    have := h.2.2.1
    rw [h'.2.2.1] at this
    exact hxy (Option.some.inj this).symm
  have n1 := ne hab hp hq
  have n2 := ne hac hp hr
  have n3 := ne hbc hq hr
  rcases lt_or_gt_of_ne n1 with h1 | h1 <;> rcases lt_or_gt_of_ne n2 with h2 | h2 <;>
    rcases lt_or_gt_of_ne n3 with h3 | h3
  · exact ⟨a, b, c, seven_of_ends hS hl (fun x hx => (hm x).mp hx) hp hq hr h1 h3⟩
  · exact ⟨a, c, b, seven_of_ends hS hl (fun x hx => by have := (hm x).mp hx; tauto) hp hr hq h2 h3⟩
  · omega
  · exact ⟨c, a, b, seven_of_ends hS hl (fun x hx => by have := (hm x).mp hx; tauto) hr hp hq h2 h1⟩
  · exact ⟨b, a, c, seven_of_ends hS hl (fun x hx => by have := (hm x).mp hx; tauto) hq hp hr h1 h2⟩
  · omega
  · exact ⟨b, c, a, seven_of_ends hS hl (fun x hx => by have := (hm x).mp hx; tauto) hq hr hp h3 h2⟩
  · exact ⟨c, b, a, seven_of_ends hS hl (fun x hx => by have := (hm x).mp hx; tauto) hr hq hp h3 h1⟩

theorem suf_drop {m : ℕ} (G : List α) (b : α) (s : List α) (h : s.toFinset.card ≤ m)
    (h' : m < (b :: s).toFinset.card) : suf m (G ++ b :: s) = s := by
  apply suf_unique ⟨G ++ [b], by simp⟩ h
  intro b' hb
  have h1 : b :: s <:+ G ++ b :: s := List.suffix_append _ _
  have := (List.suffix_of_suffix_length_le hb h1 (by simp)).eq_of_length (by simp)
  rwa [this]

theorem four_le_card {s : List α} {a b c e : α} (h1 : a ≠ b) (h2 : a ≠ c) (h3 : a ≠ e)
    (h4 : b ≠ c) (h5 : b ≠ e) (h6 : c ≠ e) (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s) (he : e ∈ s) :
    4 ≤ s.toFinset.card := by
  have h : ({a, b, c, e} : Finset α) ⊆ s.toFinset := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rw [List.mem_toFinset]
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  refine le_trans (le_of_eq ?_) (card_le_card h)
  rw [card_insert_of_notMem (by simp [h1, h2, h3]), card_eq_three.mpr ⟨b, c, e, h4, h5, h6, rfl⟩]

theorem card_le_of_subset {s t : List α} (h : ∀ x ∈ s, x ∈ t) : s.toFinset.card ≤ t.length :=
  (card_le_card fun x hx => List.mem_toFinset.mpr (h x (List.mem_toFinset.mp hx))).trans
    (List.toFinset_card_le t)

theorem ne_of_seven {a b c : α} (h : ([a, b, a, c, a, b, a] : List α).toFinset.card = 3) :
    a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  refine ⟨?_, ?_, ?_⟩ <;> rintro rfl
  · have := card_le_of_subset (s := [a, a, a, c, a, a, a]) (t := [a, c]) (by simp)
    simp only [List.length_cons, List.length_nil] at this; omega
  · have := card_le_of_subset (s := [a, b, a, a, a, b, a]) (t := [a, b]) (by simp)
    simp only [List.length_cons, List.length_nil] at this; omega
  · have := card_le_of_subset (s := [a, b, a, b, a, b, a]) (t := [a, b]) (by simp)
    simp only [List.length_cons, List.length_nil] at this; omega

/-! ## Words -/

section Words
variable {w w' : List α} {d d' : Parts α}

theorem exists_parts (h1 : Good w.dropLast) (h2 : ¬ Good w) (h3 : Good (suf 4 w)) :
    ∃ d, IsParts w d := by
  have hne : w ≠ [] := by
    rintro rfl
    exact h2 h1
  have he := List.dropLast_append_getLast hne
  rw [← he] at h2 h3
  obtain ⟨u, z, Y, B, h⟩ := exists_dec (by omega) h1 h2 h3
  rw [he] at h
  obtain ⟨v, t, Z, R, h4, h5⟩ := h.second (by omega)
  exact ⟨⟨u, z, Y, B, v, t, Z, R⟩, h, h4, by simpa using h5⟩

namespace IsParts

theorem not_good (h : IsParts w d) : ¬ Good w := by
  obtain ⟨x, hx⟩ := h.dec.suffix
  intro hg
  apply hg x (d.B ++ d.z :: d.Y) [] (by simp)
  rw [h.dec.eq, ← hx]; simp

theorem old (h : IsParts w d) : ∀ a ∈ d.Y ++ d.Z, a ∈ d.S ++ [d.z] := by
  intro a ha
  rcases List.mem_append.mp ha with ha | ha
  · exact h.dec.old a ha
  · exact h.sec.old a ha

theorem new (h : IsParts w d) : d.t ∉ d.S ++ [d.z] := h.sec.new

theorem v_eq (h : IsParts w d) : d.v = d.u ++ d.z :: (d.Y ++ d.Z) := h.sec.pre

theorem fresh_second (h : IsParts w d) : Fresh 4 d.v d.t := h.sec.fresh (by omega) h.dec

/-- The first payer is the last fresh edge before the second. -/
theorem last_fresh (h : IsParts w d) {u : List α} {z : α} {E : List α} (hf : Fresh 4 u z)
    (hE : ∀ y ∈ E, y ∈ suf 3 u ++ [z]) (hv : d.v = u ++ z :: E) :
    d.u = u ∧ d.z = z ∧ d.Y ++ d.Z = E := by
  have he : d.u ++ d.z :: (d.Y ++ d.Z) = u ++ z :: E := h.v_eq.symm.trans hv
  have h1 := run_unique (by omega) h.dec.fresh h.old hf he
  have h2 := run_unique (by omega) hf hE h.dec.fresh he.symm
  obtain ⟨h3, h4⟩ := List.append_inj' he (by simp only [List.length_cons]; omega)
  exact ⟨h3, (List.cons.inj h4).1, (List.cons.inj h4).2⟩

/-- For a given second payer, `|Y|` and `|B|` determine the word. -/
theorem ext (h : IsParts w d) (h' : IsParts w' d') (hv : d.v = d'.v)
    (hY : d.Y.length = d'.Y.length) (hB : d.B.length = d'.B.length) : w = w' := by
  obtain ⟨h1, h2, h3⟩ := h.last_fresh h'.dec.fresh h'.old (hv.trans h'.v_eq)
  have h4 := List.append_inj_left h3 hY
  have h5 := (List.suffix_of_suffix_length_le h.dec.suffix (h1 ▸ h'.dec.suffix)
    hB.le).eq_of_length hB
  rw [h.dec.eq, h'.dec.eq, h1, h2, h4, h5]

theorem good_u (h : IsParts w d) (hg : Good w.dropLast) : Good d.u :=
  good_of_parent hg (r := d.z :: d.Y ++ d.B ++ d.z :: d.Y) (by rw [h.dec.eq]; simp) (by simp)

theorem good_v (h : IsParts w d) (hg : Good w.dropLast) : Good d.v :=
  good_of_parent hg h.eq (by simp)

theorem good_S (h : IsParts w d) (hg : Good w.dropLast) : Good d.S := by
  obtain ⟨x, hx⟩ := suf_suffix 3 d.u
  have := h.good_u hg
  rw [← hx] at this
  exact this.right

theorem good_U (h : IsParts w d) (hg : Good w.dropLast) : Good d.U := by
  obtain ⟨x, hx⟩ := suf_suffix 3 d.v
  have := h.good_v hg
  rw [← hx] at this
  exact this.right

theorem split_u (h : IsParts w d) : ∃ o, o :: d.S <:+ d.u ∧ o ∉ d.S ∧ o ≠ d.z ∧ d.z ∉ d.S ∧
    d.S.toFinset.card = 3 := by
  obtain ⟨G, o, h1, h2, h3, h4, h5⟩ := h.dec.fresh.split (by omega)
  refine ⟨o, List.IsSuffix.trans ⟨G, h1.symm⟩ (suf_suffix 4 d.u), h2, h5.symm, h4, h3⟩

theorem card_U (h : IsParts w d) : d.U.toFinset.card = 3 := by
  obtain ⟨G, o, h1, h2, h3, h4, h5⟩ := h.fresh_second.split (by omega)
  exact h3

theorem suf_v (h : IsParts w d) : suf 4 d.v = d.S ++ d.z :: (d.Y ++ d.Z) := by
  rw [h.v_eq]
  exact suf_run (by omega) h.dec.fresh _ h.old

theorem U_eq (h : IsParts w d) : d.U = suf 3 (d.S ++ d.z :: (d.Y ++ d.Z)) := by
  rw [← h.suf_v, suf_suf (by omega)]; rfl

theorem len (h : IsParts w d) : d.Z.length + d.S.length + 1 ≤ d.B.length := h.sec.len

/-- `B` ends with `o S`, and `Z` is a prefix of what precedes it. -/
theorem second_copy (h : IsParts w d) {o : α} (ho : o :: d.S <:+ d.u) :
    ∃ A, d.B = A ++ o :: d.S ∧ A.length = d.B.length - d.S.length - 1 ∧
      A ++ o :: (d.S ++ d.z :: d.Y) = d.Z ++ d.t :: d.R := by
  have hl := h.len
  obtain ⟨A, hA⟩ := List.suffix_of_suffix_length_le ho h.dec.suffix (by simp; omega)
  refine ⟨A, hA.symm, by rw [← hA]; simp; omega, ?_⟩
  rw [← h.sec.split, ← hA]; simp

theorem R_ne_nil (h : IsParts w d) : d.R ≠ [] := by
  intro hR
  have h1 := h.sec.split
  rw [hR] at h1
  have h2 : d.t ∈ d.z :: d.Y := by
    have h3 := congrArg (fun l : List α => l.getLast?) h1
    simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or] at h3
    have h4 : (d.z :: d.Y).getLast? = some d.t := by
      rw [List.getLast?_eq_some_getLast (by simp)] at h3 ⊢
      simpa using h3
    exact List.mem_of_getLast? h4
  apply h.new
  rcases List.mem_cons.mp h2 with h3 | h3
  · simp [h3]
  · exact h.old _ (List.mem_append_left _ h3)

theorem short (h : IsParts w d) (hs : d.size ≤ 4) : (d.Y ++ d.Z).length ≤ 4 := by
  have := h.len
  unfold Parts.size at hs
  rw [List.length_append]; omega

/-- A short square leaves at most eight letters in the block before the second payer. -/
theorem U_length (h : IsParts w d) (hg : Good w.dropLast) :
    d.U.length ≤ 4 + (d.Y ++ d.Z).length := by
  obtain ⟨o, -, -, -, h4, h5⟩ := h.split_u
  obtain ⟨D, b, m1, m2, m3⟩ := suf_split (m := 2) (u := d.S) (by omega)
  have h6 : (suf 2 d.S).length ≤ 3 := by
    apply length_le_three _ (suf_card _ _)
    have := h.good_S hg
    rw [m1] at this
    exact Good.right (x := D ++ [b]) (by simpa using this)
  by_contra hn
  have hsub : d.U <:+ d.S ++ d.z :: (d.Y ++ d.Z) := by rw [h.U_eq]; exact suf_suffix _ _
  have h8 : b :: suf 2 d.S ++ d.z :: (d.Y ++ d.Z) <:+ d.U := by
    apply List.suffix_of_suffix_length_le _ hsub
    · simp at hn ⊢; omega
    · refine ⟨D, ?_⟩
      conv_rhs => rw [m1]
      simp
  have h9 := card_mono h8
  have h10 : d.z ∉ b :: suf 2 d.S := fun hz => h4 (by rw [m1]; exact List.mem_append_right _ hz)
  have h11 : (b :: suf 2 d.S ++ [d.z]).toFinset.card ≤
      (b :: suf 2 d.S ++ d.z :: (d.Y ++ d.Z)).toFinset.card := by
    apply card_le_card
    intro a ha
    simp only [List.mem_toFinset, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false] at ha ⊢
    tauto
  rw [card_snoc h10, List.toFinset_cons, card_insert_of_notMem (by simpa using m2), m3] at h11
  have := h.card_U
  omega

/-- If the block before the second payer is dead, it is `xyxzxyx`. -/
theorem dead_U (h : IsParts w d) (hg : Good w.dropLast) (hs : d.size ≤ 4) (hD : Dead d.U) :
    ∃ x y, d.Y ++ d.Z = [x, y, x] ∧ d.U = [x, y, x, d.z, x, y, x] := by
  have h1 := h.short hs
  have h2 := h.U_length hg
  obtain ⟨a, b, c, hU⟩ := seven_of_dead (h.good_U hg) h.card_U hD (by omega)
  obtain ⟨o, -, -, -, h4, -⟩ := h.split_u
  have hsub : d.U <:+ d.S ++ d.z :: (d.Y ++ d.Z) := by rw [h.U_eq]; exact suf_suffix _ _
  have h3 : d.z :: (d.Y ++ d.Z) <:+ d.U :=
    List.suffix_of_suffix_length_le (List.suffix_append _ _) hsub (by rw [hU]; simp at h1 ⊢; omega)
  obtain ⟨T, hT⟩ := h3
  have hzT : d.z ∉ T := by
    rw [← hT] at hsub
    obtain ⟨A, hA⟩ := hsub
    rw [← List.append_assoc] at hA
    have := List.append_cancel_right hA
    exact fun hz => h4 (by rw [← this]; simp [hz])
  rw [hU] at hT h2
  have hl := congrArg List.length hT
  generalize d.Y ++ d.Z = E at *
  simp only [List.length_append, List.length_cons, List.length_nil] at hl h2
  rcases T with _ | ⟨t1, _ | ⟨t2, _ | ⟨t3, _ | ⟨t4, T⟩⟩⟩⟩
  · simp at hl; omega
  · simp at hl; omega
  · simp at hT
    obtain ⟨rfl, rfl, h5, h6⟩ := hT
    simp [h5] at hzT
  · simp at hT
    obtain ⟨rfl, rfl, rfl, h5, rfl⟩ := hT
    exact ⟨_, _, rfl, by rw [hU, h5]⟩
  · simp at hl; omega

end IsParts

/-! ### The rows -/

theorem size_of_half (hr : d.row = .half) : Half d.S ∧ d.size = 0 := by
  unfold Parts.row at hr
  split_ifs at hr
  exact ⟨by assumption, by assumption⟩

theorem size_of_second (hr : d.row = .second) : d.size ≤ 4 ∧ (d.size ≤ 1 ∨ ¬ Dead d.U) := by
  unfold Parts.row at hr
  split_ifs at hr
  · exact ⟨by omega, Or.inr (by assumption)⟩
  · constructor <;> omega

theorem size_of_split (hr : d.row = .split) : Seven d.S ∧ d.size ≤ 4 ∧ ¬ Dead d.U ∧
    ¬ d.Late := by
  unfold Parts.row at hr
  split_ifs at hr
  rename_i h1 h2 h3
  push Not at h2
  exact ⟨h1, by omega, h2.2, h3⟩

theorem size_of_third (hr : d.row = .third) : ¬ Seven d.S ∧ Dead d.S ∧ d.size ≤ 4 ∧ Dead d.U ∧
    d.B.length = d.S.length + 2 + d.Z.length := by
  unfold Parts.row at hr
  split_ifs at hr
  rename_i h1 h2 h3 h4 h5 h6 h7
  exact ⟨h1, h4, by omega, h6, h7⟩

theorem size_of_fourth (hr : d.row = .fourth) : d.Late := by
  unfold Parts.row at hr
  split_ifs at hr
  assumption

/-- The block before the second payer has at most eight letters if `r + δ ≤ 4`. -/
theorem U_length_le (h : IsParts w d) (hg : Good w.dropLast) (hs : d.size ≤ 4) :
    d.U.length ≤ 8 := by
  have := h.U_length hg
  have := h.short hs
  omega

/-- Type `0121`, half a cost: five letters follow the second payer. -/
theorem half_shape (h : IsParts w d) (hr : d.row = .half) :
    ∃ a b c, d.S = [a, b, c, b] ∧ d.Y = [] ∧ d.Z = [] ∧ d.U = [b, c, b, d.z] ∧ d.R.length = 5 := by
  obtain ⟨⟨a, b, c, hS⟩, hs⟩ := size_of_half hr
  have h1 := h.len
  unfold Parts.size at hs
  have hY : d.Y = [] := List.length_eq_zero_iff.mp (by omega)
  have hZ : d.Z = [] := List.length_eq_zero_iff.mp (by omega)
  obtain ⟨o, -, -, -, h4, h5⟩ := h.split_u
  refine ⟨a, b, c, hS, hY, hZ, ?_, ?_⟩
  · rw [h.U_eq, hY, hZ, hS]
    rw [hS] at h4 h5
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h4
    have e1 : ([a, b, c, b] : List α).toFinset = ([b, c, a] : List α).toFinset := by
      ext x; simp; tauto
    have e2 := List.toFinset_card_le ([b, c] : List α)
    have e3 : ([b, c, b, d.z] : List α).toFinset = insert d.z ([b, c] : List α).toFinset := by
      ext x; simp; tauto
    have e4 : ([a, b, c, b, d.z] : List α).toFinset =
        insert d.z ([a, b, c, b] : List α).toFinset := by
      ext x; simp; tauto
    apply suf_drop [] a [b, c, b, d.z]
    · rw [e3]
      have := card_insert_le d.z ([b, c] : List α).toFinset
      simp only [List.length_cons, List.length_nil] at e2
      omega
    · rw [e4, card_insert_of_notMem (by simp; tauto)]
      omega
  · have h2 := congrArg List.length h.sec.split
    have h3 := congrArg List.length hS
    simp [hY, hZ] at h2 h3
    rw [hY, h3] at hs
    have h1 := h.len
    simp at hs
    omega

/-- An edge that receives as second payer has at most eight letters before it, and is not dead. -/
theorem second_shape (h : IsParts w d) (hg : Good w.dropLast)
    (hr : d.row = .half ∨ d.row = .second ∨ d.row = .split) :
    (d.Y ++ d.Z).length ≤ 4 ∧ d.U.length ≤ 8 ∧ ¬ Dead d.U := by
  have key : d.size ≤ 4 ∧ (d.size ≤ 1 ∨ ¬ Dead d.U) := by
    rcases hr with hr | hr | hr
    · have := (size_of_half hr).2; omega
    · exact size_of_second hr
    · exact ⟨(size_of_split hr).2.1, Or.inr (size_of_split hr).2.2.1⟩
  refine ⟨h.short key.1, U_length_le h hg key.1, ?_⟩
  rcases key.2 with h1 | h1
  · intro hD
    obtain ⟨x, y, h2, -⟩ := h.dead_U hg key.1 hD
    have h3 := congrArg List.length h2
    have h4 := h.len
    unfold Parts.size at h1
    simp at h3
    omega
  · exact h1

/-- A long dead word before the first payer: the short squares that stay with the first payer. -/
theorem first_shape (h : IsParts w d) (hg : Good w.dropLast) (hr : d.row = .first)
    (h7 : ¬ Seven d.S) (hD : Dead d.S) (hs : d.size ≤ 4) :
    ∃ x y, d.Y ++ d.Z = [x, y, x] ∧ d.B = d.Z ++ d.t :: d.S ∧ d.R = d.S ++ d.z :: d.Y := by
  obtain ⟨o, k1, -, -, -, k5⟩ := h.split_u
  have hS : 11 ≤ d.S.length := by
    by_contra hn
    exact h7 (seven_of_dead (h.good_S hg) k5 hD (by omega))
  have hH : ¬ Half d.S := by
    rintro ⟨a, b, c, he⟩
    rw [he] at hS; simp at hS
  have key : Dead d.U ∧ d.B.length ≠ d.S.length + 2 + d.Z.length := by
    unfold Parts.row at hr
    rw [if_neg h7, if_neg hH, if_neg (by omega), if_pos hD, if_neg (by omega)] at hr
    split_ifs at hr with h1 h2
    exact ⟨h1, h2⟩
  obtain ⟨x, y, h1, -⟩ := h.dead_U hg hs key.1
  obtain ⟨A, h2, h3, h4⟩ := h.second_copy k1
  have h5 := h.len
  have h6 := congrArg List.length h1
  unfold Parts.size at hs
  simp only [List.length_append, List.length_cons, List.length_nil] at h6
  obtain ⟨h8, h9⟩ := List.append_inj h4 (by omega)
  obtain ⟨rfl, h10⟩ := List.cons.inj h9
  exact ⟨x, y, h1, by rw [h2, h8], h10.symm⟩

theorem third_R (h : IsParts w d) (hr : d.row = .third) {o : α} (ho : o :: d.S <:+ d.u) :
    d.B = d.Z ++ d.t :: o :: d.S ∧ d.R = o :: (d.S ++ d.z :: d.Y) := by
  obtain ⟨A, h1, h2, h3⟩ := h.second_copy ho
  have h4 := (size_of_third hr).2.2.2.2
  have h5 : A ++ o :: (d.S ++ d.z :: d.Y) = (d.Z ++ [d.t]) ++ d.R := by rw [h3]; simp
  obtain ⟨h6, h7⟩ := List.append_inj h5 (by simp; omega)
  exact ⟨by rw [h1, h6]; simp, h7.symm⟩

/-- The edge after the second payer. -/
theorem third_shape (h : IsParts w d) (hg : Good w.dropLast) (hr : d.row = .third) :
    ∃ x y o R, d.Y ++ d.Z = [x, y, x] ∧ d.U = [x, y, x, d.z, x, y, x] ∧ d.R = o :: R ∧
      o :: d.S <:+ d.u ∧ 11 ≤ d.S.length ∧ R.length = d.S.length + 1 + d.Y.length ∧
      Fresh 4 (d.v ++ [d.t]) o ∧ suf 3 (d.v ++ [d.t]) = [x, y, x, d.t] := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := size_of_third hr
  obtain ⟨x, y, h6, h7⟩ := h.dead_U hg h3 h4
  obtain ⟨o, k1, k2, k3, k4, k5⟩ := h.split_u
  obtain ⟨h8, h9⟩ := third_R h hr k1
  have hS : 11 ≤ d.S.length := by
    by_contra hn
    exact h1 (seven_of_dead (h.good_S hg) k5 h2 (by omega))
  have hs4 : suf 4 (d.v ++ [d.t]) = d.U ++ [d.t] := suf_snoc_fresh (by omega) h.fresh_second
  have htU : d.t ∉ d.U := by
    obtain ⟨_, _, _, _, _, m, _⟩ := h.fresh_second.split (by omega)
    exact m
  have hcU := h.card_U
  have hmem : ∀ a ∈ d.U, a ∈ d.S ++ [d.z] := by
    intro a ha
    rw [h.U_eq] at ha
    have := (suf_suffix _ _).subset ha
    simp only [List.mem_append, List.mem_cons] at this
    rcases this with h | rfl | h'
    · simp [h]
    · simp
    · exact h.old a (List.mem_append.mpr h')
  have hot : o ≠ d.t := by
    rintro rfl
    have hB : Good d.B := by
      obtain ⟨x, hx⟩ := h.dec.suffix
      have := h.good_u hg
      rw [← hx] at this
      exact this.right
    exact hB d.Z [d.t] d.S (by simp) (by rw [h8]; simp)
  refine ⟨x, y, o, _, h6, h7, h9, k1, hS, by simp; omega, ⟨?_, ?_⟩, ?_⟩
  · rw [hs4, card_snoc htU, hcU]
  · rw [hs4]
    intro hm
    rcases List.mem_append.mp hm with hm | hm
    · have := hmem o hm
      simp [k2, k3] at this
    · exact hot (List.mem_singleton.mp hm)
  · rw [← suf_suf (show 3 ≤ 4 by omega), hs4, h7]
    have e1 : ([x, y, x, d.t] : List α).toFinset = ([x, y, d.t] : List α).toFinset := by
      ext a; simp; tauto
    have e2 := List.toFinset_card_le ([x, y, d.t] : List α)
    have e3 : ([d.z, x, y, x, d.t] : List α).toFinset = (d.U ++ [d.t]).toFinset := by
      rw [h7]; ext a; simp
    apply suf_drop [x, y, x] d.z [x, y, x, d.t]
    · rw [e1]; simpa using e2
    · rw [e3, card_snoc htU, hcU]; omega

/-- The second edge after the second payer. -/
theorem fourth_shape (h : IsParts w d) (hr : d.row = .fourth) :
    ∃ a b c R, d.S = [a, b, a, c, a, b, a] ∧ d.Y ++ d.Z = [c, d.z] ∧ d.U = [a, d.z, c, d.z] ∧
      d.R = a :: b :: R ∧ R = a :: c :: a :: b :: a :: d.z :: d.Y ∧ R.length + d.Z.length = 8 ∧
      Fresh 4 (d.v ++ [d.t, a]) b ∧ suf 3 (d.v ++ [d.t, a]) = [d.z, d.t, a] := by
  obtain ⟨⟨a, b, c, hS, hE⟩, ht, hB⟩ := size_of_fourth hr
  obtain ⟨o, k1, k2, k3, k4, k5⟩ := h.split_u
  obtain ⟨A, h1, h2, h3⟩ := h.second_copy k1
  obtain ⟨h4, h5⟩ := List.append_inj h3 (by omega)
  obtain ⟨rfl, h6⟩ := List.cons.inj h5
  have htn := h.new
  rw [hS] at k2 k4 k5 h6
  obtain ⟨n1, n2, n3⟩ := ne_of_seven k5
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at k2 k4
  obtain ⟨o1, o2, -, o3, -⟩ := k2
  obtain ⟨z1, z2, -, z3, -⟩ := k4
  have hU : d.U = [a, d.z, c, d.z] := by
    rw [h.U_eq, hE, hS]
    apply suf_drop [a, b, a, c, a] b [a, d.z, c, d.z]
    · exact card_le_of_subset (t := [a, d.z, c]) (by simp)
    · exact four_le_card n1 (Ne.symm z1) n2 (Ne.symm z2) n3 z3 (by simp) (by simp)
        (by simp) (by simp)
  have hs1 : suf 4 (d.v ++ [d.t]) = [a, d.z, c, d.z, d.t] := by
    have := suf_snoc_fresh (by omega) h.fresh_second
    rw [show suf (4-1) d.v = d.U from rfl, hU] at this
    simpa using this
  have hs2 : suf 4 (d.v ++ [d.t, a]) = [a, d.z, c, d.z, d.t, a] := by
    have := suf_snoc_mem (m := 4) (u := d.v ++ [d.t]) (c := a) (by rw [hs1]; simp)
    rw [hs1] at this
    simpa using this
  have c4 : ([a, d.z, c, d.z, d.t, a] : List α).toFinset.card = 4 := by
    apply le_antisymm
    · exact card_le_of_subset (t := [a, d.z, c, d.t]) (by simp)
    · exact four_le_card (Ne.symm z1) n2 (Ne.symm o1) z3 k3.symm (Ne.symm o3) (by simp) (by simp)
        (by simp) (by simp)
  refine ⟨a, b, c, _, hS, hE, hU, by rw [← h6]; rfl, rfl, ?_, ⟨by rw [hs2]; exact c4, ?_⟩, ?_⟩
  · have := congrArg List.length hE
    simp at this ⊢; omega
  · rw [hs2]; simp [n1.symm, n3, Ne.symm z2, Ne.symm o2]
  · rw [← suf_suf (show 3 ≤ 4 by omega), hs2]
    apply suf_drop [a, d.z] c [d.z, d.t, a]
    · exact List.toFinset_card_le _
    · exact four_le_card (Ne.symm z3) (Ne.symm o3) n2.symm k3.symm z1 o1 (by simp) (by simp)
        (by simp) (by simp)

/-! ### Meetings at one edge -/

theorem eq_of_same_rest (h : IsParts w d) (h' : IsParts w' d') (hg : Good w.dropLast)
    (hg' : Good w'.dropLast) (hv : d.v = d'.v) (ht : d.t = d'.t) {X : List α}
    (hR : d.R = X ++ d.Y) (hR' : d'.R = X ++ d'.Y) : w = w' := by
  have key : ∀ {w w' : List α} {d d' : Parts α}, IsParts w d → IsParts w' d' → Good w'.dropLast →
      d.v = d'.v → d.t = d'.t → d.R = X ++ d.Y → d'.R = X ++ d'.Y → d.Y.length ≤ d'.Y.length →
      w = w' := by
    intro w w' d d' h h' hg' hv ht hR hR' hl
    obtain ⟨-, -, h3⟩ := h.last_fresh h'.dec.fresh h'.old (hv.trans h'.v_eq)
    obtain ⟨E, hE⟩ := List.prefix_of_prefix_length_le ⟨d.Z, h3⟩ (List.prefix_append d'.Y d'.Z) hl
    have hw : w' = w ++ E := by rw [h.eq, h'.eq, hR, hR', hv, ht, ← hE]; simp
    by_contra hne
    exact h.not_good (good_of_parent hg' hw (by rintro rfl; exact hne (by simpa using hw.symm)))
  rcases le_total d.Y.length d'.Y.length with hl | hl
  · exact key h h' hg' hv ht hR hR' hl
  · exact (key h' h hg hv.symm ht.symm hR' hR hl).symm

theorem edge_third {o : α} {R : List α} (hR : d.R = o :: R) : d.edge 2 = d.v ++ [d.t] ++ [o] := by
  simp [Parts.edge, hR]

theorem edge_fourth {a b : α} {R : List α} (hR : d.R = a :: b :: R) :
    d.edge 3 = d.v ++ [d.t, a] ++ [b] := by
  simp [Parts.edge, hR]

/-- An edge receives at most one cost in the row `third`. -/
theorem third_unique (h : IsParts w d) (h' : IsParts w' d') (hg : Good w.dropLast)
    (hg' : Good w'.dropLast) (hr : d.row = .third) (hr' : d'.row = .third)
    (he : d.edge 2 = d'.edge 2) : w = w' := by
  obtain ⟨o, k1, -⟩ := h.split_u
  obtain ⟨o', k1', -⟩ := h'.split_u
  have h1 := (third_R h hr k1).2
  have h2 := (third_R h' hr' k1').2
  rw [edge_third h1, edge_third h2] at he
  obtain ⟨h3, h4⟩ := List.append_inj' he rfl
  obtain ⟨hv, h5⟩ := List.append_inj' h3 rfl
  obtain ⟨hu, hz, -⟩ := h.last_fresh h'.dec.fresh h'.old (hv.trans h'.v_eq)
  have hS : d.S = d'.S := by unfold Parts.S; rw [hu]
  refine eq_of_same_rest h h' hg hg' hv (by simpa using h5) (X := o :: (d.S ++ [d.z])) ?_ ?_
  · rw [h1]; simp
  · rw [h2, ← hS, ← hz, ← List.singleton_inj.mp h4]; simp

/-- An edge receives at most one cost in the row `fourth`. -/
theorem fourth_unique (h : IsParts w d) (h' : IsParts w' d') (hg : Good w.dropLast)
    (hg' : Good w'.dropLast) (hr : d.row = .fourth) (hr' : d'.row = .fourth)
    (he : d.edge 3 = d'.edge 3) : w = w' := by
  obtain ⟨a, b, c, R, h1, -, -, h2, h3, -⟩ := fourth_shape h hr
  obtain ⟨a', b', c', R', h1', -, -, h2', h3', -⟩ := fourth_shape h' hr'
  rw [edge_fourth h2, edge_fourth h2'] at he
  obtain ⟨h4, -⟩ := List.append_inj' he rfl
  obtain ⟨hv, h5⟩ := List.append_inj' h4 rfl
  obtain ⟨hu, hz, -⟩ := h.last_fresh h'.dec.fresh h'.old (hv.trans h'.v_eq)
  have hS : d.S = d'.S := by unfold Parts.S; rw [hu]
  refine eq_of_same_rest h h' hg hg' hv (List.cons.inj h5).1 (X := d.S ++ [d.z]) ?_ ?_
  · rw [h2, h3, h1]; simp
  · rw [h2', h3', hS, hz, h1']; simp

/-- An edge that pays in the row `third` receives nothing as a second payer. -/
theorem third_not_second (h : IsParts w d) (h' : IsParts w' d') (hg : Good w.dropLast)
    (hr : d.row = .third) (he : d'.edge 1 = d.edge 2) : d'.row = .first := by
  obtain ⟨x, y, o, R, h1, h2, h3, -, hS, -, -, -⟩ := third_shape h hg hr
  obtain ⟨o', k1, k2, k3, -⟩ := h.split_u
  obtain rfl : o = o' := by
    have := (third_R h hr k1).2
    rw [h3] at this
    exact (List.cons.inj this).1
  rw [edge_third h3] at he
  obtain ⟨hv, h4⟩ := List.append_inj' (show d'.v ++ [d'.t] = _ from he) rfl
  obtain ⟨hu, hz, hE⟩ := h'.last_fresh (E := []) h.fresh_second (by simp) hv
  have hS' : d'.S = d.U := by unfold Parts.S Parts.U; rw [hu]
  have hZ : d'.Z = [] := (List.append_eq_nil_iff.mp hE).2
  have hsize : 5 ≤ d'.size := by
    by_contra hn
    have hl := h'.len
    have h7 : d'.S.length = 7 := by rw [hS', h2]; rfl
    unfold Parts.size at hn
    have hB : d'.B <:+ d.S ++ d.z :: [x, y, x] := by
      apply List.suffix_of_suffix_length_le (l₃ := d.v)
      · rw [← hu]; exact h'.dec.suffix
      · rw [h.v_eq, h1]
        obtain ⟨G, hG⟩ := suf_suffix 3 d.u
        exact ⟨G, by conv_rhs => rw [← hG]
                     simp [Parts.S]⟩
      · simp; omega
    have h8 : o ∈ d'.B := by
      have h9 := h'.sec.split
      rw [hZ, List.singleton_inj.mp h4] at h9
      rcases hb : d'.B with _ | ⟨b, B⟩
      · rw [hb] at hl; simp at hl
      · rw [hb] at h9
        simp at h9
        simp [h9.1]
    have h9 := hB.subset h8
    have h10 : ∀ a ∈ [x, y, x], a ∈ d.S ++ [d.z] := by rw [← h1]; exact h.old
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h9 h10
    have h11 := h10 o
    tauto
  unfold Parts.row
  rw [if_pos (show Seven d'.S from ⟨x, y, d.z, by rw [hS', h2]⟩), if_pos (Or.inl hsize)]

/-- An edge that pays in the row `fourth` receives nothing as a second payer. -/
theorem fourth_not_second (h : IsParts w d) (h' : IsParts w' d') (hr : d.row = .fourth)
    (he : d'.edge 1 = d.edge 3) : d'.row = .first := by
  obtain ⟨a, b, c, R, h1, -, h2, h3, -⟩ := fourth_shape h hr
  rw [edge_fourth h3] at he
  obtain ⟨hv, -⟩ := List.append_inj' (show d'.v ++ [d'.t] = _ from he) rfl
  obtain ⟨hu, hz, hE⟩ := h'.last_fresh (E := [a]) h.fresh_second
    (by rw [show suf 3 d.v = d.U from rfl, h2]; simp) hv
  have hS' : d'.S = [a, d.z, c, d.z] := by rw [← h2]; unfold Parts.S Parts.U; rw [hu]
  have hsize : d'.size ≠ 0 := by
    have h4 := congrArg List.length hE
    have h5 := h'.len
    unfold Parts.size
    simp at h4
    omega
  unfold Parts.row
  rw [if_neg, if_pos (show Half d'.S from ⟨_, _, _, hS'⟩), if_neg hsize]
  rintro ⟨x, y, t, hx⟩
  rw [hS'] at hx
  simp at hx

theorem third_ne_fourth (h : IsParts w d) (h' : IsParts w' d') (hg : Good w.dropLast)
    (hr : d.row = .third) (hr' : d'.row = .fourth) : d.edge 2 ≠ d'.edge 3 := by
  obtain ⟨x, y, o, R, -, -, h3, -, -, -, -, h4⟩ := third_shape h hg hr
  obtain ⟨a, b, c, R', -, -, -, h3', -, -, -, h4'⟩ := fourth_shape h' hr'
  rw [edge_third h3, edge_fourth h3']
  intro he
  rw [(List.append_inj' he rfl).1, h4'] at h4
  simp at h4

/-- Every edge with a positive weight is fresh, and `w` goes on after it. -/
theorem edge_fresh (h : IsParts w d) (hg : Good w.dropLast) {θ : ℝ} {i : Fin 4}
    (hi : pay θ d.row i ≠ 0) :
    ∃ p c r, d.edge i = p ++ [c] ∧ Fresh 4 p c ∧ r ≠ [] ∧ w = d.edge i ++ r := by
  have e0 : ∃ p c r, d.edge 0 = p ++ [c] ∧ Fresh 4 p c ∧ r ≠ [] ∧ w = d.edge 0 ++ r :=
    ⟨d.u, d.z, d.Y ++ d.B ++ d.z :: d.Y, rfl, h.dec.fresh, by simp, by
      rw [h.dec.eq]; simp [Parts.edge]⟩
  have e1 : ∃ p c r, d.edge 1 = p ++ [c] ∧ Fresh 4 p c ∧ r ≠ [] ∧ w = d.edge 1 ++ r :=
    ⟨d.v, d.t, d.R, rfl, h.fresh_second, h.R_ne_nil, by rw [h.eq]; simp [Parts.edge]⟩
  have e2 : d.row = .third → ∃ p c r, d.edge 2 = p ++ [c] ∧ Fresh 4 p c ∧ r ≠ [] ∧
      w = d.edge 2 ++ r := by
    intro hr
    obtain ⟨x, y, o, R, -, -, h3, -, -, h4, h5, -⟩ := third_shape h hg hr
    refine ⟨_, o, R, edge_third h3, h5, ?_, ?_⟩
    · rintro rfl; simp at h4; omega
    · rw [edge_third h3, h.eq, h3]; simp
  have e3 : d.row = .fourth → ∃ p c r, d.edge 3 = p ++ [c] ∧ Fresh 4 p c ∧ r ≠ [] ∧
      w = d.edge 3 ++ r := by
    intro hr
    obtain ⟨a, b, c, R, -, -, -, h3, h4, -, h5, -⟩ := fourth_shape h hr
    refine ⟨_, b, R, edge_fourth h3, h5, by simp [h4], ?_⟩
    rw [edge_fourth h3, h.eq, h3]; simp
  generalize hc : d.row = c at hi
  fin_cases i
  · exact e0
  · exact e1
  · exact e2 (by cases c <;> simp [pay] at hi ⊢; exact hc)
  · exact e3 (by cases c <;> simp [pay] at hi ⊢; exact hc)

end Words

/-! ## In the form of `countFrom_of_weights` -/

section Tree
variable {β : Type} [Fintype β] [Nonempty α] {choices : List α → Finset α} {n : ℕ}

theorem isParts_parts (hq : Fintype.card β = 4) {w : List α} (hw : w ∈ Err β choices n) :
    IsParts w (parts w) := by
  obtain ⟨-, -, h1, h2, h3⟩ := mem_Err.mp hw
  rw [hq] at h3
  exact Classical.epsilon_spec (exists_parts h1 h2 h3)

theorem payers_prefix (hq : Fintype.card β = 4) (θ : Parts α → ℝ) :
    ∀ w ∈ Err β choices n, ∀ v ∈ payers θ w, v ≠ [] ∧ ∃ r, r ≠ [] ∧ w = v ++ r := by
  intro w hw v hv
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hv
  obtain ⟨p, c, r, h1, -, h2, h3⟩ :=
    edge_fresh (isParts_parts hq hw) (mem_Err.mp hw).2.2.1 (mem_filter.mp hi).2
  exact ⟨by rw [h1]; simp, r, h2, h3⟩

theorem payers_fresh (hq : Fintype.card β = 4) (θ : Parts α → ℝ) :
    ∀ w ∈ Err β choices n, ∀ u c, u ++ [c] ∈ payers θ w → Fresh (Fintype.card β) u c := by
  intro w hw u c hv
  obtain ⟨i, hi, he⟩ := mem_image.mp hv
  obtain ⟨p, c', r, h1, h2, -⟩ :=
    edge_fresh (isParts_parts hq hw) (mem_Err.mp hw).2.2.1 (mem_filter.mp hi).2
  rw [h1] at he
  obtain ⟨rfl, h3⟩ := List.append_inj' he rfl
  rw [hq, ← List.singleton_inj.mp h3]
  exact h2

omit [Fintype β] in
/-- The fee of an edge, sorted by the role of the edge. -/
theorem fee_by_role (θ : Parts α → ℝ) (charge : List α → ℝ) (p : List α) (Ω : Finset (List α)) :
    ∑ w ∈ Ω.filter (fun w => p ∈ payers θ w), share θ w p * charge w =
      ∑ i, ∑ w ∈ Ω.filter (fun w => (parts w).edge i = p),
        pay (θ (parts w)) (parts w).row i * charge w := by
  simp only [sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro w _
  split
  · unfold share
    rw [sum_mul, sum_filter]
  · rename_i h
    symm
    apply sum_eq_zero
    intro i _
    split
    · rename_i hi
      rw [share_of_not_mem h hi, zero_mul]
    · rfl

end Tree

end LargeLists
