module

public import FourLists.Weights
public import FourLists.Split
public import FourLists.Split.Cells

/-!
# Upper bounds for the fees

The fee of a fresh edge is what the edge keeps as first payer (`kept`) and what it receives
(`received`). Both are bounded by sums of numbers `costAt β j e s`, the continuations of the word
`s` that remain `e` letters after the edge when `j` letters are to come. `kept` is bounded for each
type of the word `S` before the edge, and `received_cases` lists everything that can arrive. No
numbers are used here.
-/

@[expose] public section

namespace LargeLists

open Finset
open scoped Classical

variable {α : Type} {β : Type} [Fintype β] [Inhabited β]

/-! ## Counting -/

/-- Continuations of `s` after `e` of `j` letters, or 0 if `j < e`. -/
noncomputable def costAt (β : Type) [Fintype β] [Inhabited β] (j e : ℕ) (s : List α) : ℝ :=
  if e ≤ j then (Pot β (j - e) s : ℝ) else 0

theorem costAt_nonneg (j e : ℕ) (s : List α) : 0 ≤ costAt β j e s := by
  unfold costAt; split
  · exact Nat.cast_nonneg _
  · exact le_rfl

theorem Pot_suffix {s w : List α} (h : s <:+ w) (k : ℕ) : Pot β k w ≤ Pot β k s := by
  have h1 : suf (Fintype.card β) s <:+ suf (Fintype.card β) w :=
    suf_max ((suf_suffix _ _).trans h) (suf_card _ _)
  have he := (exists_naming (β := β) (suf (Fintype.card β) w) (suf_card _ _)).choose_spec
  obtain ⟨x, hx⟩ := h1
  have hs : Pot β k s = F ((suf (Fintype.card β) s).map (naming β w)) k :=
    Pot_eq rfl (fun a ha b hb => he a (by rw [← hx]; simp [ha]) b (by rw [← hx]; simp [hb])) k
  rw [hs]
  unfold Pot
  rw [← hx, List.map_append]
  exact F_append _ _ _

theorem Pot_map {γ : Type} {x : List α} {e : α → γ} (hc : x.toFinset.card ≤ Fintype.card β)
    (he : ∀ a ∈ x, ∀ b ∈ x, e a = e b → a = b) (k : ℕ) : Pot β k (x.map e) = Pot β k x := by
  have hc' : (x.map e).toFinset.card ≤ Fintype.card β := by
    have : (x.map e).toFinset = x.toFinset.image e := by ext a; simp
    rw [this]; exact card_image_le.trans hc
  obtain ⟨g, hg⟩ := exists_naming (β := β) (x.map e) hc'
  rw [Pot_eq (suf_self hc') hg, List.map_map]
  symm
  apply Pot_eq (suf_self hc)
  intro a ha b hb hab
  exact he a ha b hb (hg _ (List.mem_map_of_mem ha) _ (List.mem_map_of_mem hb) hab)

omit [Inhabited β] in
theorem sum_F_le (s : List β) (k r : ℕ) (V : Finset (List β)) (hV : ∀ v ∈ V, v.length = r) :
    ∑ v ∈ V, F (s ++ v) k ≤ F s (k + r) := by
  unfold F
  rw [← card_sigma]
  apply card_le_card_of_injOn (fun x => x.1 ++ x.2)
  · rintro ⟨v, x⟩ hx
    obtain ⟨h1, h2⟩ := mem_sigma.mp (mem_coe.mp hx)
    obtain ⟨h3, h4⟩ := mem_filter.mp h2
    refine mem_coe.mpr (mem_filter.mpr ⟨?_, by simpa using h4⟩)
    have := hV v h1
    have := mem_wordsOf.mp h3
    simp only at *
    rw [mem_wordsOf, List.length_append]; omega
  · rintro ⟨v, x⟩ hx ⟨v', x'⟩ hx' h
    have h1 := hV v (mem_sigma.mp (mem_coe.mp hx)).1
    have h2 := hV v' (mem_sigma.mp (mem_coe.mp hx')).1
    obtain ⟨rfl, rfl⟩ := List.append_inj h (h1.trans h2.symm)
    rfl

theorem map_injOn {γ : Type} {K : List α} {e : α → γ} (he : ∀ a ∈ K, ∀ b ∈ K, e a = e b → a = b) :
    ∀ l l' : List α, (∀ a ∈ l, a ∈ K) → (∀ a ∈ l', a ∈ K) → l.map e = l'.map e → l = l' := by
  intro l
  induction l with
  | nil => intro l' _ _ h; simpa using h.symm
  | cons a l ih =>
    intro l' h1 h2 h
    cases l' with
    | nil => simp at h
    | cons b l' =>
      simp only [List.map_cons, List.cons.injEq] at h
      rw [he a (h1 a (by simp)) b (h2 b (by simp)) h.1,
        ih l' (fun a ha => h1 a (by simp [ha])) (fun a ha => h2 a (by simp [ha])) h.2]

theorem sum_le_of_injOn {ι κ : Type} {Ω : Finset κ} {T : Finset ι} (f : κ → ι)
    (g : ι → ℝ) (v : κ → ℝ) (hf : ∀ w ∈ Ω, f w ∈ T)
    (hi : ∀ w ∈ Ω, ∀ w' ∈ Ω, f w = f w' → w = w') (hv : ∀ w ∈ Ω, v w ≤ g (f w))
    (hg : ∀ x ∈ T, 0 ≤ g x) : ∑ w ∈ Ω, v w ≤ ∑ x ∈ T, g x := by
  calc _ ≤ ∑ w ∈ Ω, g (f w) := sum_le_sum hv
    _ = ∑ x ∈ Ω.image f, g x := (sum_image fun a ha b hb h => hi a ha b hb h).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg
        (fun x hx => by obtain ⟨w, hw, rfl⟩ := mem_image.mp hx; exact hf w hw)
        fun x hx _ => hg x hx

/-! ## One cost -/

section Cost
variable {w : List α} {d : Parts α} {n : ℕ}

theorem IsParts.length (h : IsParts w d) :
    w.length = d.u.length + 1 + (2 * d.Y.length + d.δ + d.S.length + 2) := by
  have h1 := congrArg List.length h.dec.eq
  have h2 := h.len
  simp only [List.length_append, List.length_cons] at h1
  unfold Parts.δ
  omega

theorem IsParts.length_R (h : IsParts w d) :
    d.R.length + (d.Y ++ d.Z).length = d.S.length + 1 + d.δ + 2 * d.Y.length := by
  have h1 := h.length
  have h2 := congrArg List.length h.eq
  have h3 := congrArg List.length h.v_eq
  simp only [List.length_append, List.length_cons] at h2 h3 ⊢
  omega

theorem IsParts.suffix (h : IsParts w d) : d.S ++ d.z :: d.Y <:+ w := by
  obtain ⟨o, k1, -⟩ := h.split_u
  obtain ⟨A, h1, -⟩ := h.second_copy k1
  exact ⟨d.u ++ d.z :: d.Y ++ (A ++ [o]), by rw [h.dec.eq, h1]; simp⟩

theorem IsParts.card (h : IsParts w d) : (d.S ++ d.z :: d.Y).toFinset.card ≤ 4 := by
  obtain ⟨o, -, -, -, k4, k5⟩ := h.split_u
  have h1 : (d.S ++ [d.z]).toFinset.card = 4 := by rw [card_snoc k4, k5]
  rw [← h1]
  apply card_le_card
  intro a ha
  rw [List.mem_toFinset] at ha ⊢
  rcases List.mem_append.mp ha with ha | ha
  · exact List.mem_append_left _ ha
  · rcases List.mem_cons.mp ha with rfl | ha
    · simp
    · exact h.old a (List.mem_append_left _ ha)

theorem charge_le (h : IsParts w d) (hw : w.length ≤ n) {l e : ℕ} (he : w.length = l + e) :
    (Pot β (n - w.length) w : ℝ) ≤ costAt β (n - l) e (d.S ++ d.z :: d.Y) := by
  unfold costAt
  rw [if_pos (by omega), show n - l - e = n - w.length by omega]
  exact_mod_cast Pot_suffix h.suffix _

end Cost

/-! ## The two parts of the fee -/

section Tree
variable [Nonempty α] {choices : List α → Finset α} {n : ℕ}

/-- The words for which `p` has the role `i`. -/
noncomputable def role (β : Type) [Fintype β] (choices : List α → Finset α) (n : ℕ) (i : Fin 4)
    (p : List α) : Finset (List α) := (Err β choices n).filter fun w => (parts w).edge i = p

noncomputable def paid (β : Type) [Fintype β] [Inhabited β] (n : ℕ) (i : Fin 4) (w : List α) : ℝ :=
  pay (theta (parts w)) (parts w).row i * Pot β (n - w.length) w

/-- What the edge pays as a first payer. -/
noncomputable def kept (β : Type) [Fintype β] [Inhabited β] (choices : List α → Finset α) (n : ℕ)
    (p : List α) : ℝ := ∑ w ∈ role β choices n 0 p, paid β n 0 w

/-- What the edge pays for words with another first payer. -/
noncomputable def received (β : Type) [Fintype β] [Inhabited β] (choices : List α → Finset α)
    (n : ℕ) (p : List α) : ℝ := ∑ w ∈ role β choices n 1 p, paid β n 1 w +
  ∑ w ∈ role β choices n 2 p, paid β n 2 w + ∑ w ∈ role β choices n 3 p, paid β n 3 w

theorem fee_eq (p : List α) : feeOf β choices n (payers theta) (share theta)
    (fun w => (Pot β (n - w.length) w : ℝ)) p = kept β choices n p + received β choices n p := by
  unfold feeOf
  rw [fee_by_role, Fin.sum_univ_four]
  unfold kept received paid role
  ring

omit [Inhabited β] in
theorem mem_role (hq : Fintype.card β = 4) {i : Fin 4} {p w : List α}
    (hw : w ∈ role β choices n i p) : IsParts w (parts w) ∧ (parts w).edge i = p ∧
      Good w.dropLast ∧ w.length ≤ n := by
  obtain ⟨h1, h2⟩ := mem_filter.mp hw
  have h3 := mem_Err.mp h1
  exact ⟨isParts_parts hq h1, h2, h3.2.2.1, h3.1⟩

theorem paid_nonneg (i : Fin 4) (w : List α) : 0 ≤ paid β n i w :=
  mul_nonneg (pay_nonneg (theta_mem _).1 (theta_mem _).2 _ _) (Nat.cast_nonneg _)

omit [Nonempty α] in
theorem pay_le_one (d : Parts α) (i : Fin 4) : pay (theta d) d.row i ≤ 1 := by
  rw [← sum_pay (theta d) d.row]
  exact single_le_sum (fun i _ => pay_nonneg (theta_mem d).1 (theta_mem d).2 _ i) (mem_univ i)

theorem paid_le (i : Fin 4) (w : List α) : paid β n i w ≤ Pot β (n - w.length) w :=
  mul_le_of_le_one_left (Nat.cast_nonneg _) (pay_le_one _ _)

/-! ## First payer -/

omit [Nonempty α] in
theorem first_edge {u : List α} {z : α} {d : Parts α} (h : d.edge 0 = u ++ [z]) :
    d.u = u ∧ d.z = z := by
  obtain ⟨h1, h2⟩ := List.append_inj' (show d.u ++ [d.z] = u ++ [z] from h) rfl
  exact ⟨h1, by simpa using h2⟩

/-- All costs with given `|Y| = r` and `δ`. -/
theorem sum_cell (hq : Fintype.card β = 4) {u : List α} {z : α} (Ω : Finset (List α)) (r δ : ℕ)
    (hΩ : ∀ w ∈ Ω, w ∈ role β choices n 0 (u ++ [z]) ∧ (parts w).Y.length = r ∧ (parts w).δ = δ) :
    ∑ w ∈ Ω, (Pot β (n - w.length) w : ℝ) ≤
      costAt β (n - (u.length + 1)) ((suf 3 u).length + 2 + (r + δ)) (suf 3 u ++ [z]) := by
  rcases Ω.eq_empty_or_nonempty with rfl | ⟨w₀, hw₀⟩
  · rw [sum_empty]; exact costAt_nonneg _ _ _
  have base : ∀ w ∈ Ω, IsParts w (parts w) ∧ (parts w).u = u ∧ (parts w).z = z ∧
      (parts w).S = suf 3 u ∧ w.length ≤ n ∧
      w.length = u.length + 1 + (2 * r + δ + (suf 3 u).length + 2) := by
    intro w hw
    obtain ⟨h1, h2, h3⟩ := hΩ w hw
    obtain ⟨h4, h5, -, h7⟩ := mem_role hq h1
    obtain ⟨h8, h9⟩ := first_edge h5
    have hS : (parts w).S = suf 3 u := by unfold Parts.S; rw [h8]
    have := h4.length
    rw [h2, h3, h8, hS] at this
    exact ⟨h4, h8, h9, hS, h7, this⟩
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := base w₀ hw₀
  have hcard : (suf 3 u ++ [z]).toFinset.card ≤ Fintype.card β := by
    obtain ⟨o, -, -, -, k4, k5⟩ := b1.split_u
    rw [hq, ← b4, ← b3, card_snoc k4, k5]
  obtain ⟨e, he⟩ := exists_naming (β := β) _ hcard
  set k := n - w₀.length with hk
  have hmem : ∀ w ∈ Ω, ∀ a ∈ (parts w).Y, a ∈ suf 3 u ++ [z] := by
    intro w hw a ha
    obtain ⟨c1, -, c3, c4, -⟩ := base w hw
    have := c1.old a (List.mem_append_left _ ha)
    rwa [c4, c3] at this
  have h1 : ∀ w ∈ Ω, Pot β (n - w.length) w ≤
      F ((suf 3 u ++ [z]).map e ++ (parts w).Y.map e) k := by
    intro w hw
    obtain ⟨c1, -, c3, c4, -, c6⟩ := base w hw
    have c7 := Pot_suffix (β := β) c1.suffix (n - w.length)
    have c8 := c1.card
    rw [Pot_eq (w := (parts w).S ++ (parts w).z :: (parts w).Y)
      (suf_self (by rw [hq]; exact c8)) (e := e)] at c7
    · rw [show n - w.length = k by omega] at c7 ⊢
      rw [c4, c3] at c7
      simpa using c7
    · have : ∀ a ∈ (parts w).S ++ (parts w).z :: (parts w).Y, a ∈ suf 3 u ++ [z] := by
        intro a ha
        rw [c4, c3] at ha
        rcases List.mem_append.mp ha with ha | ha
        · exact List.mem_append_left _ ha
        · rcases List.mem_cons.mp ha with rfl | ha
          · simp
          · exact hmem w hw a ha
      exact fun a ha b hb => he a (this a ha) b (this b hb)
  have h2 : ∑ w ∈ Ω, Pot β (n - w.length) w ≤ F ((suf 3 u ++ [z]).map e) (k + r) := by
    refine (sum_le_sum h1).trans ?_
    rw [← sum_image (s := Ω) (g := fun w => (parts w).Y.map e)
      (f := fun v => F ((suf 3 u ++ [z]).map e ++ v) k)]
    · apply sum_F_le
      intro v hv
      obtain ⟨w, hw, rfl⟩ := mem_image.mp hv
      rw [List.length_map, (hΩ w hw).2.1]
    · intro w hw w' hw' hY
      have hw := mem_coe.mp hw
      have hw' := mem_coe.mp hw'
      obtain ⟨c1, c2, c3, c4, -⟩ := base w hw
      obtain ⟨c1', c2', c3', c4', -⟩ := base w' hw'
      have hYY := map_injOn he _ _ (hmem w hw) (hmem w' hw') hY
      have hB : (parts w).B = (parts w').B := by
        have e1 := (hΩ w hw).2.2.trans (hΩ w' hw').2.2.symm
        have e2 := c1.len
        have e3 := c1'.len
        unfold Parts.δ at e1
        rw [c4, c4'] at e1
        rw [c4] at e2
        rw [c4'] at e3
        have e4 : (parts w).B.length = (parts w').B.length := by omega
        exact (List.suffix_of_suffix_length_le (c2 ▸ c1.dec.suffix) (c2' ▸ c1'.dec.suffix)
          e4.le).eq_of_length e4
      rw [c1.dec.eq, c1'.dec.eq, c2, c3, hYY, hB, c2', c3']
  unfold costAt
  rw [if_pos (by omega), Pot_eq (suf_self hcard) he,
    show n - (u.length + 1) - ((suf 3 u).length + 2 + (r + δ)) = k + r by omega]
  exact_mod_cast h2

/-- All costs with `r + δ ≥ ρ` that an edge can have as a first payer. -/
noncomputable def keep (β : Type) [Fintype β] [Inhabited β] (j ρ : ℕ) (S : List α) (z : α) : ℝ :=
  ∑ m ∈ (range (j + 1)).filter (ρ ≤ ·), ((m : ℝ) + 1) * costAt β j (S.length + 2 + m) (S ++ [z])

omit [Nonempty α] in
theorem size_eq (d : Parts α) : d.size = d.Y.length + d.δ := rfl

theorem sum_size (hq : Fintype.card β = 4) {u : List α} {z : α} (ρ : ℕ) :
    ∑ w ∈ (role β choices n 0 (u ++ [z])).filter (fun w => ρ ≤ (parts w).size),
      (Pot β (n - w.length) w : ℝ) ≤ keep β (n - (u.length + 1)) ρ (suf 3 u) z := by
  set Ω := (role β choices n 0 (u ++ [z])).filter (fun w => ρ ≤ (parts w).size) with hΩ
  set j := n - (u.length + 1) with hj
  have hmap : ∀ w ∈ Ω, (parts w).size ∈ (range (j + 1)).filter (ρ ≤ ·) := by
    intro w hw
    obtain ⟨h1, h2⟩ := mem_filter.mp hw
    obtain ⟨h3, h4, -, h5⟩ := mem_role hq h1
    have h6 := h3.length
    rw [(first_edge h4).1] at h6
    refine mem_filter.mpr ⟨mem_range.mpr ?_, h2⟩
    rw [size_eq]; omega
  rw [← sum_fiberwise_of_maps_to hmap]
  unfold keep
  apply sum_le_sum
  intro m _
  have hmap' : ∀ w ∈ Ω.filter (fun w => (parts w).size = m),
      ((parts w).Y.length, (parts w).δ) ∈ HasAntidiagonal.antidiagonal m := by
    intro w hw
    rw [HasAntidiagonal.mem_antidiagonal]
    exact (mem_filter.mp hw).2
  rw [← sum_fiberwise_of_maps_to hmap']
  calc _ ≤ ∑ x ∈ HasAntidiagonal.antidiagonal m,
          costAt β j ((suf 3 u).length + 2 + m) (suf 3 u ++ [z]) := by
        apply sum_le_sum
        rintro ⟨r, δ⟩ hx
        rw [← HasAntidiagonal.mem_antidiagonal.mp hx]
        apply sum_cell hq _ r δ
        intro w hw
        obtain ⟨h1, h2⟩ := mem_filter.mp hw
        have h3 := (mem_filter.mp (mem_filter.mp h1).1).1
        exact ⟨h3, congrArg Prod.fst h2, congrArg Prod.snd h2⟩
    _ = _ := by rw [sum_const, Nat.card_antidiagonal, nsmul_eq_mul]; push_cast; ring

/-- Small squares are treated separately, the others are bounded by `keep`. -/
theorem kept_le (hq : Fintype.card β = 4) {u : List α} {z : α} (ρ : ℕ) :
    kept β choices n (u ++ [z]) ≤ keep β (n - (u.length + 1)) ρ (suf 3 u) z +
      ∑ w ∈ (role β choices n 0 (u ++ [z])).filter (fun w => (parts w).size < ρ),
        paid β n 0 w := by
  unfold kept
  rw [← sum_filter_add_sum_filter_not _ (fun w => ρ ≤ (parts w).size)]
  simp only [not_le]
  gcongr
  exact (sum_le_sum fun w _ => paid_le 0 w).trans (sum_size hq ρ)

theorem kept_le_keep (hq : Fintype.card β = 4) {u : List α} {z : α} (ρ : ℕ)
    (h : ∀ w ∈ role β choices n 0 (u ++ [z]), (parts w).size < ρ → (parts w).row = .second) :
    kept β choices n (u ++ [z]) ≤ keep β (n - (u.length + 1)) ρ (suf 3 u) z := by
  refine (kept_le hq ρ).trans (le_of_eq ?_)
  rw [add_eq_left]
  apply sum_eq_zero
  intro w hw
  obtain ⟨h1, h2⟩ := mem_filter.mp hw
  unfold paid
  rw [h w h1 h2]; simp [pay]

omit [Inhabited β] in
theorem S_of_role (hq : Fintype.card β = 4) {u w : List α} {z : α}
    (hw : w ∈ role β choices n 0 (u ++ [z])) : (parts w).S = suf 3 u := by
  unfold Parts.S
  rw [(first_edge (mem_role hq hw).2.1).1]

/-- Every type: in particular three or four letters, not of type `0121`. -/
theorem kept_short (hq : Fintype.card β = 4) (u : List α) (z : α) :
    kept β choices n (u ++ [z]) ≤ keep β (n - (u.length + 1)) 0 (suf 3 u) z :=
  kept_le_keep hq 0 fun _ _ h => absurd h (Nat.not_lt_zero _)

/-- Type `0121`: half of the shortest cost is paid by the second payer. -/
theorem kept_half (hq : Fintype.card β = 4) {u : List α} {z : α} (hS : Half (suf 3 u)) :
    kept β choices n (u ++ [z]) ≤ keep β (n - (u.length + 1)) 1 (suf 3 u) z +
      1/2 * costAt β (n - (u.length + 1)) 6 (suf 3 u ++ [z]) := by
  refine (kept_le hq 1).trans ?_
  gcongr
  obtain ⟨a, b, c, hS'⟩ := hS
  have h7 : ¬ Seven (suf 3 u) := by
    rintro ⟨x, y, t, hx⟩; rw [hS'] at hx; simp at hx
  set Ω := (role β choices n 0 (u ++ [z])).filter (fun w => (parts w).size < 1) with hΩ
  have h1 : ∀ w ∈ Ω, paid β n 0 w = 1/2 * (Pot β (n - w.length) w : ℝ) := by
    intro w hw
    obtain ⟨h2, h3⟩ := mem_filter.mp hw
    have hrow : (parts w).row = .half := by
      unfold Parts.row
      rw [S_of_role hq h2, if_neg h7, if_pos ⟨a, b, c, hS'⟩, if_pos (by omega)]
    unfold paid
    rw [hrow]; simp [pay]
  rw [sum_congr rfl h1, ← mul_sum]
  gcongr
  have h4 := sum_cell (n := n) (choices := choices) hq (u := u) (z := z) Ω 0 0 (by
    intro w hw
    obtain ⟨h2, h3⟩ := mem_filter.mp hw
    rw [size_eq] at h3
    exact ⟨h2, by omega, by omega⟩)
  rwa [show (suf 3 u).length + 2 + (0 + 0) = 6 by rw [hS']; rfl] at h4

/-- Not dead, at least five letters. -/
theorem kept_live (hq : Fintype.card β = 4) {u : List α} {z : α} (h7 : ¬ Seven (suf 3 u))
    (hD : ¬ Dead (suf 3 u)) (hl : 5 ≤ (suf 3 u).length) :
    kept β choices n (u ++ [z]) ≤ keep β (n - (u.length + 1)) 1 (suf 3 u) z := by
  apply kept_le_keep hq
  intro w hw hs
  have hH : ¬ Half (suf 3 u) := by
    rintro ⟨x, y, t, hx⟩; rw [hx] at hl; simp at hl
  unfold Parts.row
  rw [S_of_role hq hw, if_neg h7, if_neg hH, if_neg (by omega), if_neg hD,
    if_pos (Or.inl (by omega))]

/-- Not dead, at least ten letters, and only one letter can follow. -/
theorem kept_live_one (hq : Fintype.card β = 4) {u : List α} {z : α} (h7 : ¬ Seven (suf 3 u))
    (hD : ¬ Dead (suf 3 u)) (hl : 10 ≤ (suf 3 u).length)
    (h1 : ((suf 3 u).toFinset.filter fun y => Good (suf 3 u ++ [y])).card = 1) :
    kept β choices n (u ++ [z]) ≤ keep β (n - (u.length + 1)) 2 (suf 3 u) z := by
  apply kept_le_keep hq
  intro w hw hs
  have hH : ¬ Half (suf 3 u) := by
    rintro ⟨x, y, t, hx⟩; rw [hx] at hl; simp at hl
  unfold Parts.row
  rw [S_of_role hq hw, if_neg h7, if_neg hH, if_neg (by omega), if_neg hD,
    if_pos (Or.inr ⟨by omega, hl, h1⟩)]

/-- Dead, not `0102010`. For `r < 3` the last term needs `Z t S` at the end of the history. -/
theorem kept_dead (hq : Fintype.card β = 4) {u : List α} {z : α} (h7 : ¬ Seven (suf 3 u))
    (hD : Dead (suf 3 u)) :
    kept β choices n (u ++ [z]) ≤ keep β (n - (u.length + 1)) 5 (suf 3 u) z +
      ∑ r ∈ (range 4).filter (fun r => ∃ t, ((suf 3 u).drop ((suf 3 u).length - 3)).drop r ++
          t :: suf 3 u <:+ suf 4 u),
        costAt β (n - (u.length + 1)) ((suf 3 u).length + r + 5)
          (suf 3 u ++ z :: ((suf 3 u).drop ((suf 3 u).length - 3)).take r) := by
  refine (kept_le hq 5).trans ?_
  gcongr
  rw [← sum_filter_ne_zero]
  have base : ∀ w ∈ ((role β choices n 0 (u ++ [z])).filter (fun w => (parts w).size < 5)).filter
      (fun w => paid β n 0 w ≠ 0), IsParts w (parts w) ∧ w.length ≤ n ∧ (parts w).u = u ∧
        (parts w).z = z ∧ (parts w).S = suf 3 u ∧
        (parts w).Y ++ (parts w).Z = (suf 3 u).drop ((suf 3 u).length - 3) ∧
        (parts w).Z.length + (parts w).Y.length = 3 ∧
        (parts w).B = (parts w).Z ++ (parts w).t :: suf 3 u := by
    intro w hw
    obtain ⟨h1, h2⟩ := mem_filter.mp hw
    obtain ⟨h1, h3⟩ := mem_filter.mp h1
    obtain ⟨h4, h5, h6, h8⟩ := mem_role hq h1
    have hS := S_of_role hq h1
    have hrow : (parts w).row = .first := by
      have h9 : pay (theta (parts w)) (parts w).row 0 ≠ 0 := left_ne_zero_of_mul h2
      by_contra hne
      have h10 : (parts w).row = .half ∨ (parts w).row = .split := by
        cases hc : (parts w).row <;> simp_all [pay]
      rcases h10 with h10 | h10
      · obtain ⟨⟨a, b, c, h11⟩, -⟩ := size_of_half h10
        obtain ⟨o, -, -, -, -, k5⟩ := h4.split_u
        have := seven_of_dead (h4.good_S h6) k5 (hS ▸ hD) (by rw [h11]; simp)
        exact h7 (hS ▸ this)
      · exact h7 (hS ▸ (size_of_split h10).1)
    obtain ⟨x, y, h9, h10, -⟩ := first_shape h4 h6 hrow (hS ▸ h7) (hS ▸ hD) (by omega)
    have hlen := congrArg List.length h9
    simp only [List.length_append, List.length_cons, List.length_nil] at hlen
    refine ⟨h4, h8, (first_edge h5).1, (first_edge h5).2, hS, ?_, by omega, by rw [h10, hS]⟩
    -- `U = xyxzxyx` is a suffix of `S z xyx`
    have hU : (parts w).U = [x, y, x, (parts w).z, x, y, x] := by
      have hd : Dead (parts w).U := by
        by_contra hn
        have hs := h3
        unfold Parts.row at hrow
        rw [hS, if_neg h7] at hrow
        split_ifs at hrow with q1 q2 q3 q4
        all_goals first | omega | exact hn (by assumption) | skip
        · rw [← hS] at q1
          obtain ⟨a, b, c, q⟩ := q1
          obtain ⟨o, -, -, -, -, k5⟩ := h4.split_u
          exact h7 (hS ▸ seven_of_dead (h4.good_S h6) k5 (hS ▸ hD) (by rw [q]; simp))
        · obtain ⟨o, -, -, -, -, k5⟩ := h4.split_u
          exact h7 (hS ▸ seven_of_dead (h4.good_S h6) k5 (hS ▸ hD) (by rw [hS]; omega))
      obtain ⟨x', y', h11, h12⟩ := h4.dead_U h6 (by omega) hd
      rw [h9] at h11
      simp only [List.cons.injEq, and_true] at h11
      rw [h12, h11.1, h11.2.1]
    have h11 : (parts w).U <:+ (parts w).S ++ (parts w).z :: ((parts w).Y ++ (parts w).Z) := by
      rw [h4.U_eq]; exact suf_suffix _ _
    rw [hU, h9] at h11
    have h12 : [x, y, x] <:+ (parts w).S := by
      obtain ⟨A, hA⟩ := h11
      refine ⟨A, ?_⟩
      have : (A ++ [x, y, x]) ++ (parts w).z :: [x, y, x] =
        (parts w).S ++ (parts w).z :: [x, y, x] := by rw [← hA]; simp
      exact List.append_cancel_right this
    rw [h9, ← hS]
    obtain ⟨A, hA⟩ := h12
    rw [← hA]
    simp
  apply sum_le_of_injOn (fun w => (parts w).Y.length)
    (g := fun r => costAt β (n - (u.length + 1)) ((suf 3 u).length + r + 5)
          (suf 3 u ++ z :: ((suf 3 u).drop ((suf 3 u).length - 3)).take r))
  · intro w hw
    obtain ⟨b1, -, b3, b4, b5, b6, b7, b8⟩ := base w hw
    refine mem_filter.mpr ⟨mem_range.mpr (by omega), (parts w).t, ?_⟩
    rw [← b6, List.drop_left, ← b8]
    apply suf_max (b3 ▸ b1.dec.suffix)
    rw [b8]
    have c1 : ∀ a ∈ (parts w).Z ++ (parts w).t :: suf 3 u, a ∈ suf 3 u ++ [(parts w).t] := by
      intro a ha
      have c2 : ∀ a ∈ (parts w).Z, a ∈ suf 3 u := by
        intro a ha
        have : a ∈ (suf 3 u).drop ((suf 3 u).length - 3) := by
          rw [← b6]; exact List.mem_append_right _ ha
        exact List.mem_of_mem_drop this
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ha ⊢
      rcases ha with ha | ha | ha
      · exact Or.inl (c2 a ha)
      · exact Or.inr ha
      · exact Or.inl ha
    have c3 : ((parts w).Z ++ (parts w).t :: suf 3 u).toFinset.card ≤
        (suf 3 u ++ [(parts w).t]).toFinset.card := card_le_card fun a ha =>
      List.mem_toFinset.mpr (c1 a (List.mem_toFinset.mp ha))
    refine c3.trans ?_
    rw [List.toFinset_append]
    refine (card_union_le _ _).trans ?_
    have := suf_card 3 u
    rw [show [(parts w).t].toFinset.card = 1 from rfl]
    omega
  · intro w hw w' hw' hY
    obtain ⟨b1, -, b3, b4, b5, b6, b7, b8⟩ := base w hw
    obtain ⟨b1', -, b3', b4', b5', b6', b7', b8'⟩ := base w' hw'
    refine b1.ext b1' ?_ hY ?_
    · rw [b1.v_eq, b1'.v_eq, b3, b3', b4, b4', b6, b6']
    · rw [b8, b8']; simp only [List.length_append, List.length_cons]; omega
  · intro w hw
    obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ := base w hw
    refine (paid_le 0 w).trans ?_
    have c1 := b1.length
    have c2 : (parts w).δ = (parts w).Z.length := by
      unfold Parts.δ; rw [b8, b5, List.length_append, List.length_cons]; omega
    have c3 := charge_le (β := β) b1 b2 (l := u.length + 1)
      (e := (suf 3 u).length + (parts w).Y.length + 5) (by rw [c1, c2, b3, b5]; omega)
    rw [b5, b4] at c3
    rwa [← b6, List.take_left]
  · intro x _; exact costAt_nonneg _ _ _

/-! ### Type `0102010` -/

theorem sqFree_of_good {l : List ℕ} (h : Good l) : Split.sqFree l = true := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have h1 := ih (Good.right (x := [a]) h)
    unfold Split.sqFree Split.startSq
    simp only [h1, Bool.and_true, Bool.not_eq_true', List.any_eq_false, List.mem_range,
      beq_iff_eq]
    intro p hp he
    apply h [] ((a :: l).take (p + 1)) (((a :: l).drop (p + 1)).drop (p + 1)) (by simp)
    conv_lhs => rw [← List.take_append_drop (p + 1) (a :: l),
      ← List.take_append_drop (p + 1) ((a :: l).drop (p + 1)), ← he]
    simp

theorem mem_words {k : ℕ} {v : List ℕ} : v ∈ Split.words k ↔ v.length = k ∧ ∀ x ∈ v, x ≤ 3 := by
  induction k generalizing v with
  | zero =>
    simp only [Split.words, List.mem_singleton]
    constructor
    · rintro rfl; simp
    · rintro ⟨h, -⟩; exact List.length_eq_zero_iff.mp h
  | succ k ih =>
    simp only [Split.words, List.mem_flatMap, List.mem_map]
    constructor
    · rintro ⟨a, ha, v', hv', rfl⟩
      obtain ⟨h1, h2⟩ := ih.mp hv'
      refine ⟨by simp [h1], ?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha; omega
      · exact h2 x hx
    · rintro ⟨h1, h2⟩
      rcases v with _ | ⟨a, v⟩
      · simp at h1
      · refine ⟨a, ?_, v, ih.mpr ⟨by simpa using h1, fun x hx => h2 x (by simp [hx])⟩, rfl⟩
        have := h2 a (by simp)
        simp only [List.mem_cons, List.not_mem_nil, or_false]; omega

/-- The last five letters before the block of three letters, or all of them. -/
noncomputable def ctxOf (u : List α) : List α :=
  let front := u.take (u.length - (suf 3 u).length)
  front.drop (front.length - 5)

/-- Names for all letters that matter at a first payer after `0102010`. -/
structure EdgeNames (u : List α) (z : α) (e : α → ℕ) : Prop where
  map_S : (suf 3 u).map e = [0, 1, 0, 2, 0, 1, 0]
  map_z : e z = 3
  inj : ∀ x ∈ ctxOf u ++ suf 3 u ++ [z], ∀ y ∈ ctxOf u ++ suf 3 u ++ [z], e x = e y → x = y

omit [Nonempty α] in
/-- The end of the history before `S`, and the part of the root before `S`. -/
theorem ctx_front {w : List α} {d : Parts α} (h : IsParts w d) (hs : d.size ≤ 4) :
    ∃ A o, d.B = A ++ o :: d.S ∧ A.length = d.δ ∧ d.δ + 1 ≤ d.ctx.length ∧
      d.ctx.drop (d.ctx.length - (d.δ + 1)) = A ++ [o] ∧ d.Z ++ [d.t] <+: A ++ [o] ∧
      d.ctx ++ d.S <:+ d.u := by
  obtain ⟨o, k1, -⟩ := h.split_u
  obtain ⟨A, h1, h2, h3⟩ := h.second_copy k1
  have hlen := h.len
  have hδ : d.δ = A.length := h2.symm
  rw [size_eq, hδ] at hs
  have hB : d.B.length = d.S.length + 1 + A.length := by rw [h1]; simp; omega
  obtain ⟨x, hx⟩ := h.dec.suffix
  have hu : d.u = (x ++ (A ++ [o])) ++ d.S := by rw [← hx, h1]; simp
  have hf : d.u.take (d.u.length - d.S.length) = x ++ (A ++ [o]) := by
    conv_lhs => rw [hu]
    rw [List.length_append, Nat.add_sub_cancel, List.take_left']
    rfl
  have hc : d.ctx = (x ++ (A ++ [o])).drop ((x ++ (A ++ [o])).length - 5) := by
    unfold Parts.ctx; rw [hf]
  have hcl : d.ctx.length = min 5 (x.length + (A.length + 1)) := by rw [hc]; simp; omega
  refine ⟨A, o, h1, hδ.symm, by omega, ?_, ?_, ?_⟩
  · rw [hδ, hcl, hc, List.drop_drop]
    apply List.drop_left'
    simp; omega
  · apply List.prefix_of_prefix_length_le (l₃ := A ++ o :: (d.S ++ d.z :: d.Y))
    · rw [h3]; exact ⟨d.R, by simp⟩
    · exact ⟨d.S ++ d.z :: d.Y, by simp⟩
    · simp; omega
  · rw [hc, hu]
    obtain ⟨y, hy⟩ := List.drop_suffix ((x ++ (A ++ [o])).length - 5) (x ++ (A ++ [o]))
    exact ⟨y, by rw [← List.append_assoc, hy]⟩

theorem kept_seven (hq : Fintype.card β = 4) {u : List α} {z : α} {e : α → ℕ}
    (he : EdgeNames u z e) :
    kept β choices n (u ++ [z]) ≤ keep β (n - (u.length + 1)) 5 (suf 3 u) z +
      ∑ x ∈ (Split.cellList ((ctxOf u).map e)).toFinset,
        (Split.weight ((ctxOf u).map e) x : ℝ) / 64 *
          costAt β (n - (u.length + 1)) (9 + x.1 + 2 * x.2.length) (Split.S7 ++ 3 :: x.2) := by
  refine (kept_le hq 5).trans ?_
  gcongr
  rw [← sum_filter_ne_zero]
  set c := (ctxOf u).map e with hc
  have hSe : (suf 3 u).length = 7 := by simpa using congrArg List.length he.map_S
  have h7 : Seven (suf 3 u) := by
    have h1 := he.map_S
    have h2 := he.inj
    generalize suf 3 u = S at h1 h2 hSe
    rcases S with _ | ⟨a, _ | ⟨b, _ | ⟨a1, _ | ⟨t, _ | ⟨a2, _ | ⟨b1, _ | ⟨a3, _ | ⟨x, S⟩⟩⟩⟩⟩⟩⟩⟩ <;>
      simp at hSe
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at h1
    obtain ⟨q0, q1, q2, q3, q4, q5, q6⟩ := h1
    have r1 := h2 a1 (by simp) a (by simp) (q2.trans q0.symm)
    have r2 := h2 a2 (by simp) a (by simp) (q4.trans q0.symm)
    have r3 := h2 a3 (by simp) a (by simp) (q6.trans q0.symm)
    have r4 := h2 b1 (by simp) b (by simp) (q5.trans q1.symm)
    exact ⟨a, b, t, by rw [r1, r2, r3, r4]⟩
  have small : ∀ x ∈ ctxOf u ++ suf 3 u ++ [z], (e x ≤ 3 ↔ x ∈ suf 3 u ++ [z]) := by
    intro x hx
    constructor
    · intro h
      have h1 : e x ∈ (suf 3 u ++ [z]).map e := by
        rw [List.map_append, he.map_S, List.map_singleton, he.map_z]
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]; omega
      obtain ⟨y, hy, hxy⟩ := List.mem_map.mp h1
      rw [he.inj x hx y (by
        rcases List.mem_append.mp hy with hy | hy
        · simp [hy]
        · exact List.mem_append_right _ hy) hxy.symm]
      exact hy
    · intro h
      have h1 : e x ∈ (suf 3 u ++ [z]).map e := List.mem_map_of_mem h
      rw [List.map_append, he.map_S, List.map_singleton, he.map_z] at h1
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h1; omega
  have base : ∀ w ∈ ((role β choices n 0 (u ++ [z])).filter (fun w => (parts w).size < 5)).filter
      (fun w => paid β n 0 w ≠ 0), IsParts w (parts w) ∧ w.length ≤ n ∧ (parts w).u = u ∧
        (parts w).z = z ∧ (parts w).S = suf 3 u ∧
        (∀ a ∈ (parts w).Y ++ (parts w).Z, a ∈ suf 3 u ++ [z]) ∧
        Split.cellZ c (parts w).δ = (parts w).Z.map e ∧
        ((parts w).δ, (parts w).Y.map e) ∈ Split.cellList c ∧
        pay (theta (parts w)) (parts w).row 0 ≤
          (Split.weight c ((parts w).δ, (parts w).Y.map e) : ℝ) / 64 := by
    intro w hw
    obtain ⟨h1, h2⟩ := mem_filter.mp hw
    obtain ⟨h1, h3⟩ := mem_filter.mp h1
    obtain ⟨h4, h5, h6, h8⟩ := mem_role hq h1
    have hS := S_of_role hq h1
    obtain ⟨hu, hz⟩ := first_edge h5
    have hctx : (parts w).ctx = ctxOf u := by unfold Parts.ctx ctxOf Parts.S; rw [hu]
    have hold : ∀ a ∈ (parts w).Y ++ (parts w).Z, a ∈ suf 3 u ++ [z] := by
      have := h4.old; rwa [hS, hz] at this
    obtain ⟨A, o, a1, a2, a3, a4, a5, a6⟩ := ctx_front h4 (by omega)
    rw [hctx] at a3 a4 a6
    have hall : ∀ a ∈ suf 3 u ++ [z], a ∈ ctxOf u ++ suf 3 u ++ [z] := by
      intro a ha
      rcases List.mem_append.mp ha with ha | ha
      · simp [ha]
      · exact List.mem_append_right _ ha
    have htc : (parts w).t ∈ ctxOf u := by
      have : (parts w).t ∈ A ++ [o] := a5.subset (by simp)
      rw [← a4] at this
      exact List.mem_of_mem_drop this
    have htn : ¬ e (parts w).t ≤ 3 := by
      rw [small _ (by simp [htc])]
      have := h4.new
      rwa [hS, hz] at this
    have hfront : Split.front c (parts w).δ = (A ++ [o]).map e := by
      unfold Split.front
      rw [hc, List.length_map, ← List.map_drop, a4]
    obtain ⟨X, hX⟩ := a5
    have hfront' : Split.front c (parts w).δ =
        (parts w).Z.map e ++ (e (parts w).t :: X.map e) := by
      rw [hfront, ← hX]; simp
    have hZ : Split.cellZ c (parts w).δ = (parts w).Z.map e := by
      unfold Split.cellZ
      rw [hfront', List.takeWhile_append_of_pos]
      · rw [List.takeWhile_cons_of_neg (by simpa [Nat.ble_eq] using htn), List.append_nil]
      · intro x hx
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
        have h9 := hold y (List.mem_append_right _ hy)
        simpa [Nat.ble_eq] using (small y (hall y h9)).mpr h9
    have hT : Split.cellT c (parts w).δ = e (parts w).t := by
      unfold Split.cellT
      rw [hZ, hfront', List.drop_left]; rfl
    have hE : (parts w).Y.map e ++ Split.cellZ c (parts w).δ =
        ((parts w).Y ++ (parts w).Z).map e := by rw [hZ, List.map_append]
    have hTN : TableNames (parts w) e := by
      refine ⟨by rw [hS]; exact he.map_S, by rw [hz]; exact he.map_z, ?_⟩
      rw [hctx, hS, hz]
      intro x hx y hy
      apply he.inj
      · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
        rcases hx with (hx | hx) | hx | hx
        · exact Or.inl (Or.inl hx)
        · exact Or.inl (Or.inr hx)
        · exact Or.inr hx
        · rw [hx]; exact Or.inl (Or.inl htc)
      · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hy ⊢
        rcases hy with hy | hy | hy
        · exact Or.inl (Or.inr hy)
        · exact Or.inr hy
        · rw [hy]; exact Or.inl (Or.inl htc)
    have hsz : (parts w).size = (parts w).Y.length + (parts w).δ := rfl
    -- only two rows leave something with the first payer
    have hrow : ((parts w).row = .first ∧ Dead (parts w).U) ∨ (parts w).row = .split := by
      have h9 : pay (theta (parts w)) (parts w).row 0 ≠ 0 := left_ne_zero_of_mul h2
      by_cases hd : 5 ≤ (parts w).size ∨ Dead (parts w).U
      · left
        refine ⟨?_, hd.resolve_left (by omega)⟩
        unfold Parts.row
        rw [if_pos (by rw [hS]; exact h7), if_pos hd]
      · by_cases hl : (parts w).Late
        · exfalso
          have : (parts w).row = .fourth := by
            unfold Parts.row
            rw [if_pos (by rw [hS]; exact h7), if_neg hd, if_pos hl]
          rw [this] at h9
          simp [pay] at h9
        · right
          unfold Parts.row
          rw [if_pos (by rw [hS]; exact h7), if_neg hd, if_neg hl]
    have hdead : Dead (parts w).U → ((parts w).Y ++ (parts w).Z).map e = [0, 1, 0] := by
      intro hd
      obtain ⟨x, y, h9, h10⟩ := h4.dead_U h6 (by omega) hd
      have h11 : (parts w).U <:+ (parts w).S ++ (parts w).z :: ((parts w).Y ++ (parts w).Z) := by
        rw [h4.U_eq]; exact suf_suffix _ _
      rw [h9, h10] at h11
      obtain ⟨D, hD⟩ := h11
      have h12 : D ++ [x, y, x] = (parts w).S := by
        have : (D ++ [x, y, x]) ++ (parts w).z :: [x, y, x] =
          (parts w).S ++ (parts w).z :: [x, y, x] := by rw [← hD]; simp
        exact List.append_cancel_right this
      have h13 := he.map_S
      rw [← hS, ← h12, List.map_append] at h13
      rw [h9]
      exact (List.append_inj' (s₁ := D.map e) (s₂ := [0, 1, 0, 2]) h13 rfl).2
    refine ⟨h4, h8, hu, hz, hS, hold, hZ, ?_, ?_⟩
    · unfold Split.cellList
      rw [List.mem_filter]
      constructor
      · simp only [List.mem_flatMap, List.mem_map, List.mem_range]
        refine ⟨(parts w).δ, ?_, (parts w).Y.map e, ⟨(parts w).Y.length, by omega, ?_⟩, rfl⟩
        · rw [hc, List.length_map]; omega
        · refine mem_words.mpr ⟨by simp, ?_⟩
          intro x hx
          obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
          have h9 := hold y (List.mem_append_left _ hy)
          exact (small y (hall y h9)).mpr h9
      · unfold Split.cellOk
        simp only [hE]
        rw [Bool.and_eq_true]
        constructor
        · apply sqFree_of_good
          have h9 : c ++ Split.S7 ++ 3 :: ((parts w).Y ++ (parts w).Z).map e =
              (ctxOf u ++ suf 3 u ++ z :: ((parts w).Y ++ (parts w).Z)).map e := by
            simp only [List.map_append, List.map_cons, he.map_S, he.map_z, hc, Split.S7]
          rw [h9, good_map]
          · have h10 := h4.good_v h6
            obtain ⟨x, hx⟩ := a6
            rw [h4.v_eq, ← hx, hz, hS] at h10
            exact Good.right (x := x) (by simpa using h10)
          · have h10 : ∀ a ∈ ctxOf u ++ suf 3 u ++ z :: ((parts w).Y ++ (parts w).Z),
                a ∈ ctxOf u ++ suf 3 u ++ [z] := by
              intro a ha
              rcases List.mem_append.mp ha with ha | ha
              · exact List.mem_append_left _ ha
              · rcases List.mem_cons.mp ha with ha | ha
                · simp [ha]
                · exact hall a (hold a ha)
            exact fun a ha b hb => he.inj a (h10 a ha) b (h10 b hb)
        · rcases hrow with ⟨-, hd⟩ | hsp
          · rw [hdead hd]; rfl
          · have h9 := (inGroup_iff h4 hTN _ _).mp (inGroup_of_split h4 hsp hTN)
            have h10 := h9.2.2.2.2.2
            rw [Bool.not_eq_true', Bool.and_eq_false_iff]
            rcases not_and_or.mp h10 with h11 | h11
            · left; exact beq_eq_false_iff_ne.mpr h11
            · right
              rw [List.length_map]
              exact beq_eq_false_iff_ne.mpr h11
    · unfold Split.weight
      simp only [hE, hT, List.length_map]
      rcases hrow with ⟨hr, hd⟩ | hsp
      · rw [if_pos (hdead hd), hr]; simp [pay]
      · split
        · refine (pay_le_one _ _).trans (by norm_num)
        · have h9 := theta_eq h4 (by rw [hS]; exact h7) hTN
          rw [hctx] at h9
          have h10 : Split.share c (((parts w).Y ++ (parts w).Z).map e) (e (parts w).t)
              (parts w).Y.length (parts w).δ ≤ 64 := Nat.min_le_left _ _
          rw [hsp, Nat.cast_sub h10]
          simp only [pay, Matrix.cons_val_zero]
          rw [h9]
          push_cast
          linarith
  apply sum_le_of_injOn (fun w => ((parts w).δ, (parts w).Y.map e))
    (g := fun x => (Split.weight c x : ℝ) / 64 *
      costAt β (n - (u.length + 1)) (9 + x.1 + 2 * x.2.length) (Split.S7 ++ 3 :: x.2))
  · intro w hw
    exact List.mem_toFinset.mpr (base w hw).2.2.2.2.2.2.2.1
  · intro w hw w' hw' hf
    obtain ⟨b1, -, b3, b4, b5, b6, b7, -⟩ := base w hw
    obtain ⟨b1', -, b3', b4', b5', b6', b7', -⟩ := base w' hw'
    obtain ⟨f1, f2⟩ := Prod.mk.inj hf
    have hK : ∀ a ∈ suf 3 u ++ [z], ∀ b ∈ suf 3 u ++ [z], e a = e b → a = b := by
      intro a ha b hb
      exact he.inj a (by rw [List.append_assoc]; exact List.mem_append_right _ ha) b
        (by rw [List.append_assoc]; exact List.mem_append_right _ hb)
    have g1 : (parts w).Y ++ (parts w).Z = (parts w').Y ++ (parts w').Z := by
      apply map_injOn hK _ _ b6 b6'
      rw [List.map_append, List.map_append, f2, ← b7, ← b7', f1]
    refine b1.ext b1' ?_ ?_ ?_
    · rw [b1.v_eq, b1'.v_eq, b3, b3', b4, b4', g1]
    · simpa using congrArg List.length f2
    · have g2 := b1.len
      have g3 := b1'.len
      unfold Parts.δ at f1
      rw [b5] at f1 g2
      rw [b5'] at f1 g3
      omega
  · intro w hw
    obtain ⟨b1, b2, b3, b4, b5, b6, b7, -, b9⟩ := base w hw
    have c1 := b1.length
    have c3 := charge_le (β := β) b1 b2 (l := u.length + 1)
      (e := 9 + (parts w).δ + 2 * (parts w).Y.length) (by rw [c1, b3, b5, hSe]; omega)
    have c4 : ∀ a ∈ (parts w).S ++ (parts w).z :: (parts w).Y, a ∈ ctxOf u ++ suf 3 u ++ [z] := by
      intro a ha
      rw [b5, b4] at ha
      rcases List.mem_append.mp ha with ha | ha
      · simp [ha]
      · rcases List.mem_cons.mp ha with ha | ha
        · simp [ha]
        · rcases List.mem_append.mp (b6 a (List.mem_append_left _ ha)) with ha | ha
          · simp [ha]
          · exact List.mem_append_right _ ha
    have c5 : Split.S7 ++ 3 :: (parts w).Y.map e =
        ((parts w).S ++ (parts w).z :: (parts w).Y).map e := by
      rw [b5, b4, List.map_append, List.map_cons, he.map_S, he.map_z]; rfl
    have c6 : costAt β (n - (u.length + 1)) (9 + (parts w).δ + 2 * (parts w).Y.length)
        (Split.S7 ++ 3 :: (parts w).Y.map e) =
        costAt β (n - (u.length + 1)) (9 + (parts w).δ + 2 * (parts w).Y.length)
          ((parts w).S ++ (parts w).z :: (parts w).Y) := by
      unfold costAt
      rw [c5, Pot_map (by rw [hq]; exact b1.card) fun a ha b hb => he.inj a (c4 a ha) b (c4 b hb)]
    simp only [List.length_map]
    rw [c6]
    unfold paid
    exact mul_le_mul b9 c3 (Nat.cast_nonneg _) (by positivity)
  · intro x _
    exact mul_nonneg (by positivity) (costAt_nonneg _ _ _)

/-! ## What an edge receives -/

/-- The cells `(r, δ)` of squares with `|Y Z| = m` and `r + δ ≤ s`. -/
def cellsOf (m s : ℕ) : Finset (ℕ × ℕ) :=
  (range (m + 1) ×ˢ range (s + 1)).filter fun x => m ≤ x.1 + x.2 ∧ x.1 + x.2 ≤ s

/-- Costs of cells with a common `S`, `z` and `E = Y Z` that arrive at the second payer. -/
noncomputable def arrive (β : Type) [Fintype β] [Inhabited β] (j : ℕ) (S : List α) (z : α)
    (E : List α) (s : ℕ) (c : ℕ × ℕ → ℝ) : ℝ :=
  ∑ x ∈ cellsOf E.length s,
    c x * costAt β j (S.length + 1 + x.2 + 2 * x.1 - E.length) (S ++ z :: E.take x.1)

/-- The first payer that sends costs to an edge after `v`, with the letters between them. -/
structure Sender (v S : List α) (z : α) (E : List α) : Prop where
  good : Good (S ++ z :: E)
  card : S.toFinset.card = 3
  new : z ∉ S
  old : ∀ a ∈ E, a ∈ S ++ [z]
  U : suf 3 v = suf 3 (S ++ z :: E)

/-- Everything that an edge `v t` can receive. -/
inductive Received (β : Type) [Fintype β] [Inhabited β] (j : ℕ) (v : List α) (x : ℝ) : Prop
  | none (h : x = 0)
  | half (a b c z : α) (h : Sender v [a, b, c, b] z [])
      (hx : x ≤ 1/2 * costAt β j 5 [a, b, c, b, z])
  | live (S : List α) (z : α) (h : Sender v S z []) (hD : ¬ Dead S) (h5 : 5 ≤ S.length)
      (hx : x ≤ arrive β j S z [] 0 fun _ => 1)
  | liveOne (S : List α) (z : α) (E : List α) (h : Sender v S z E) (hD : ¬ Dead S)
      (h10 : 10 ≤ S.length) (hE : E.length ≤ 1) (hx : x ≤ arrive β j S z E 1 fun _ => 1)
  | dead (S : List α) (z : α) (E : List α) (h : Sender v S z E) (hD : Dead S) (h11 : 11 ≤ S.length)
      (hE : E.length ≤ 4) (hx : x ≤ arrive β j S z E 4 fun _ => 1)
  | split (S : List α) (z : α) (E : List α) (h : Sender v S z E) (e : α → ℕ)
      (hS : S.map e = Split.S7) (hz : e z = 3)
      (he : ∀ x ∈ S ++ [z], ∀ y ∈ S ++ [z], e x = e y → x = y)
      (row : List (ℕ × ℕ)) (hrow : (E.map e, row) ∈ Split.table) (m p : ℕ) (hp : (m, p) ∈ row)
      (hx : x ≤ arrive β j Split.S7 3 (E.map e) 4 fun y => (Split.entry p y.1 y.2 : ℝ) / 64)
  | third (S : List α) (a b z y : α) (Y : List α) (h11 : 11 ≤ S.length)
      (hv : suf 3 v = [a, b, a, y])
      (hS : [a, b, a] <:+ S) (hY : Y <+: [a, b, a]) (hz : z ∉ S)
      (hx : x ≤ costAt β j (S.length + 1 + Y.length) (S ++ z :: Y))
  | fourth (a b c z y : α) (Y : List α) (hv : suf 3 v = [z, y, a]) (hY : Y <+: [c, z])
      (hz : z ∉ [a, b, a, c, a, b, a])
      (hx : x ≤ costAt β j (6 + Y.length) ([a, b, a, c, a, b, a] ++ z :: Y))

theorem pay_one_ne {θ : ℝ} {c : Row} (h : pay θ c 1 ≠ 0) :
    c = .half ∨ c = .second ∨ c = .split := by
  cases c <;> simp [pay] at h ⊢

theorem pay_two_ne {θ : ℝ} {c : Row} (h : pay θ c 2 ≠ 0) : c = .third := by
  cases c <;> simp [pay] at h ⊢

theorem pay_three_ne {θ : ℝ} {c : Row} (h : pay θ c 3 ≠ 0) : c = .fourth := by
  cases c <;> simp [pay] at h ⊢

/-- A common bound for all squares that arrive at one second payer. -/
theorem arrive_le (hq : Fintype.card β = 4) {v : List α} {t : α} {w₀ : List α}
    (hw₀ : w₀ ∈ role β choices n 1 (v ++ [t])) (s : ℕ) (c : ℕ × ℕ → ℝ) (hc : ∀ x, 0 ≤ c x)
    (h : ∀ w ∈ role β choices n 1 (v ++ [t]), pay (theta (parts w)) (parts w).row 1 ≠ 0 →
      (parts w).size ≤ s ∧
        pay (theta (parts w)) (parts w).row 1 ≤ c ((parts w).Y.length, (parts w).δ)) :
    ∑ w ∈ role β choices n 1 (v ++ [t]), paid β n 1 w ≤ arrive β (n - (v.length + 1))
      (parts w₀).S (parts w₀).z ((parts w₀).Y ++ (parts w₀).Z) s c := by
  rw [← sum_filter_ne_zero]
  obtain ⟨g1, g2, -, -⟩ := mem_role hq hw₀
  obtain ⟨g3, -⟩ := List.append_inj' (show (parts w₀).v ++ [(parts w₀).t] = v ++ [t] from g2) rfl
  have base : ∀ w ∈ (role β choices n 1 (v ++ [t])).filter (fun w => paid β n 1 w ≠ 0),
      IsParts w (parts w) ∧ w.length ≤ n ∧ (parts w).v = v ∧ (parts w).S = (parts w₀).S ∧
        (parts w).z = (parts w₀).z ∧
        (parts w).Y ++ (parts w).Z = (parts w₀).Y ++ (parts w₀).Z ∧
        (parts w).size ≤ s ∧
        pay (theta (parts w)) (parts w).row 1 ≤ c ((parts w).Y.length, (parts w).δ) := by
    intro w hw
    obtain ⟨h1, h2⟩ := mem_filter.mp hw
    obtain ⟨h3, h4, -, h6⟩ := mem_role hq h1
    obtain ⟨h7, -⟩ := List.append_inj' (show (parts w).v ++ [(parts w).t] = v ++ [t] from h4) rfl
    obtain ⟨h8, h9, h10⟩ := h3.last_fresh g1.dec.fresh g1.old ((h7.trans g3.symm).trans g1.v_eq)
    obtain ⟨h11, h12⟩ := h w h1 (left_ne_zero_of_mul h2)
    exact ⟨h3, h6, h7, by unfold Parts.S; rw [h8], h9, h10, h11, h12⟩
  unfold arrive
  apply sum_le_of_injOn (fun w => ((parts w).Y.length, (parts w).δ))
    (g := fun x => c x * costAt β (n - (v.length + 1))
      ((parts w₀).S.length + 1 + x.2 + 2 * x.1 - ((parts w₀).Y ++ (parts w₀).Z).length)
      ((parts w₀).S ++ (parts w₀).z :: ((parts w₀).Y ++ (parts w₀).Z).take x.1))
  · intro w hw
    obtain ⟨b1, -, -, b4, b5, b6, b7, -⟩ := base w hw
    have c1 := b1.len
    have c2 : (parts w).Z.length ≤ (parts w).δ := by unfold Parts.δ; omega
    rw [size_eq] at b7
    rw [← b6]
    refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr ?_, mem_range.mpr ?_⟩, ?_, b7⟩
    · simp only [List.length_append]; omega
    · simp only; omega
    · simp only [List.length_append]; omega
  · intro w hw w' hw' hf
    obtain ⟨b1, -, b3, b4, -⟩ := base w hw
    obtain ⟨b1', -, b3', b4', -⟩ := base w' hw'
    obtain ⟨f1, f2⟩ := Prod.mk.inj hf
    refine b1.ext b1' (b3.trans b3'.symm) f1 ?_
    have g2 := b1.len
    have g3 := b1'.len
    unfold Parts.δ at f2
    rw [b4] at f2 g2
    rw [b4'] at f2 g3
    omega
  · intro w hw
    obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ := base w hw
    have c1 := b1.length_R
    have c2 := congrArg List.length b1.eq
    simp only [List.length_append, List.length_cons] at c2
    have c3 := charge_le (β := β) b1 b2 (l := v.length + 1) (e := (parts w).S.length + 1 +
      (parts w).δ + 2 * (parts w).Y.length - ((parts w).Y ++ (parts w).Z).length)
      (by rw [c2, b3]; omega)
    simp only
    rw [← b6, List.take_left, ← b4, ← b5]
    exact mul_le_mul b8 c3 (Nat.cast_nonneg _) (hc _)
  · intro x _
    exact mul_nonneg (hc x) (costAt_nonneg _ _ _)

theorem sum_single {i : Fin 4} {p w₀ : List α} (hw₀ : w₀ ∈ role β choices n i p)
    (h : ∀ w ∈ role β choices n i p, paid β n i w ≠ 0 → w = w₀) :
    ∑ w ∈ role β choices n i p, paid β n i w = paid β n i w₀ := by
  apply sum_eq_single_of_mem w₀ hw₀
  intro w hw hne
  by_contra h1
  exact hne (h w hw h1)

theorem received_cases (hq : Fintype.card β = 4) (v : List α) (t : α) :
    Received β (n - (v.length + 1)) v (received β choices n (v ++ [t])) := by
  have row1 : ∀ {w : List α}, paid β n 1 w ≠ 0 →
      (parts w).row = .half ∨ (parts w).row = .second ∨ (parts w).row = .split :=
    fun h => pay_one_ne (left_ne_zero_of_mul h)
  have row2 : ∀ {w : List α}, paid β n 2 w ≠ 0 → (parts w).row = .third :=
    fun h => pay_two_ne (left_ne_zero_of_mul h)
  have row3 : ∀ {w : List α}, paid β n 3 w ≠ 0 → (parts w).row = .fourth :=
    fun h => pay_three_ne (left_ne_zero_of_mul h)
  unfold received
  by_cases h3 : ∃ w ∈ role β choices n 3 (v ++ [t]), paid β n 3 w ≠ 0
  · -- two edges after the second payer
    obtain ⟨w₀, hw₀, hne⟩ := h3
    obtain ⟨p1, p2, p3, p4⟩ := mem_role hq hw₀
    have hr := row3 hne
    have s1 : ∑ w ∈ role β choices n 1 (v ++ [t]), paid β n 1 w = 0 := by
      apply sum_eq_zero
      intro w hw
      obtain ⟨q1, q2, -, -⟩ := mem_role hq hw
      by_contra h
      have := fourth_not_second p1 q1 hr (q2.trans p2.symm)
      rcases row1 h with h | h | h <;> simp [this] at h
    have s2 : ∑ w ∈ role β choices n 2 (v ++ [t]), paid β n 2 w = 0 := by
      apply sum_eq_zero
      intro w hw
      obtain ⟨q1, q2, q3, -⟩ := mem_role hq hw
      by_contra h
      exact third_ne_fourth q1 p1 q3 (row2 h) hr (q2.trans p2.symm)
    have s3 := sum_single hw₀ (fun w hw h => by
      obtain ⟨q1, q2, q3, -⟩ := mem_role hq hw
      exact fourth_unique q1 p1 q3 p3 (row3 h) hr (q2.trans p2.symm))
    rw [s1, s2, s3, zero_add, zero_add]
    obtain ⟨a, b, c, R, k1, k2, -, k4, k5, k6, -, k8⟩ := fourth_shape p1 hr
    rw [edge_fourth k4] at p2
    obtain ⟨hv, -⟩ := List.append_inj' p2 rfl
    obtain ⟨o, -, -, -, k9, -⟩ := p1.split_u
    have hl := congrArg List.length k2
    simp only [List.length_append, List.length_cons, List.length_nil] at hl
    refine .fourth a b c (parts w₀).z (parts w₀).t (parts w₀).Y (by rw [← hv]; exact k8)
      ⟨_, k2⟩ (by rw [← k1]; exact k9) ?_
    refine (paid_le 3 w₀).trans ?_
    have c2 := congrArg List.length p1.eq
    have c4 := congrArg List.length hv
    rw [k4] at c2
    simp only [List.length_append, List.length_cons, List.length_nil] at c2 c4
    have := charge_le (β := β) p1 p4 (l := v.length + 1) (e := 6 + (parts w₀).Y.length) (by omega)
    rwa [k1] at this
  by_cases h2 : ∃ w ∈ role β choices n 2 (v ++ [t]), paid β n 2 w ≠ 0
  · -- the edge after the second payer
    obtain ⟨w₀, hw₀, hne⟩ := h2
    obtain ⟨p1, p2, p3, p4⟩ := mem_role hq hw₀
    have hr := row2 hne
    have s1 : ∑ w ∈ role β choices n 1 (v ++ [t]), paid β n 1 w = 0 := by
      apply sum_eq_zero
      intro w hw
      obtain ⟨q1, q2, -, -⟩ := mem_role hq hw
      by_contra h
      have := third_not_second p1 q1 p3 hr (q2.trans p2.symm)
      rcases row1 h with h | h | h <;> simp [this] at h
    have s3 : ∑ w ∈ role β choices n 3 (v ++ [t]), paid β n 3 w = 0 := by
      apply sum_eq_zero
      intro w hw
      by_contra h
      exact h3 ⟨w, hw, h⟩
    have s2 := sum_single hw₀ (fun w hw h => by
      obtain ⟨q1, q2, q3, -⟩ := mem_role hq hw
      exact third_unique q1 p1 q3 p3 (row2 h) hr (q2.trans p2.symm))
    rw [s1, s2, s3, zero_add, add_zero]
    obtain ⟨a, b, o, R, k1, k2, k3, -, k5, k6, -, k8⟩ := third_shape p1 p3 hr
    rw [edge_third k3] at p2
    obtain ⟨hv, -⟩ := List.append_inj' p2 rfl
    obtain ⟨o', -, -, -, k9, -⟩ := p1.split_u
    refine .third (parts w₀).S a b (parts w₀).z (parts w₀).t (parts w₀).Y k5
      (by rw [← hv]; exact k8) ?_ ⟨_, k1⟩ k9 ?_
    · have h11 : (parts w₀).U <:+
          (parts w₀).S ++ (parts w₀).z :: ((parts w₀).Y ++ (parts w₀).Z) := by
        rw [p1.U_eq]; exact suf_suffix _ _
      rw [k1, k2] at h11
      obtain ⟨D, hD⟩ := h11
      refine ⟨D, ?_⟩
      have : (D ++ [a, b, a]) ++ (parts w₀).z :: [a, b, a] =
        (parts w₀).S ++ (parts w₀).z :: [a, b, a] := by rw [← hD]; simp
      exact List.append_cancel_right this
    · refine (paid_le 2 w₀).trans ?_
      have c2 := congrArg List.length p1.eq
      have c4 := congrArg List.length hv
      rw [k3] at c2
      simp only [List.length_append, List.length_cons, List.length_nil] at c2 c4
      exact charge_le p1 p4 (by omega)
  have s2 : ∑ w ∈ role β choices n 2 (v ++ [t]), paid β n 2 w = 0 :=
    sum_eq_zero fun w hw => by by_contra h; exact h2 ⟨w, hw, h⟩
  have s3 : ∑ w ∈ role β choices n 3 (v ++ [t]), paid β n 3 w = 0 :=
    sum_eq_zero fun w hw => by by_contra h; exact h3 ⟨w, hw, h⟩
  rw [s2, s3, add_zero, add_zero]
  by_cases h1 : ∃ w ∈ role β choices n 1 (v ++ [t]), paid β n 1 w ≠ 0
  swap
  · exact .none (sum_eq_zero fun w hw => by by_contra h; exact h1 ⟨w, hw, h⟩)
  -- the second payer
  obtain ⟨w₀, hw₀, hne⟩ := h1
  obtain ⟨p1, p2, p3, p4⟩ := mem_role hq hw₀
  obtain ⟨hv, ht⟩ := List.append_inj' (show (parts w₀).v ++ [(parts w₀).t] = v ++ [t] from p2) rfl
  have ht : (parts w₀).t = t := by simpa using ht
  obtain ⟨o, -, -, -, k4, k5⟩ := p1.split_u
  have hS : ∀ w ∈ role β choices n 1 (v ++ [t]), IsParts w (parts w) ∧
      (parts w).v = (parts w₀).v ∧ (parts w).t = (parts w₀).t ∧ (parts w).S = (parts w₀).S := by
    intro w hw
    obtain ⟨q1, q2, -, -⟩ := mem_role hq hw
    obtain ⟨q3, q4⟩ := List.append_inj' (show (parts w).v ++ [(parts w).t] = v ++ [t] from q2) rfl
    have q5 := q1.last_fresh p1.dec.fresh p1.old ((q3.trans hv.symm).trans p1.v_eq)
    exact ⟨q1, q3.trans hv.symm, (by simpa using q4 : (parts w).t = t).trans ht.symm,
      by unfold Parts.S; rw [q5.1]⟩
  have hsend : Sender v (parts w₀).S (parts w₀).z ((parts w₀).Y ++ (parts w₀).Z) := by
    refine ⟨?_, k5, k4, p1.old, ?_⟩
    · obtain ⟨x, hx⟩ := suf_suffix 4 (parts w₀).v
      have := p1.good_v p3
      rw [← hx, p1.suf_v] at this
      exact this.right
    · rw [← hv]; exact p1.U_eq
  have h4 := (second_shape p1 p3 (row1 hne)).1
  rcases row1 hne with hr | hr | hr
  · -- type `0121`
    obtain ⟨a, b, c, m1, m2, m3, -⟩ := half_shape p1 hr
    rw [m1, m2, m3] at hsend
    have := arrive_le (n := n) (choices := choices) hq hw₀ 0 (fun _ => 1/2)
      (fun _ => by norm_num) (by
      intro w hw hp
      obtain ⟨-, -, -, q4⟩ := hS w hw
      have q5 : (parts w).row = .half := by
        have hH : Half (parts w).S := ⟨a, b, c, q4.trans m1⟩
        rcases pay_one_ne hp with q | q | q
        · exact q
        · exfalso
          have h7 : ¬ Seven (parts w).S := by
            rintro ⟨x, y, s, hx⟩; rw [q4, m1] at hx; simp at hx
          unfold Parts.row at q
          rw [if_neg h7, if_pos hH] at q
          split_ifs at q
        · obtain ⟨⟨x, y, s, hx⟩, -⟩ := size_of_split q
          rw [q4, m1] at hx; simp at hx
      exact ⟨(size_of_half q5).2.le, by rw [q5]; simp [pay]⟩)
    refine .half a b c (parts w₀).z hsend (this.trans (le_of_eq ?_))
    rw [m1, m2, m3]
    unfold arrive
    rw [List.append_nil, List.length_nil, show cellsOf 0 0 = {(0, 0)} from rfl, sum_singleton]
    simp
  · -- a whole cost
    have hrow := hr
    unfold Parts.row at hrow
    split_ifs at hrow
    · -- dead
      have c1 : ¬ Seven (parts w₀).S := by assumption
      have c4 : Dead (parts w₀).S := by assumption
      have h11 : 11 ≤ (parts w₀).S.length := by
        by_contra hn
        exact c1 (seven_of_dead (p1.good_S p3) k5 c4 (by omega))
      refine .dead _ _ _ hsend c4 h11 h4 (arrive_le hq hw₀ 4 _ (fun _ => zero_le_one) ?_)
      intro w hw hp
      refine ⟨?_, pay_le_one _ _⟩
      rcases pay_one_ne hp with q | q | q
      · have := (size_of_half q).2; omega
      · exact (size_of_second q).1
      · exact (size_of_split q).2.1
    · -- not dead
      rename_i c8
      have c4 : ¬ Dead (parts w₀).S := by assumption
      have hrows : ∀ w ∈ role β choices n 1 (v ++ [t]),
          pay (theta (parts w)) (parts w).row 1 ≠ 0 → (parts w).size = 0 ∨ (parts w).size ≤ 1 ∧
            10 ≤ (parts w).S.length ∧
            ((parts w).S.toFinset.filter fun y => Good ((parts w).S ++ [y])).card = 1 := by
        intro w hw hp
        obtain ⟨-, -, -, q4⟩ := hS w hw
        by_contra hn
        have : (parts w).row = .first := by
          unfold Parts.row
          rw [if_neg (by rwa [q4]), if_neg (by rwa [q4]), if_neg (by rwa [q4]),
            if_neg (by rwa [q4]), if_neg hn]
        rcases pay_one_ne hp with q | q | q <;> simp [this] at q
      by_cases h10 : 10 ≤ (parts w₀).S.length ∧
          ((parts w₀).S.toFinset.filter fun y => Good ((parts w₀).S ++ [y])).card = 1
      · have hE : ((parts w₀).Y ++ (parts w₀).Z).length ≤ 1 := by
          have := p1.len
          have hs : (parts w₀).size ≤ 1 := by rcases c8 with c | c <;> omega
          unfold Parts.size at hs
          rw [List.length_append]; omega
        refine .liveOne _ _ _ hsend c4 h10.1 hE (arrive_le hq hw₀ 1 _ (fun _ => zero_le_one) ?_)
        intro w hw hp
        refine ⟨?_, pay_le_one _ _⟩
        rcases hrows w hw hp with q | q <;> omega
      · have hs0 : (parts w₀).size = 0 := c8.resolve_right fun q => h10 q.2
        have hE : (parts w₀).Y ++ (parts w₀).Z = [] := by
          have := p1.len
          unfold Parts.size at hs0
          apply List.length_eq_zero_iff.mp
          rw [List.length_append]; omega
        have key := arrive_le (n := n) (choices := choices) hq hw₀ 0 (fun _ => 1)
          (fun _ => zero_le_one) (by
            intro w hw hp
            refine ⟨?_, pay_le_one _ _⟩
            rcases hrows w hw hp with q | q
            · omega
            · rw [(hS w hw).2.2.2] at q
              exact absurd q.2 h10)
        rw [hE] at hsend key
        exact .live _ _ hsend c4 (by omega) key
  · -- type `0102010`
    have h7 := (size_of_split hr).1
    have hTN := name_tableNames p1 h7
    set e := (parts w₀).name with he
    set c := (parts w₀).ctx.map e with hc
    set E := (parts w₀).Y ++ (parts w₀).Z with hE
    have hinj : ∀ x ∈ (parts w₀).S ++ [(parts w₀).z], ∀ y ∈ (parts w₀).S ++ [(parts w₀).z],
        e x = e y → x = y := by
      intro x hx y hy
      apply hTN.inj
      · rcases List.mem_append.mp hx with hx | hx
        · simp [hx]
        · rw [List.mem_singleton.mp hx]; simp
      · rcases List.mem_append.mp hy with hy | hy
        · simp [hy]
        · rw [List.mem_singleton.mp hy]; simp
    have key : ∑ w ∈ role β choices n 1 (v ++ [t]), paid β n 1 w ≤ arrive β (n - (v.length + 1))
        (parts w₀).S (parts w₀).z E 4 fun y =>
          if Split.inGroup c (E.map e) (e t) y.1 y.2 then
            (Split.share c (E.map e) (e t) y.1 y.2 : ℝ) / 64 else 0 := by
      apply arrive_le hq hw₀ 4 _ (fun _ => by split <;> positivity)
      intro w hw hp
      obtain ⟨q1, q2, q3, q4⟩ := hS w hw
      have q5 : (parts w).row = .split := by
        have hH : ¬ Half (parts w).S := by
          rintro ⟨x, y, s, hx⟩
          obtain ⟨x', y', s', hx'⟩ := h7
          rw [q4, hx'] at hx; simp at hx
        rcases pay_one_ne hp with q | q | q
        · exact absurd (size_of_half q).1 hH
        · exfalso
          unfold Parts.row at q
          rw [if_pos (by rw [q4]; exact h7)] at q
          split_ifs at q
        · exact q
      refine ⟨(size_of_split q5).2.1, ?_⟩
      have h7' : Seven (parts w).S := (size_of_split q5).1
      have hTN' := name_tableNames q1 h7'
      obtain ⟨g1, g2, g3⟩ := same_group q1 p1 q2 q3
      have r1 := inGroup_of_split q1 q5 hTN'
      have r2 : theta (parts w) = _ := theta_eq q1 h7' hTN'
      rw [g1, g2, g3, q3, ht] at r1 r2
      simp only
      rw [if_pos r1, ← r2, q5]
      simp [pay]
    -- the names of the letters lead to an entry of the table
    have named : ∀ p, Split.packed (E.map e) (Split.mask c (E.map e) (e t)) = p →
        ∑ w ∈ role β choices n 1 (v ++ [t]), paid β n 1 w ≤ arrive β (n - (v.length + 1))
          Split.S7 3 (E.map e) 4 fun y => (Split.entry p y.1 y.2 : ℝ) / 64 := by
      rintro p rfl
      refine key.trans ?_
      unfold arrive
      rw [List.length_map]
      apply sum_le_sum
      intro y _
      have g1 : Split.S7 ++ 3 :: (E.map e).take y.1 =
          ((parts w₀).S ++ (parts w₀).z :: E.take y.1).map e := by
        rw [← List.map_take, List.map_append (l₁ := (parts w₀).S), List.map_cons, hTN.S, hTN.z]
        rfl
      have g2 : ∀ a ∈ (parts w₀).S ++ (parts w₀).z :: E.take y.1,
          a ∈ (parts w₀).S ++ [(parts w₀).z] := by
        intro a ha
        rcases List.mem_append.mp ha with ha | ha
        · exact List.mem_append_left _ ha
        · rcases List.mem_cons.mp ha with rfl | ha
          · simp
          · exact p1.old a (List.mem_of_mem_take ha)
      have g3 : ((parts w₀).S ++ (parts w₀).z :: E.take y.1).toFinset.card ≤ Fintype.card β := by
        rw [hq, ← show ((parts w₀).S ++ [(parts w₀).z]).toFinset.card = 4 by
          rw [card_snoc k4, k5]]
        exact card_le_card fun a ha => List.mem_toFinset.mpr (g2 a (List.mem_toFinset.mp ha))
      have g4 : ∀ i l, costAt β i l (Split.S7 ++ 3 :: (E.map e).take y.1) =
          costAt β i l ((parts w₀).S ++ (parts w₀).z :: E.take y.1) := by
        intro i l
        unfold costAt
        rw [g1, Pot_map g3 fun a ha b hb => hinj a (g2 a ha) b (g2 b hb)]
      have g5 : (parts w₀).S.length = Split.S7.length := by
        have := congrArg List.length hTN.S
        rwa [List.length_map] at this
      rw [g4, g5]
      apply mul_le_mul_of_nonneg_right _ (costAt_nonneg _ _ _)
      beta_reduce
      split
      · exact le_rfl
      · positivity
    rcases Split.packed_mem (E.map e) (Split.mask c (E.map e) (e t)) with h0 | ⟨row, r1, r2⟩
    · refine .none (le_antisymm ((named 0 h0).trans (le_of_eq ?_))
        (sum_nonneg fun w _ => paid_nonneg 1 w))
      unfold arrive
      apply sum_eq_zero
      intro y _
      simp [Split.entry]
    · exact .split _ _ _ hsend e hTN.S hTN.z hinj row r1 _ _ r2 (named _ rfl)

/-- Long and dead words receive nothing. -/
theorem received_eq_zero (hq : Fintype.card β = 4) {v : List α} {t : α}
    (h : 9 ≤ (suf 3 v).length ∨ Dead (suf 3 v)) : received β choices n (v ++ [t]) = 0 := by
  have z1 : ∑ w ∈ role β choices n 1 (v ++ [t]), paid β n 1 w = 0 := by
    apply sum_eq_zero
    intro w hw
    obtain ⟨q1, q2, q3, -⟩ := mem_role hq hw
    obtain ⟨hv, -⟩ := List.append_inj' (show (parts w).v ++ [(parts w).t] = v ++ [t] from q2) rfl
    by_contra hne
    have h1 := second_shape q1 q3 (pay_one_ne (left_ne_zero_of_mul hne))
    unfold Parts.U at h1
    rw [hv] at h1
    rcases h with h | h
    · omega
    · exact h1.2.2 h
  -- a dead word has at least seven letters
  have short : ∀ s : List α, s.length ≤ 6 → Good s → s.toFinset.card = 3 → suf 3 v = s → False := by
    intro s h1 h2 h3 h4
    rcases h with h | h
    · rw [h4] at h; omega
    · obtain ⟨x, y, c, hx⟩ := seven_of_dead h2 h3 (h4 ▸ h) (by omega)
      rw [hx] at h1; simp at h1
  have good : ∀ {w r : List α} {c : α}, Good w.dropLast → w = v ++ [c] ++ r → Fresh 4 v c →
      Good (suf 3 v) ∧ (suf 3 v).toFinset.card = 3 := by
    intro w r c h1 h2 h3
    have h4 : Good v := good_of_parent h1 (p := v) (r := c :: r) (by rw [h2]; simp) (by simp)
    obtain ⟨x, hx⟩ := suf_suffix 3 v
    rw [← hx] at h4
    obtain ⟨_, _, _, _, h5, _⟩ := h3.split (by omega)
    exact ⟨h4.right, h5⟩
  have z2 : ∑ w ∈ role β choices n 2 (v ++ [t]), paid β n 2 w = 0 := by
    apply sum_eq_zero
    intro w hw
    obtain ⟨q1, q2, q3, -⟩ := mem_role hq hw
    by_contra hne
    have hr := pay_two_ne (left_ne_zero_of_mul hne)
    obtain ⟨a, b, o, R, -, -, k3, -, -, -, k7, k8⟩ := third_shape q1 q3 hr
    rw [edge_third k3] at q2
    obtain ⟨hv, -⟩ := List.append_inj' q2 rfl
    rw [hv] at k7 k8
    obtain ⟨g1, g2⟩ := good q3 (r := R) (c := o) (q1.eq.trans (by rw [k3, ← hv]; simp)) k7
    rw [k8] at g1 g2
    exact short _ (by simp) g1 g2 k8
  have z3 : ∑ w ∈ role β choices n 3 (v ++ [t]), paid β n 3 w = 0 := by
    apply sum_eq_zero
    intro w hw
    obtain ⟨q1, q2, q3, -⟩ := mem_role hq hw
    by_contra hne
    have hr := pay_three_ne (left_ne_zero_of_mul hne)
    obtain ⟨a, b, c, R, -, -, -, k4, -, -, k7, k8⟩ := fourth_shape q1 hr
    rw [edge_fourth k4] at q2
    obtain ⟨hv, -⟩ := List.append_inj' q2 rfl
    rw [hv] at k7 k8
    obtain ⟨g1, g2⟩ := good q3 (r := R) (c := b) (q1.eq.trans (by rw [k4, ← hv]; simp)) k7
    rw [k8] at g1 g2
    exact short _ (by simp) g1 g2 k8
  unfold received
  rw [z1, z2, z3]; simp

end Tree

end LargeLists
