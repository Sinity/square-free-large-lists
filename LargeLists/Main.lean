module

public import LargeLists.Potential

@[expose] public section

/-!
# Square-free words from lists of size at least five

The main theorems are `adaptive` and `lists`; `constant` shows that the bound is attained.
-/

namespace LargeLists

open Finset
open scoped Classical

variable {α : Type}

/-! ## The tree -/

/-- `v` can be written after `u` when the allowed letters are given by `choices`. -/
def Path (choices : List α → Finset α) (u v : List α) : Prop :=
  ∀ v₁ a v₂, v = v₁ ++ a :: v₂ → a ∈ choices (u ++ v₁)

theorem mem_continuations {choices : List α → Finset α} {u v : List α} {n : ℕ} :
    v ∈ continuations choices u n ↔ v.length = n ∧ Path choices u v := by
  induction n generalizing u v with
  | zero =>
    simp only [continuations, mem_singleton]
    constructor
    · rintro rfl; exact ⟨rfl, fun v₁ a v₂ h => by simp at h⟩
    · rintro ⟨h, _⟩; exact List.length_eq_zero_iff.mp h
  | succ n ih =>
    simp only [continuations, mem_biUnion, mem_image]
    constructor
    · rintro ⟨a, ha, v', hv', rfl⟩
      obtain ⟨h1, h2⟩ := ih.mp hv'
      refine ⟨by simp [h1], ?_⟩
      intro v₁ b v₂ h
      cases v₁ with
      | nil =>
        have := (List.cons.inj h).1
        rw [List.append_nil, ← this]; exact ha
      | cons c v₁ =>
        have h3 := List.cons.inj h
        have := h2 v₁ b v₂ h3.2
        rw [← h3.1]; simpa using this
    · rintro ⟨h1, h2⟩
      cases v with
      | nil => simp at h1
      | cons a v' =>
        refine ⟨a, by simpa using h2 [] a v' rfl, v', ih.mpr ⟨by simpa using h1, ?_⟩, rfl⟩
        intro v₁ b v₂ h
        have := h2 (a :: v₁) b v₂ (by rw [h]; rfl)
        simpa using this

section Tree
variable (choices : List α → Finset α)

/-- Vertices of depth `d`. -/
noncomputable def nodes (d : ℕ) : Finset (List α) := continuations choices [] d

/-- Valid vertices of depth `d`. -/
noncomputable def valid (d : ℕ) : Finset (List α) := (nodes choices d).filter Good

variable {choices}

theorem mem_nodes {d : ℕ} {w : List α} : w ∈ nodes choices d ↔ w.length = d ∧ Path choices [] w :=
  mem_continuations

theorem Path.prefix {w p r : List α} (h : Path choices [] w) (he : w = p ++ r) : Path choices [] p := by
  intro v₁ a v₂ hp
  exact h v₁ a (v₂ ++ r) (by rw [he, hp]; simp)

theorem path_snoc {u : List α} {c : α} : Path choices [] (u ++ [c]) ↔ Path choices [] u ∧ c ∈ choices u := by
  constructor
  · intro h
    exact ⟨h.prefix rfl, by simpa using h u c [] rfl⟩
  · rintro ⟨h1, h2⟩ v₁ a v₂ h
    rcases List.eq_nil_or_concat v₂ with rfl | ⟨v', b, rfl⟩
    · obtain ⟨rfl, h3⟩ := List.append_inj' h rfl
      obtain rfl := (List.cons.inj h3).1
      simpa using h2
    · apply h1 v₁ a v'
      rw [List.concat_eq_append, ← List.cons_append, ← List.append_assoc] at h
      exact List.append_inj_left' h rfl

theorem sum_children (d : ℕ) (f : List α → ℝ) :
    ∑ u ∈ valid choices d, ∑ c ∈ choices u, f (u ++ [c]) =
      ∑ w ∈ (nodes choices (d+1)).filter (fun w => Good w.dropLast), f w := by
  rw [sum_sigma']
  apply sum_bij (fun (x : (_ : List α) × α) _ => x.1 ++ [x.2])
  · rintro ⟨u, c⟩ hx
    obtain ⟨h1, h2⟩ := mem_sigma.mp hx
    obtain ⟨h3, h4⟩ := mem_filter.mp h1
    obtain ⟨h5, h6⟩ := mem_nodes.mp h3
    simp only at h2 h4 h5 h6
    refine mem_filter.mpr ⟨mem_nodes.mpr ⟨by simp [h5], path_snoc.mpr ⟨h6, h2⟩⟩, by simpa using h4⟩
  · rintro ⟨u, c⟩ _ ⟨u', c'⟩ _ h
    simp only at h
    obtain ⟨h1, h2⟩ := List.append_inj' h rfl
    simp only [List.cons.injEq, and_true] at h2
    subst h1; subst h2; rfl
  · intro w hw
    obtain ⟨h1, h2⟩ := mem_filter.mp hw
    obtain ⟨h3, h4⟩ := mem_nodes.mp h1
    have hne : w ≠ [] := by rintro rfl; simp at h3
    have he := List.dropLast_append_getLast hne
    rw [← he] at h4
    obtain ⟨h5, h6⟩ := path_snoc.mp h4
    exact ⟨⟨w.dropLast, w.getLast hne⟩, mem_sigma.mpr ⟨mem_filter.mpr
      ⟨mem_nodes.mpr ⟨by simp [h3], h5⟩, h2⟩, h6⟩, he⟩
  · intro _ _; rfl

end Tree

theorem good_of_parent {w p r : List α} (h : Good w.dropLast) (he : w = p ++ r) (hr : r ≠ []) : Good p := by
  rw [he, List.dropLast_append_of_ne_nil hr] at h
  exact h.left

/-! ## Accounting -/

section Account
variable (β : Type) [Fintype β] [Inhabited β] (choices : List α → Finset α) (n : ℕ)

/-- Invalid vertices with a valid parent whose square is not visible to the potential. -/
noncomputable def Err : Finset (List α) :=
  ((range (n+1)).biUnion (nodes choices)).filter fun w =>
    Good w.dropLast ∧ ¬ Good w ∧ Good (suf (Fintype.card β) w)

variable {β choices n}

omit [Inhabited β] in
theorem mem_Err {w : List α} : w ∈ Err β choices n ↔ w.length ≤ n ∧ Path choices [] w ∧
    Good w.dropLast ∧ ¬ Good w ∧ Good (suf (Fintype.card β) w) := by
  unfold Err
  simp only [mem_filter, mem_biUnion, mem_range, mem_nodes]
  constructor
  · rintro ⟨⟨d, h1, h2, h3⟩, h4⟩; exact ⟨by omega, h3, h4⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨⟨w.length, by omega, rfl, h2⟩, h3⟩

omit [Inhabited β] in
theorem Err_dec (hq : 1 ≤ Fintype.card β) {w : List α} (hw : w ∈ Err β choices n) :
    ∃ x : List α × α × List α × List α, Dec (Fintype.card β) w x.1 x.2.1 x.2.2.1 x.2.2.2 := by
  obtain ⟨-, -, h1, h2, h3⟩ := mem_Err.mp hw
  have hne : w ≠ [] := by
    rintro rfl
    apply h2; rw [good_iff]; rintro s p ⟨h, h', -⟩; simp at h'; omega
  have he := List.dropLast_append_getLast hne
  rw [← he] at h2 h3
  obtain ⟨u, z, Y, B, h⟩ := exists_dec hq h1 h2 h3
  rw [he] at h
  exact ⟨⟨u, z, Y, B⟩, h⟩

local notation "qq" => Fintype.card β

/-- The accounting, from depth `m` on. The words of length at most `m` are square-free and
have at most `q` letters, so no edge above depth `m` is fresh and none has to pay. -/
theorem account [Nonempty α] (hq : 5 ≤ Fintype.card β) {m : ℕ} (hm : m ≤ n)
    (hc : ∀ u : List α, Path choices [] u → m ≤ u.length → u.length < n →
      (choices u).card = Fintype.card β)
    (htop : ∀ u : List α, Path choices [] u → u.length ≤ m → u.toFinset.card ≤ Fintype.card β) :
    ∑ w ∈ valid choices m, (Pot β (n - m) w : ℝ) ≤ countFrom choices [] n := by
  set Ω := Err β choices n with hΩ
  -- choose for every charged word its decomposition and both possible payers
  have hd : ∀ w ∈ Ω, ∃ u z Y B, Dec qq w u z Y B := fun w hw => by
    obtain ⟨x, hx⟩ := Err_dec (by omega) hw; exact ⟨_, _, _, _, hx⟩
  choose! u z Y B hD using hd
  have hs : ∀ w ∈ Ω, ∃ v' x Z R, Second qq v' x (u w) (z w) (Y w) (B w) Z R ∧ w = v' ++ [x] ++ R :=
    fun w hw => (hD w hw).second (by omega)
  choose! v' x Z R hS hwR using hs
  let pay : List α → List α := fun w =>
    if Short qq (u w) (Y w) (B w) then v' w ++ [x w] else u w ++ [z w]
  let fee : List α → ℝ := fun v => ∑ w ∈ Ω.filter (fun w => pay w = v), cost β n w
  have hfee0 : ∀ v, 0 ≤ fee v := fun v => sum_nonneg fun w _ => cost_nonneg n w
  have hpay : ∀ w ∈ Ω, ∃ t c r, pay w = t ++ [c] ∧ w = pay w ++ r ∧ r ≠ [] ∧ Fresh qq t c := by
    intro w hw
    by_cases h : Short qq (u w) (Y w) (B w)
    · refine ⟨v' w, x w, R w, by simp only [pay]; rw [ite_eq_left h], by
        simp only [pay]; rw [ite_eq_left h]; exact hwR w hw, ?_,
        (hS w hw).fresh (by omega) (hD w hw)⟩
      intro hR
      have h1 := congrArg List.length (hS w hw).split
      have h2 := (hS w hw).len
      rw [hR] at h1
      simp only [List.length_append, List.length_cons, List.length_nil] at h1
      omega
    · refine ⟨u w, z w, Y w ++ B w ++ z w :: Y w, by simp only [pay]; rw [ite_eq_right h], ?_, by simp,
        (hD w hw).fresh⟩
      simp only [pay]; rw [ite_eq_right h]
      conv_lhs => rw [(hD w hw).eq]
      simp
  have hgu : ∀ w ∈ Ω, Good (u w) := by
    intro w hw
    obtain ⟨_, _, h, _⟩ := mem_Err.mp hw
    exact good_of_parent (p := u w) (r := z w :: Y w ++ B w ++ z w :: Y w) h
      (by conv_lhs => rw [(hD w hw).eq]
          simp) (by simp)
  -- the charges at one edge
  have hedge : ∀ (u₀ : List α) (c : α), (¬ Fresh qq u₀ c → fee (u₀ ++ [c]) ≤ 0) ∧
      (Fresh qq u₀ c → FeeOk β u₀ (n - (u₀.length+1)) (fee (u₀ ++ [c]))) := by
    intro u₀ c
    set Ω₀ := Ω.filter (fun w => pay w = u₀ ++ [c]) with hΩ₀
    set Ω₂ := Ω₀.filter (fun w => Short qq (u w) (Y w) (B w)) with hΩ₂
    set Ω₁ := Ω₀.filter (fun w => ¬ Short qq (u w) (Y w) (B w)) with hΩ₁
    have hsplit : fee (u₀ ++ [c]) = ∑ w ∈ Ω₂, cost β n w + ∑ w ∈ Ω₁, cost β n w :=
      (sum_filter_add_sum_filter_not Ω₀ _ _).symm
    have h2 : ∀ w ∈ Ω₂, w ∈ Ω ∧ Short qq (u w) (Y w) (B w) ∧ v' w = u₀ ∧ x w = c := by
      intro w hw
      obtain ⟨h3, h4⟩ := mem_filter.mp hw
      obtain ⟨h5, h6⟩ := mem_filter.mp h3
      simp only [pay] at h6
      rw [ite_eq_left h4] at h6
      obtain ⟨h7, h8⟩ := List.append_inj' h6 rfl
      exact ⟨h5, h4, h7, (List.cons.inj h8).1⟩
    have h1 : ∀ w ∈ Ω₁, w ∈ Ω ∧ ¬ Short qq (u w) (Y w) (B w) ∧ u w = u₀ ∧ z w = c := by
      intro w hw
      obtain ⟨h3, h4⟩ := mem_filter.mp hw
      obtain ⟨h5, h6⟩ := mem_filter.mp h3
      simp only [pay] at h6
      rw [ite_eq_right h4] at h6
      obtain ⟨h7, h8⟩ := List.append_inj' h6 rfl
      exact ⟨h5, h4, h7, (List.cons.inj h8).1⟩
    constructor
    · intro hf
      have e2 : Ω₂ = ∅ := by
        rw [eq_empty_iff_forall_notMem]; intro w hw
        obtain ⟨h3, _, h5, h6⟩ := h2 w hw
        have := (hS w h3).fresh (by omega) (hD w h3)
        rw [h5, h6] at this; exact hf this
      have e1 : Ω₁ = ∅ := by
        rw [eq_empty_iff_forall_notMem]; intro w hw
        obtain ⟨h3, _, h5, h6⟩ := h1 w hw
        have := (hD w h3).fresh
        rw [h5, h6] at this; exact hf this
      rw [hsplit, e1, e2]; simp
    intro hf
    set j := n - (u₀.length+1) with hj
    set L := (suf (qq-1) u₀).length with hL
    -- first edge
    have hD1 : ∀ w ∈ Ω₁, Dec qq w u₀ c (Y w) (B w) ∧ w.length ≤ n ∧ Good (c :: Y w) := by
      intro w hw
      obtain ⟨h3, _, h5, h6⟩ := h1 w hw
      have h7 := hD w h3
      rw [h5, h6] at h7
      obtain ⟨h8, _, h9, _⟩ := mem_Err.mp h3
      refine ⟨h7, h8, ?_⟩
      have := good_of_parent (p := u₀ ++ c :: Y w) (r := B w ++ c :: Y w) h9
        (by conv_lhs => rw [h7.eq]
            simp) (by simp)
      exact this.right
    have own_all : ∑ w ∈ Ω₁, cost β n w ≤ ∑ x ∈ (range (n+1) ×ˢ range (n+1)).filter
        (fun x : ℕ × ℕ => 2*x.1 + x.2 + L + 2 ≤ j ∧ True),
        (W β x.1 : ℝ) * W β (j - (2*x.1 + x.2 + L + 2)) := by
      convert first_le hq Ω₁ Y B (fun _ _ => True) (n := n) (u := u₀) (z := c)
        (fun w hw => ⟨(hD1 w hw).1, (hD1 w hw).2.1, (hD1 w hw).2.2, trivial⟩)
    have own_small : j < L + 2 → ∑ w ∈ Ω₁, cost β n w ≤ 0 := by
      intro h
      refine own_all.trans (le_of_eq ?_)
      rw [filter_false_of_mem, sum_empty]
      rintro ⟨r, d⟩ _ ⟨h3, _⟩
      simp only at h3; omega
    have own_c : ∀ i, i ≤ L + 2 → i ≤ j → ∑ w ∈ Ω₁, cost β n w ≤ lam^(L+2-i) * geo * W β (j-i) :=
      fun i hi hij => own_all.trans (sum_all hq j L (n+1) i hi hij)
    have hWn : ∀ i, (0:ℝ) ≤ W β i := fun i => by positivity
    have own_L : L ≤ j → ∑ w ∈ Ω₁, cost β n w ≤ 155/1000 * W β (j-L) := by
      intro h
      have h3 := own_c L (by omega) h
      rw [show L + 2 - L = 2 by omega] at h3
      refine h3.trans (mul_le_mul_of_nonneg_right ?_ (hWn _))
      norm_num [lam, geo, rho]
    have own_L1 : L + 1 ≤ j → ∑ w ∈ Ω₁, cost β n w ≤ 5564/10000 * W β (j-(L+1)) := by
      intro h
      have h3 := own_c (L+1) (by omega) h
      rw [show L + 2 - (L+1) = 1 by omega] at h3
      refine h3.trans (mul_le_mul_of_nonneg_right ?_ (hWn _))
      norm_num [lam, geo, rho]
    rcases Ω₂.eq_empty_or_nonempty with he | ⟨w₀, hw₀⟩
    · rw [hsplit, he, sum_empty, zero_add]
      by_cases hj2 : j < L + 2
      · exact Or.inl (own_small hj2)
      have hlow : ∑ w ∈ Ω₁, cost β n w ≤ 9/50 * W β (j-L) := by
        have := own_L (by omega)
        have := hWn (j-L)
        linarith
      by_cases hN : L ≤ 2 * (suf (qq-2) u₀).length
      · refine Or.inr ⟨by omega, hlow, Or.inr (Or.inr (Or.inl ⟨by omega, ?_, hN⟩))⟩
        have := own_L1 (by omega)
        have := hWn (j-(L+1))
        change _ ≤ 557/1000 * (W β (j-(L+1)) : ℝ)
        linarith
      have hns : ∀ w ∈ Ω₁, ¬ (((B w).length = L + 1 ∧ (Y w).length ≤ 1) ∨
          (Dead (suf (qq-1) u₀) ∧ (Y w).length + (B w).length ≤ L + 4)) := by
        intro w hw h
        obtain ⟨_, h4, h5, _⟩ := h1 w hw
        apply h4
        unfold Short
        rw [h5]
        exact ⟨by omega, h⟩
      by_cases hdead : Dead (suf (qq-1) u₀)
      · have own_long : ∑ w ∈ Ω₁, cost β n w ≤ ∑ x ∈ (range (n+1) ×ˢ range (n+1)).filter
            (fun x : ℕ × ℕ => 2*x.1 + x.2 + L + 2 ≤ j ∧ 4 ≤ x.1 + x.2),
            (W β x.1 : ℝ) * W β (j - (2*x.1 + x.2 + L + 2)) := by
          convert first_le hq Ω₁ Y B (fun r d => 4 ≤ r + d) (n := n) (u := u₀) (z := c)
            (fun w hw => ⟨(hD1 w hw).1, (hD1 w hw).2.1, (hD1 w hw).2.2, by
              have h4 := hns w hw
              have h6 := (hD1 w hw).1.len
              have h7 : ¬ ((Y w).length + (B w).length ≤ L + 4) := fun h => h4 (Or.inr ⟨hdead, h⟩)
              omega⟩)
        by_cases hj4 : j < L + 4
        · left
          refine own_long.trans (le_of_eq ?_)
          rw [filter_false_of_mem, sum_empty]
          rintro ⟨r, d⟩ _ ⟨h3, h4⟩
          simp only at h3 h4; omega
        · exact Or.inr ⟨by omega, hlow, Or.inr (Or.inr (Or.inr (Or.inr
            ⟨by omega, own_long.trans (sum_long hq j L (n+1) (by omega))⟩)))⟩
      · have own_mid : ∑ w ∈ Ω₁, cost β n w ≤ ∑ x ∈ (range (n+1) ×ˢ range (n+1)).filter
            (fun x : ℕ × ℕ => 2*x.1 + x.2 + L + 2 ≤ j ∧ ¬ (x.2 = 0 ∧ x.1 ≤ 1)),
            (W β x.1 : ℝ) * W β (j - (2*x.1 + x.2 + L + 2)) := by
          convert first_le hq Ω₁ Y B (fun r d => ¬ (d = 0 ∧ r ≤ 1)) (n := n) (u := u₀) (z := c)
            (fun w hw => ⟨(hD1 w hw).1, (hD1 w hw).2.1, (hD1 w hw).2.2, by
              have h4 := hns w hw
              have h6 := (hD1 w hw).1.len
              have h7 : ¬ ((B w).length = L + 1 ∧ (Y w).length ≤ 1) := fun h => h4 (Or.inl h)
              omega⟩)
        unfold Dead at hdead
        push Not at hdead
        exact Or.inr ⟨by omega, hlow, Or.inr (Or.inr (Or.inr (Or.inl
          ⟨by omega, own_mid.trans (sum_mid hq j L (n+1) (by omega)), hdead⟩)))⟩
    · -- some short charge is paid here
      have hS2 : ∀ w ∈ Ω₂, Dec qq w (u w) (z w) (Y w) (B w) ∧ w.length ≤ n ∧
          Short qq (u w) (Y w) (B w) ∧ Second qq u₀ c (u w) (z w) (Y w) (B w) (Z w) (R w) ∧
          Good (u w) := by
        intro w hw
        obtain ⟨h3, h4, h5, h6⟩ := h2 w hw
        have h7 := hS w h3
        rw [h5, h6] at h7
        exact ⟨hD w h3, (mem_Err.mp h3).1, h4, h7, hgu w h3⟩
      obtain ⟨g1, g2, g3, g4, g5⟩ := hS2 w₀ hw₀
      obtain ⟨⟨T, t1, t2, t3⟩, f1, f2⟩ := g4.facts hq g1 g3 g5
      have hLj : L + 1 ≤ j := by
        have := g4.len; have := g3.2; have := g1.len
        rw [List.length_append] at t3
        omega
      have recv := second_le hq Ω₂ u z Y B Z R hS2
      rw [← hj, ← hL] at recv
      have hlow : fee (u₀ ++ [c]) ≤ 9/50 * W β (j-L) := by
        rw [hsplit]
        have := own_L (by omega)
        have := hWn (j-L)
        linarith
      refine Or.inr ⟨by omega, hlow, ?_⟩
      by_cases hx : ∃ x y, Y w₀ ++ Z w₀ = [x, y, x]
      · obtain ⟨a, b, hab⟩ := hx
        refine Or.inr (Or.inl ⟨hLj, ?_, T, z w₀, a, b, by rw [← hab]; exact t1, t2⟩)
        have hrun : ∀ w ∈ Ω₂, ∀ y ∈ Y w ++ Z w, y ∈ suf (qq-1) (u w) ++ [z w] := by
          intro w hw y hy
          obtain ⟨k1, _, _, k4, _⟩ := hS2 w hw
          rcases List.mem_append.mp hy with hy | hy
          · exact k1.old y hy
          · exact k4.old y hy
        have h3 : ∀ w ∈ Ω₂, (Y w).length + (Z w).length = 3 := by
          intro w hw
          obtain ⟨k1, _, _, k4, _⟩ := hS2 w hw
          have e1 := g4.pre.symm.trans k4.pre
          have l1 := run_unique (by omega) g1.fresh (hrun w₀ hw₀) k1.fresh e1
          have l2 := run_unique (by omega) k1.fresh (hrun w hw) g1.fresh e1.symm
          have l3 := congrArg List.length hab
          rw [List.length_append] at l1 l2 l3
          rw [List.length_append] at l1 l2
          simp only [List.length_cons, List.length_nil] at l3
          omega
        have recv3 := second_three hq Ω₂ u z Y B Z R hS2 h3
        rw [← hj, ← hL] at recv3
        rw [hsplit]
        have := own_L1 hLj
        have := hWn (j-(L+1))
        change _ ≤ 113/200 * (W β (j-(L+1)) : ℝ)
        linarith
      · push Not at hx
        exact Or.inl ⟨T, z w₀, Y w₀ ++ Z w₀, t1, t2, t3, hx⟩
  -- one level
  let Φ : ℕ → ℝ := fun d => ∑ w ∈ valid choices d, (Pot β (n-d) w : ℝ)
  have hstep : ∀ d, m ≤ d → d < n → Φ d ≤ Φ (d+1) + ∑ w ∈ Ω.filter (fun w => w.length = d+1), cost β n w -
      ∑ v ∈ valid choices (d+1), fee v := by
    intro d hmd hdn
    have s1 : Φ d ≤ ∑ v ∈ valid choices d, ∑ c ∈ choices v,
        ((Pot β (n-(d+1)) (v ++ [c]) : ℝ) - fee (v ++ [c])) := by
      apply sum_le_sum
      intro v hv
      obtain ⟨h1, h2⟩ := mem_filter.mp hv
      obtain ⟨h3, h3'⟩ := mem_nodes.mp h1
      have h4 := vertex hq h2 (choices v) (hc v h3' (by omega) (by omega)) (n-(d+1)) (fun c => fee (v ++ [c]))
        (fun c => (hedge v c).1) (fun c hf => by
          have := (hedge v c).2 hf
          rwa [h3] at this)
      rwa [show n - (d+1) + 1 = n - d by omega] at h4
    rw [sum_children d (fun w => (Pot β (n-(d+1)) w : ℝ) - fee w)] at s1
    rw [← sum_filter_add_sum_filter_not _ Good] at s1
    have s2 : ((nodes choices (d+1)).filter (fun w => Good w.dropLast)).filter Good =
        valid choices (d+1) := by
      ext w
      simp only [valid, mem_filter]
      constructor
      · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩
        refine ⟨⟨h1, ?_⟩, h2⟩
        have hne : w ≠ [] := by rintro rfl; have := (mem_nodes.mp h1).1; simp at this
        rw [← List.dropLast_append_getLast hne] at h2
        exact h2.left
    rw [s2, sum_sub_distrib] at s1
    have s3 : ∑ w ∈ ((nodes choices (d+1)).filter (fun w => Good w.dropLast)).filter (fun w => ¬ Good w),
        ((Pot β (n-(d+1)) w : ℝ) - fee w) ≤ ∑ w ∈ Ω.filter (fun w => w.length = d+1), cost β n w := by
      calc _ ≤ ∑ w ∈ ((nodes choices (d+1)).filter (fun w => Good w.dropLast)).filter (fun w => ¬ Good w),
            (if w ∈ Ω then cost β n w else 0) := by
            apply sum_le_sum
            intro w hw
            obtain ⟨h1, h2⟩ := mem_filter.mp hw
            obtain ⟨h3, h4⟩ := mem_filter.mp h1
            obtain ⟨h5, h6⟩ := mem_nodes.mp h3
            have h7 := hfee0 w
            split
            · have hne : w ≠ [] := by rintro rfl; simp at h5
              have : (Pot β (n-(d+1)) w : ℝ) ≤ W β (n-(d+1)) := by
                exact_mod_cast Pot_le_W (by omega) hne _
              unfold cost; rw [h5]; linarith
            · rename_i h8
              have : Pot β (n-(d+1)) w = 0 := by
                apply Pot_bad
                intro h9
                exact h8 (mem_Err.mpr ⟨by omega, h6, h4, h2, h9⟩)
              rw [this]; simpa using h7
        _ = ∑ w ∈ (((nodes choices (d+1)).filter (fun w => Good w.dropLast)).filter (fun w => ¬ Good w)).filter
              (fun w => w ∈ Ω), cost β n w := by rw [sum_filter (fun w => w ∈ Ω)]
        _ ≤ _ := by
            apply sum_le_sum_of_subset_of_nonneg
            · intro w hw
              obtain ⟨h1, h2⟩ := mem_filter.mp hw
              have h3 := (mem_filter.mp (mem_filter.mp h1).1).1
              exact mem_filter.mpr ⟨h2, (mem_nodes.mp h3).1⟩
            · intro w _ _; exact cost_nonneg n w
    simp only [Φ]
    linarith
  have hsum : ∀ i, m ≤ i → i ≤ n → Φ m ≤ Φ i +
      ∑ d ∈ Ico m i, ∑ w ∈ Ω.filter (fun w => w.length = d+1), cost β n w -
      ∑ d ∈ Ico m i, ∑ v ∈ valid choices (d+1), fee v := by
    intro i hi
    induction i, hi using Nat.le_induction with
    | base => intro _; simp
    | succ i hi ih =>
      intro hin
      have h1 := ih (by omega)
      have h2 := hstep i hi (by omega)
      rw [sum_Ico_succ_top hi, sum_Ico_succ_top hi]
      linarith
  -- all charges are paid
  have hbal : ∑ d ∈ Ico m n, ∑ w ∈ Ω.filter (fun w => w.length = d+1), cost β n w ≤
      ∑ d ∈ Ico m n, ∑ v ∈ valid choices (d+1), fee v := by
    have hlenpay : ∀ w ∈ Ω, (pay w).length - 1 ∈ Ico m n ∧ pay w ∈ valid choices ((pay w).length - 1 + 1) := by
      intro w hw
      obtain ⟨t, c, r, h1, h2, h3, hf⟩ := hpay w hw
      obtain ⟨h4, h5, h6, _⟩ := mem_Err.mp hw
      have h7 := congrArg List.length h1
      have h8 := congrArg List.length h2
      have h9 := List.length_pos_iff.mpr h3
      simp only [List.length_append, List.length_singleton] at h7 h8
      have h10 : m < (pay w).length := by
        by_contra! h
        have := htop (pay w) (h5.prefix h2) h
        rw [h1] at this
        have := hf.lt_card
        omega
      refine ⟨mem_Ico.mpr (by omega), mem_filter.mpr ⟨mem_nodes.mpr ⟨by omega, h5.prefix h2⟩, ?_⟩⟩
      exact good_of_parent h6 h2 h3
    have b1 : ∑ d ∈ Ico m n, ∑ w ∈ Ω.filter (fun w => w.length = d+1), cost β n w ≤
        ∑ w ∈ Ω, cost β n w := by
      rw [← sum_biUnion]
      · apply sum_le_sum_of_subset_of_nonneg
        · intro w hw
          obtain ⟨d, _, h⟩ := mem_biUnion.mp hw
          exact (mem_filter.mp h).1
        · intro w _ _; exact cost_nonneg n w
      · intro a _ b _ hab
        apply disjoint_left.mpr
        intro w h1 h2
        have h1 := (mem_filter.mp h1).2
        have h2 := (mem_filter.mp h2).2
        omega
    have b2 : ∑ d ∈ Ico m n, ∑ v ∈ valid choices (d+1), fee v = ∑ w ∈ Ω, cost β n w := by
      rw [← sum_biUnion]
      · apply sum_fiberwise_of_maps_to
        intro w hw
        obtain ⟨h1, h2⟩ := hlenpay w hw
        exact mem_biUnion.mpr ⟨_, h1, h2⟩
      · intro a _ b _ hab
        apply disjoint_left.mpr
        intro w h1 h2
        have h1 := (mem_nodes.mp (mem_filter.mp h1).1).1
        have h2 := (mem_nodes.mp (mem_filter.mp h2).1).1
        omega
    rw [b2]; exact b1
  have hfin := hsum n hm le_rfl
  have hnn : Φ n ≤ countFrom choices [] n := by
    simp only [Φ, Nat.sub_self]
    calc _ ≤ ∑ w ∈ valid choices n, (1:ℝ) := by
          apply sum_le_sum; intro w _
          have : Pot β 0 w ≤ 1 := by
            unfold Pot; rw [F_zero]; split <;> simp
          exact_mod_cast this
      _ = _ := by
          rw [sum_const, nsmul_eq_mul, mul_one]
          simp only [countFrom, valid, nodes, List.nil_append]
  change Φ m ≤ _
  linarith

/-! ### Starting from a history -/

/-- The tree in which only `h` can be written first. Below `h` it is the given one. -/
noncomputable def below (h : List α) (choices : List α → Finset α) (u : List α) : Finset α :=
  if u.length < h.length then (h[u.length]?).toFinset else choices u

theorem path_below {h : List α} {u : List α} (hu : u.length ≤ h.length) :
    Path (below h choices) [] u ↔ u <+: h := by
  induction u using List.reverseRecOn with
  | nil => simp [Path]
  | append_singleton u c ih =>
    rw [List.length_append, List.length_singleton] at hu
    rw [path_snoc, ih (by omega), below, ite_eq_left (by omega), Option.mem_toFinset, Option.mem_def]
    constructor
    · rintro ⟨⟨t, rfl⟩, h2⟩
      cases t with
      | nil => simp at h2
      | cons b t =>
        simp only [List.length_append, List.length_cons, List.getElem?_append_right le_rfl,
          Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at h2
        exact ⟨t, by simp [h2]⟩
    · rintro ⟨t, rfl⟩
      exact ⟨⟨c :: t, by simp⟩, by simp⟩

/-- **Below a history.** If `h` is square-free and has at most `q` different letters, the tree
below `h` has at least as many square-free words as one alphabet of `q` letters allows after `h`.
The map `e` names the letters of `h` in that alphabet. -/
theorem countFrom_ge (hq : 5 ≤ Fintype.card β) {h : List α} (hh : Good h) {e : α → β}
    (he : ∀ a ∈ h, ∀ b ∈ h, e a = e b → a = b) (k : ℕ)
    (hc : ∀ v : List α, v.length < k → (choices (h ++ v)).card = Fintype.card β) :
    F (h.map e) k ≤ countFrom choices h k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [F_zero]
    unfold countFrom continuations
    rw [filter_singleton, List.append_nil, ite_eq_left hh]
    split <;> simp
  have : Nonempty α := by
    have h1 := hc [] (by simpa using hk)
    have h2 : (choices (h ++ [])).Nonempty := by
      rw [← card_pos]
      omega
    exact ⟨h2.choose⟩
  have hcard : h.toFinset.card ≤ Fintype.card β := by
    rw [← card_image_of_injOn (f := e) (by
      intro a ha b hb hab
      exact he a (by simpa using ha) b (by simpa using hb) hab)]
    exact card_le_univ _
  have hroot {u : List α} (hu : Path (below h choices) [] u) (hl : h.length ≤ u.length) :
      ∃ v, u = h ++ v := by
    have h1 : u.take h.length <+: h := (path_below (by simp)).mp
      (hu.prefix (List.take_append_drop h.length u).symm)
    have h2 := h1.eq_of_length (by simp [hl])
    exact ⟨u.drop h.length, by conv_lhs => rw [← List.take_append_drop h.length u, h2]⟩
  have key := account (β := β) (choices := below h choices) (n := h.length + k) hq
    (m := h.length) (by omega)
    (by
      intro u hu h1 h2
      obtain ⟨v, rfl⟩ := hroot hu h1
      rw [List.length_append] at h1 h2
      rw [below, ite_eq_right (by rw [List.length_append]; omega)]
      exact hc v (by omega))
    (fun u hu h1 => ((card_le_card fun a ha => by
      rw [List.mem_toFinset] at ha ⊢
      exact ((path_below h1).mp hu).subset ha)).trans hcard)
  have hv : valid (below h choices) h.length = {h} := by
    ext w
    rw [valid, mem_filter, mem_nodes, mem_singleton]
    constructor
    · rintro ⟨⟨h1, h2⟩, -⟩
      exact ((path_below h1.le).mp h2).eq_of_length h1
    · rintro rfl
      exact ⟨⟨rfl, (path_below le_rfl).mpr (List.prefix_refl _)⟩, hh⟩
  rw [hv, sum_singleton, Nat.add_sub_cancel_left, Pot_eq (suf_self hcard) he] at key
  refine le_trans (by exact_mod_cast key) ?_
  unfold countFrom
  refine card_le_card_of_injOn (List.drop h.length) ?_ ?_
  · intro w hw
    obtain ⟨h1, h2⟩ := mem_filter.mp hw
    obtain ⟨h3, h4⟩ := mem_continuations.mp h1
    obtain ⟨v, rfl⟩ := hroot h4 (by omega)
    rw [List.length_append] at h3
    rw [List.drop_left]
    refine mem_filter.mpr ⟨mem_continuations.mpr ⟨by omega, fun v₁ a v₂ hv => ?_⟩,
      by simpa using h2⟩
    have := h4 (h ++ v₁) a v₂ (by rw [hv, List.append_assoc])
    rwa [List.nil_append, below, ite_eq_right (by rw [List.length_append]; omega)] at this
  · intro w hw w' hw' hww
    obtain ⟨h1, h2⟩ := mem_continuations.mp (mem_filter.mp hw).1
    obtain ⟨h3, h4⟩ := mem_continuations.mp (mem_filter.mp hw').1
    obtain ⟨v, rfl⟩ := hroot h2 (by omega)
    obtain ⟨v', rfl⟩ := hroot h4 (by omega)
    simpa using hww

end Account

/-! ## Statements -/

theorem squareFree_iff {n : ℕ} (f : Fin n → α) : SquareFree f ↔ Good (List.ofFn f) := by
  rw [good_iff]
  unfold SquareFree Sq
  constructor
  · rintro h s p ⟨h1, h2, h3⟩
    rw [List.length_ofFn] at h2
    obtain ⟨i, hi⟩ := h s p h1 h2
    have := h3 i.val i.isLt
    have hi' := i.isLt
    rw [List.getElem?_eq_getElem (by simp; omega), List.getElem?_eq_getElem (by simp; omega)] at this
    simp only [List.getElem_ofFn, Option.some.injEq] at this
    exact hi this
  · intro h s p h1 h2
    by_contra hn
    push Not at hn
    apply h s p
    refine ⟨h1, by simpa using h2, fun i hi => ?_⟩
    rw [List.getElem?_eq_getElem (by simp; omega), List.getElem?_eq_getElem (by simp; omega)]
    simp only [List.getElem_ofFn, Option.some.injEq]
    exact hn ⟨i, hi⟩

theorem wordCount_eq (q n : ℕ) : wordCount q n = F ([] : List (Fin q)) n := by
  unfold wordCount F
  apply card_bij (fun f _ => List.ofFn f)
  · intro f hf
    rw [mem_filter] at hf ⊢
    exact ⟨by simp, by simpa using (squareFree_iff f).mp hf.2⟩
  · intro f _ g _ h; exact List.ofFn_injective h
  · intro v hv
    obtain ⟨h1, h2⟩ := mem_filter.mp hv
    obtain rfl := mem_wordsOf.mp h1
    refine ⟨v.get, mem_filter.mpr ⟨mem_univ _, (squareFree_iff _).mpr ?_⟩, List.ofFn_get v⟩
    rw [List.ofFn_get]; simpa using h2

/-- **Lists that depend on the whole past.** Let `q ≥ 5`, and let `choices u` be the set of letters
allowed after the word `u`. If it has `q` elements for every `u` shorter than `n`, then at least as
many words of length `n` obeying `choices` are square-free as there are square-free words of length
`n` over `q` letters. -/
theorem adaptive (q : ℕ) (hq : 5 ≤ q) (n : ℕ) (choices : List α → Finset α)
    (h : ∀ u : List α, u.length < n → (choices u).card = q) :
    wordCount q n ≤ countFrom choices [] n := by
  have : NeZero q := ⟨by omega⟩
  rw [wordCount_eq]
  have hn : Good ([] : List α) := by
    rw [good_iff]; rintro s p ⟨h, h', -⟩; simp at h'; omega
  exact countFrom_ge (β := Fin q) (by simpa using hq) hn (e := fun _ => 0) (by simp) n
    (by simpa using h)

/-- **Fixed lists.** -/
theorem lists (q : ℕ) (hq : 5 ≤ q) (n : ℕ) (L : Fin n → Finset α) (hL : ∀ i, (L i).card = q) :
    wordCount q n ≤ listCount L := by
  let choices : List α → Finset α := fun u => if h : u.length < n then L ⟨u.length, h⟩ else ∅
  refine (adaptive q hq n choices (fun u hu => by simp only [choices, dite_eq_left hu]; exact hL _)).trans ?_
  unfold countFrom listCount
  refine le_trans (card_le_card (t := (univ.filter
    (fun w : (i : Fin n) → ↥(L i) => SquareFree (fun i => (w i).val))).image
      (fun w => List.ofFn (fun i => (w i).val))) ?_) card_image_le
  intro v hv
  obtain ⟨h1, h2⟩ := mem_filter.mp hv
  obtain ⟨rfl, h4⟩ := mem_continuations.mp h1
  have h5 : ∀ i : Fin v.length, v.get i ∈ L i := by
    intro i
    have := h4 (v.take i) (v.get i) (v.drop (i+1)) (by simp)
    simpa [choices] using this
  rw [mem_image]
  refine ⟨fun i => ⟨v.get i, h5 i⟩, mem_filter.mpr ⟨mem_univ _, (squareFree_iff _).mpr ?_⟩, List.ofFn_get v⟩
  simp only
  rw [List.ofFn_get]; simpa using h2

/-- The bound is attained by offering the same `q` letters every time. -/
theorem constant (q n : ℕ) (A : Finset α) (hA : A.card = q) :
    countFrom (fun _ => A) [] n = wordCount q n := by
  subst hA
  rw [wordCount_eq]
  let e : ↥A ≃ Fin A.card := A.equivFin
  unfold countFrom F
  symm
  apply card_bij (fun v _ => v.map (fun b => (e.symm b).val))
  · intro v hv
    obtain ⟨h1, h2⟩ := mem_filter.mp hv
    refine mem_filter.mpr ⟨mem_continuations.mpr ⟨by simpa using h1, ?_⟩, ?_⟩
    · intro v₁ a v₂ h
      have : a ∈ v.map (fun b => (e.symm b).val) := by rw [h]; simp
      obtain ⟨b, _, rfl⟩ := List.mem_map.mp this
      exact (e.symm b).property
    · rw [List.nil_append] at h2 ⊢
      exact (good_map (fun a _ b _ h => e.symm.injective (Subtype.ext h))).mpr h2
  · intro v _ v' _ h
    exact List.map_injective_iff.mpr (fun a b h => e.symm.injective (Subtype.ext h)) h
  · intro v hv
    obtain ⟨h1, h2⟩ := mem_filter.mp hv
    obtain ⟨h3, h4⟩ := mem_continuations.mp h1
    have h5 : ∀ a ∈ v, a ∈ A := by
      intro a ha
      obtain ⟨s, t, rfl⟩ := List.append_of_mem ha
      exact h4 s a t rfl
    let w : List (Fin A.card) := v.attach.map fun a => e ⟨a.val, h5 a.val a.property⟩
    have hw : w.map (fun b => (e.symm b).val) = v := by
      simp only [w, List.map_map]
      conv_rhs => rw [← List.attach_map_subtype_val v]
      apply List.map_congr_left
      intro a _; simp
    refine ⟨w, mem_filter.mpr ⟨by simp [w, h3], ?_⟩, hw⟩
    rw [List.nil_append] at h2 ⊢
    rw [← hw] at h2
    exact (good_map (fun a _ b _ h => e.symm.injective (Subtype.ext h))).mp h2

end LargeLists
