module

public import FourLists.Kills

/-!
# Tables of bounds for `F w k / W k`

`lo` and `hi` are arbitrary functions of a word and a length. `HiStep` and `LoStep` say that an
entry at length `k` follows from entries at smaller lengths by one use of the kill identity, and
`GrowStep` that the bounds for `W k / W (k+1)` follow from entries at lengths up to `k`.
`table_sound`: if every entry is trivial or passes its step, all entries are correct.
The numbers occur only in the hypotheses.
-/

@[expose] public section

namespace LargeLists

open Finset
open scoped Classical

variable {β : Type}

/-! ## Geometric sums for an arbitrary ratio -/

theorem geom_from {x : ℝ} (h0 : 0 < x) (h1 : x < 1) (s : Finset ℕ) (c : ℕ) (hc : ∀ i ∈ s, c ≤ i) :
    ∑ i ∈ s, x^i ≤ x^c/(1-x) := by
  have e : ∑ i ∈ s, x^i = x^c * ∑ i ∈ s.image (fun i => i - c), x^i := by
    rw [sum_image, mul_sum]
    · apply sum_congr rfl
      intro i hi
      rw [← pow_add]; congr 1; have := hc i hi; omega
    · intro a ha b hb h
      have := hc a ha
      have := hc b hb
      simp only at h; omega
  rw [e, div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left (geom_le h0.le h1 _) (by positivity)

/-- `∑ x^(m+a)` over `m ≥ 0`, `a ≥ a₀` with `2m+a > M`, at most. -/
noncomputable def tailSum (x : ℝ) (a₀ M : ℕ) : ℝ :=
  ∑ m ∈ range (M/2+1), x^(m + max a₀ (M+1-2*m))/(1-x) + x^(M/2+1+a₀)/(1-x)/(1-x)

theorem pairs_sum {x : ℝ} (h0 : 0 < x) (h1 : x < 1) (a₀ n M k : ℕ) :
    ∑ y ∈ pairs a₀ n M k, x^(y.1+y.2) ≤ tailSum x a₀ M := by
  have h2 : 0 < 1 - x := by linarith
  let g : ℕ → ℝ := fun m => x^(m + max a₀ (M+1-2*m))/(1-x)
  have hg : ∀ m, 0 ≤ g m := fun m => by simp only [g]; positivity
  calc _ = ∑ m ∈ range (k+1), ∑ a ∈ (Icc a₀ n).filter (fun a => M < 2*m+a ∧ 2*m+a ≤ k),
           x^(m+a) := by
        unfold pairs
        rw [sum_filter, sum_product]
        exact sum_congr rfl fun m _ => (sum_filter _ _).symm
    _ ≤ ∑ m ∈ range (k+1), g m := by
        apply sum_le_sum
        intro m _
        have := geom_from h0 h1 ((Icc a₀ n).filter (fun a => M < 2*m+a ∧ 2*m+a ≤ k))
          (max a₀ (M+1-2*m)) (fun a ha => by
            obtain ⟨b1, b2⟩ := mem_filter.mp ha
            have := (mem_Icc.mp b1).1
            omega)
        simp only [g, pow_add]
        rw [← mul_sum, mul_div_assoc]
        exact mul_le_mul_of_nonneg_left this (by positivity)
    _ ≤ ∑ m ∈ range (M/2+1) ∪ (range (k+1)).filter (fun m => M/2+1 ≤ m), g m := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro m hm
          rcases Nat.lt_or_ge m (M/2+1) with c | c
          · exact mem_union_left _ (mem_range.mpr c)
          · exact mem_union_right _ (mem_filter.mpr ⟨hm, c⟩)
        · intro m _ _; exact hg m
    _ ≤ ∑ m ∈ range (M/2+1), g m + ∑ m ∈ (range (k+1)).filter (fun m => M/2+1 ≤ m), g m := by
        rw [← sum_union_inter]
        exact le_add_of_nonneg_right (sum_nonneg fun m _ => hg m)
    _ ≤ _ := by
        unfold tailSum
        apply add_le_add le_rfl
        have e : ∀ m ∈ (range (k+1)).filter (fun m => M/2+1 ≤ m), g m = x^m * (x^a₀/(1-x)) := by
          intro m hm
          have := (mem_filter.mp hm).2
          simp only [g]
          rw [show max a₀ (M+1-2*m) = a₀ by omega, pow_add, mul_div_assoc]
        rw [sum_congr rfl e, ← sum_mul]
        have := geom_from h0 h1 ((range (k+1)).filter (fun m => M/2+1 ≤ m)) (M/2+1)
          (fun m hm => (mem_filter.mp hm).2)
        refine (mul_le_mul_of_nonneg_right this (by positivity)).trans (le_of_eq ?_)
        rw [pow_add x (M/2+1) a₀]; field_simp

variable [Fintype β] [Inhabited β]

theorem pairs_W {x : ℝ} (h0 : 0 < x) (h1 : x < 1) {k : ℕ}
    (hW : ∀ i ≤ k, (W β (k-i) : ℝ) ≤ x^i * W β k) (a₀ n M : ℕ) :
    ((∑ y ∈ pairs a₀ n M k, W β (k - (y.1 + y.2)) : ℕ) : ℝ) ≤ tailSum x a₀ M * W β k := by
  rw [Nat.cast_sum]
  calc _ ≤ ∑ y ∈ pairs a₀ n M k, x^(y.1+y.2) * (W β k : ℝ) := by
        apply sum_le_sum
        intro y hy
        have := (mem_filter.mp hy).2
        exact hW _ (by omega)
    _ = (∑ y ∈ pairs a₀ n M k, x^(y.1+y.2)) * (W β k : ℝ) := by rw [sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (pairs_sum h0 h1 _ _ _ _) (by positivity)

theorem lost_le {x : ℝ} (h0 : 0 < x) (h1 : x < 1) {k : ℕ}
    (hW : ∀ i ≤ k, (W β (k-i) : ℝ) ≤ x^i * W β k) (n M : ℕ) :
    (lost β n M k : ℝ) ≤ (tailSum x 2 M + (n-1 : ℕ) * x^(M+1)) * W β k := by
  unfold lost
  rw [Nat.cast_add, add_mul]
  apply add_le_add (pairs_W h0 h1 hW 2 n M)
  split
  · rename_i h
    rw [Nat.cast_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hW (M+1) (by omega)) (by positivity)
  · rw [Nat.cast_zero]; positivity

theorem lost_eq_zero {n M k : ℕ} (h : k ≤ M) : lost β n M k = 0 := by
  unfold lost pairs
  rw [if_neg (by omega), filter_false_of_mem, sum_empty]
  intro x _; omega

/-! ## Reading an entry for another word -/

/-- Up to an injective renaming, `s` is a suffix of `t`. -/
def Sub (s t : List β) : Prop :=
  ∃ e : β → β, (∀ a ∈ s, ∀ b ∈ s, e a = e b → a = b) ∧ s.map e <:+ t

omit [Inhabited β] in
theorem Sub.F_le {s t : List β} (h : Sub s t) (k : ℕ) : F t k ≤ F s k := by
  obtain ⟨e, he, x, rfl⟩ := h
  refine (F_append x _ k).trans (le_of_eq ?_)
  have := F_rename (e := e) (e' := id) he (fun a _ b _ h => h) k
  rwa [List.map_id] at this

variable (β) in
/-- The entries of length `k` are correct. -/
def LoValid (lo : List β → ℕ → ℝ) (k : ℕ) : Prop :=
  ∀ w, w ≠ [] → Good w → lo w k * W β k ≤ F w k

variable (β) in
def HiValid (hi : List β → ℕ → ℝ) (k : ℕ) : Prop :=
  ∀ w, w ≠ [] → Good w → (F w k : ℝ) ≤ hi w k * W β k

variable (β) in
/-- `ρ k` bounds the ratio `W (k-1) / W k` from below (`RatioLo`) or above (`RatioHi`). -/
def RatioLo (ρ : ℕ → ℝ) (k : ℕ) : Prop := ρ k * W β k ≤ W β (k-1)

variable (β) in
def RatioHi (ρ : ℕ → ℝ) (k : ℕ) : Prop := (W β (k-1) : ℝ) ≤ ρ k * W β k

/-- Bound for `W (k-n) / W k` from the single steps. -/
noncomputable def pr (ρ : ℕ → ℝ) (k n : ℕ) : ℝ := ∏ i ∈ range n, ρ (k-i)

theorem pr_nonneg {ρ : ℕ → ℝ} (h : ∀ k, 0 ≤ ρ k) (k n : ℕ) : 0 ≤ pr ρ k n :=
  prod_nonneg fun _ _ => h _

theorem pr_le {ρ : ℕ → ℝ} (h0 : ∀ k, 0 ≤ ρ k) {k : ℕ} (h : ∀ j, 1 ≤ j → j ≤ k → RatioLo β ρ j)
    {n : ℕ} (hn : n ≤ k) : pr ρ k n * W β k ≤ W β (k-n) := by
  induction n with
  | zero => simp [pr]
  | succ n ih =>
    have h1 := ih (by omega)
    have h2 := h (k-n) (by omega) (by omega)
    unfold RatioLo at h2
    unfold pr at h1 ⊢
    rw [prod_range_succ, mul_comm _ (ρ (k-n)), mul_assoc, show k-(n+1) = k-n-1 by omega]
    exact (mul_le_mul_of_nonneg_left h1 (h0 _)).trans h2

theorem le_pr {ρ : ℕ → ℝ} (h0 : ∀ k, 0 ≤ ρ k) {k : ℕ} (h : ∀ j, 1 ≤ j → j ≤ k → RatioHi β ρ j)
    {n : ℕ} (hn : n ≤ k) : (W β (k-n) : ℝ) ≤ pr ρ k n * W β k := by
  induction n with
  | zero => simp [pr]
  | succ n ih =>
    have h1 := ih (by omega)
    have h2 := h (k-n) (by omega) (by omega)
    unfold RatioHi at h2
    unfold pr at h1 ⊢
    rw [prod_range_succ, mul_comm _ (ρ (k-n)), mul_assoc, show k-(n+1) = k-n-1 by omega]
    exact h2.trans (mul_le_mul_of_nonneg_left h1 (h0 _))

/-! ## Single terms -/

/-- `c` is a lower bound for `F s (k-n) / W k`, read from the table. -/
def TermLo (ρ : ℕ → ℝ) (lo : List β → ℕ → ℝ) (k n : ℕ) (s : List β) (c : ℝ) : Prop :=
  c ≤ 0 ∨ (n = 1 ∧ (∃ a b, a ≠ b ∧ s = [a, b]) ∧ c * (Fintype.card β - 1) ≤ 1) ∨
    ∃ t, t ≠ [] ∧ Good t ∧ Sub s t ∧ 0 ≤ lo t (k-n) ∧ c ≤ pr ρ k n * lo t (k-n)

/-- `c` is an upper bound for `F s (k-n) / W k`, read from the table. -/
def TermHi (ρ : ℕ → ℝ) (hi : List β → ℕ → ℝ) (k n : ℕ) (s : List β) (c : ℝ) : Prop :=
  0 ≤ c ∧ (¬ Good s ∨ (n = 1 ∧ (∃ a b, s = [a, b]) ∧ 1 ≤ c * (Fintype.card β - 1)) ∨
    ∃ t, t ≠ [] ∧ Good t ∧ Sub t s ∧ 0 ≤ hi t (k-n) ∧ pr ρ k n * hi t (k-n) ≤ c)

/-- A given second letter gets the share `1/(q-1)`. -/
theorem F_two {a b : β} (hab : a ≠ b) (k : ℕ) :
    ((Fintype.card β : ℝ) - 1) * F [a, b] k = W β (k+1) := by
  have h1 : F [a, a] k = 0 := by
    apply F_bad; intro h; exact h [] [a] [] (by simp) (by simp)
  have h2 : ∀ c ∈ univ.erase a, F [a, c] k = F [a, b] k := by
    intro c hc
    have hca := ne_of_mem_erase hc
    rw [← F_perm (Equiv.swap b c) [a, b] k]
    simp only [List.map_cons, List.map_nil, Equiv.swap_apply_left]
    rw [Equiv.swap_apply_of_ne_of_ne hab (Ne.symm hca)]
  have h3 : W β (k+1) = (Fintype.card β - 1) * F [a, b] k := by
    rw [← F_single a (k+1), F_succ, ← sum_erase_add _ _ (mem_univ a)]
    simp only [List.singleton_append]
    rw [h1, add_zero, sum_congr rfl h2, sum_const, card_erase_of_mem (mem_univ _), card_univ,
      smul_eq_mul]
  have h4 : 1 ≤ Fintype.card β := Fintype.card_pos_iff.mpr ⟨a⟩
  rw [h3, Nat.cast_mul, Nat.cast_sub h4, Nat.cast_one]

theorem TermLo.le {ρ : ℕ → ℝ} {lo : List β → ℕ → ℝ} {k n : ℕ} {s : List β} {c : ℝ}
    (h : TermLo ρ lo k n s c) (hnk : n ≤ k) (hv : LoValid β lo (k-n))
    (hr : pr ρ k n * W β k ≤ W β (k-n)) : c * W β k ≤ F s (k-n) := by
  have hw : (0:ℝ) ≤ W β k := by positivity
  rcases h with h | ⟨rfl, ⟨a, b, hab, rfl⟩, h⟩ | ⟨t, h1, h2, h3, h4, h5⟩
  · exact (mul_nonpos_of_nonpos_of_nonneg h hw).trans (by positivity)
  · have h1 := F_two hab (k-1)
    rw [Nat.sub_add_cancel hnk] at h1
    rw [← h1, ← mul_assoc]
    exact mul_le_of_le_one_left (by positivity) h
  · calc c * W β k ≤ pr ρ k n * lo t (k-n) * W β k := mul_le_mul_of_nonneg_right h5 hw
      _ = lo t (k-n) * (pr ρ k n * W β k) := by ring
      _ ≤ lo t (k-n) * W β (k-n) := mul_le_mul_of_nonneg_left hr h4
      _ ≤ F t (k-n) := hv t h1 h2
      _ ≤ _ := by exact_mod_cast h3.F_le _

theorem TermHi.ge {ρ : ℕ → ℝ} {hi : List β → ℕ → ℝ} {k n : ℕ} {s : List β} {c : ℝ}
    (h : TermHi ρ hi k n s c) (hnk : n ≤ k) (hv : HiValid β hi (k-n))
    (hr : (W β (k-n) : ℝ) ≤ pr ρ k n * W β k) : (F s (k-n) : ℝ) ≤ c * W β k := by
  have hw : (0:ℝ) ≤ W β k := by positivity
  obtain ⟨h0, h | ⟨rfl, ⟨a, b, rfl⟩, h⟩ | ⟨t, h1, h2, h3, h4, h5⟩⟩ := h
  · rw [F_bad h, Nat.cast_zero]; positivity
  · by_cases hab : a = b
    · subst hab
      rw [F_bad (fun h => h [] [a] [] (by simp) (by simp)), Nat.cast_zero]; positivity
    have h1 := F_two hab (k-1)
    rw [Nat.sub_add_cancel hnk] at h1
    rw [← h1, ← mul_assoc]
    exact le_mul_of_one_le_left (by positivity) h
  · calc (F s (k-n) : ℝ) ≤ F t (k-n) := by exact_mod_cast h3.F_le _
      _ ≤ hi t (k-n) * W β (k-n) := hv t h1 h2
      _ ≤ hi t (k-n) * (pr ρ k n * W β k) := mul_le_mul_of_nonneg_left hr h4
      _ = pr ρ k n * hi t (k-n) * W β k := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h5 hw

/-! ## One step for an entry -/

/-- The upper entry of `w` at `k` follows from lower entries at smaller lengths. `K` is any set of
words that destroy square-freeness after `w`, none a prefix of another. -/
def HiStep (ρ : ℕ → ℝ) (lo hi : List β → ℕ → ℝ) (k : ℕ) (w : List β) : Prop :=
  ∃ (x : List β) (l : β) (K : Finset (List β)) (c : List β → ℝ), w = x ++ [l] ∧
    (∀ p ∈ K, p.length ≤ k ∧ ¬ Good (w ++ p) ∧ TermLo ρ lo k p.length ([l] ++ p) (c p)) ∧
    (∀ p ∈ K, ∀ p' ∈ K, p <+: p' → p = p') ∧
    1 - ∑ p ∈ K, c p ≤ hi w k

/-- The lower entry of `w` at `k` follows from upper entries at smaller lengths. `K` contains all
kills with at most `M` letters, and `T` bounds the share lost through longer ones. -/
def LoStep (x₀ : ℝ) (ρ : ℕ → ℝ) (lo hi : List β → ℕ → ℝ) (k : ℕ) (w : List β) : Prop :=
  ∃ (x : List β) (l : β) (K : Finset (List β)) (c : List β → ℝ) (M : ℕ) (T : ℝ), w = x ++ [l] ∧
    (∀ p, Kill w l p → p.length ≤ M → p.length ≤ k → p ∈ K) ∧
    (∀ p ∈ K, p ≠ [] ∧ p.length ≤ k ∧ TermHi ρ hi k p.length ([l] ++ p) (c p)) ∧
    0 ≤ T ∧ (k ≤ M ∨ tailSum x₀ 2 M + (w.length-1 : ℕ) * x₀^(M+1) ≤ T) ∧
    lo w k ≤ 1 - ∑ p ∈ K, c p - T

theorem hi_step {ρ : ℕ → ℝ} {lo hi : List β → ℕ → ℝ} {k : ℕ} {w : List β}
    (h : HiStep ρ lo hi k w) (hg : Good w) (h0 : ∀ k, 0 ≤ ρ k)
    (hr : ∀ j, 1 ≤ j → j ≤ k → RatioLo β ρ j) (hv : ∀ j < k, LoValid β lo j) :
    (F w k : ℝ) ≤ hi w k * W β k := by
  obtain ⟨x, l, K, c, rfl, h1, h2, h3⟩ := h
  have a1 : (F (x ++ [l]) k : ℝ) + ∑ p ∈ K, (Fp [l] p k : ℝ) ≤ W β k := by
    exact_mod_cast F_kills_le x l k K (fun p hp => (h1 p hp).2.1) h2
  have a2 : (∑ p ∈ K, c p) * W β k ≤ ∑ p ∈ K, (Fp [l] p k : ℝ) := by
    rw [sum_mul]
    apply sum_le_sum
    intro p hp
    obtain ⟨b1, b2, b3⟩ := h1 p hp
    have b4 : 1 ≤ p.length := by
      rw [Nat.one_le_iff_ne_zero, Ne, List.length_eq_zero_iff]
      rintro rfl; exact b2 (by simpa using hg)
    unfold Fp; rw [if_pos b1]
    exact b3.le b1 (hv _ (by omega)) (pr_le h0 hr b1)
  have a3 := mul_le_mul_of_nonneg_right h3 (show (0:ℝ) ≤ W β k by positivity)
  rw [sub_mul, one_mul] at a3
  linarith

theorem lo_step {x₀ : ℝ} (hx0 : 0 < x₀) (hx1 : x₀ < 1) {ρ : ℕ → ℝ} {lo hi : List β → ℕ → ℝ} {k : ℕ}
    {w : List β} (h : LoStep x₀ ρ lo hi k w) (hg : Good w) (h0 : ∀ k, 0 ≤ ρ k) (h0' : ∀ k, ρ k ≤ x₀)
    (hr : ∀ j, 1 ≤ j → j ≤ k → RatioHi β ρ j) (hv : ∀ j < k, HiValid β hi j) :
    lo w k * W β k ≤ F w k := by
  have hw : (0:ℝ) ≤ W β k := by positivity
  obtain ⟨x, l, K, c, M, T, rfl, h1, h2, h3, h4, h5⟩ := h
  have a1 : (W β k : ℝ) ≤ F (x ++ [l]) k + ∑ p ∈ K, (Fp [l] p k : ℝ) +
    lost β (x ++ [l]).length M k := by
    exact_mod_cast F_kills_ge x l k M hg K h1
  have a2 : ∑ p ∈ K, (Fp [l] p k : ℝ) ≤ (∑ p ∈ K, c p) * W β k := by
    rw [sum_mul]
    apply sum_le_sum
    intro p hp
    obtain ⟨b1, b2, b3⟩ := h2 p hp
    have b4 := List.length_pos_iff.mpr b1
    unfold Fp; rw [if_pos b2]
    exact b3.ge b2 (hv _ (by omega)) (le_pr h0 hr b2)
  have hW : ∀ i ≤ k, (W β (k-i) : ℝ) ≤ x₀^i * W β k := by
    intro i hi
    refine (le_pr h0 hr hi).trans (mul_le_mul_of_nonneg_right ?_ hw)
    unfold pr
    calc _ ≤ ∏ _j ∈ range i, x₀ := prod_le_prod (fun _ _ => h0 _) fun _ _ => h0' _
      _ = _ := by simp
  have a3 : (lost β (x ++ [l]).length M k : ℝ) ≤ T * W β k := by
    rcases h4 with h4 | h4
    · rw [lost_eq_zero h4, Nat.cast_zero]; positivity
    · exact (lost_le hx0 hx1 hW _ M).trans (mul_le_mul_of_nonneg_right h4 hw)
  have a4 := mul_le_mul_of_nonneg_right h5 hw
  rw [sub_mul, sub_mul, one_mul] at a4
  linarith

theorem hi_trivial {hi : List β → ℕ → ℝ} {w : List β} {j : ℕ} (hne : w ≠ []) (h : 1 ≤ hi w j) :
    (F w j : ℝ) ≤ hi w j * W β j :=
  (show (F w j : ℝ) ≤ W β j by exact_mod_cast F_le_W hne j).trans
    (le_mul_of_one_le_left (by positivity) h)

/-- **Soundness for entries**, when the ratio bounds are known: if every entry is known or passes
its step, every entry is correct. -/
theorem entries_sound {x₀ : ℝ} (hx0 : 0 < x₀) (hx1 : x₀ < 1) {ρlo ρhi : ℕ → ℝ}
    {lo hi : List β → ℕ → ℝ}
    (h0 : ∀ k, 0 ≤ ρlo k) (h0' : ∀ k, 0 ≤ ρhi k) (h1 : ∀ k, ρhi k ≤ x₀) (k : ℕ)
    (hr : ∀ j, 1 ≤ j → j ≤ k → RatioLo β ρlo j ∧ RatioHi β ρhi j)
    (hhi : ∀ j ≤ k, ∀ w, w ≠ [] → Good w → (F w j : ℝ) ≤ hi w j * W β j ∨ HiStep ρlo lo hi j w)
    (hlo : ∀ j ≤ k, ∀ w, w ≠ [] → Good w → lo w j * W β j ≤ F w j ∨ LoStep x₀ ρhi lo hi j w) :
    ∀ j ≤ k, LoValid β lo j ∧ HiValid β hi j := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hj
    constructor
    · intro w hne hg
      rcases hlo j hj w hne hg with h | h
      · exact h
      · exact lo_step hx0 hx1 h hg h0' h1 (fun i h2 h3 => (hr i h2 (by omega)).2)
          (fun i hi => (ih i hi (by omega)).2)
    · intro w hne hg
      rcases hhi j hj w hne hg with h | h
      · exact h
      · exact hi_step h hg h0 (fun i h2 h3 => (hr i h2 (by omega)).1)
          (fun i hi => (ih i hi (by omega)).1)

end LargeLists
