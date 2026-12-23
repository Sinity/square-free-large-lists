module

public import LargeLists.Basic

@[expose] public section

/-!
# Growth of the reference counts, and the general lower bound for `F h k`

`lam` and `rho` are rational bounds valid for every alphabet of at least five letters.
-/

namespace LargeLists

open Finset
open scoped Classical

noncomputable def lam : ℝ := 5/18
/-- Bound for `(q-1)*lam`. -/
noncomputable def mu : ℝ := 10/9
noncomputable def rho : ℝ := 25/81
/-- `1/((1-lam)(1-rho))` -/
noncomputable def geo : ℝ := 1/((1-lam)*(1-rho))

theorem lam_pos : 0 < lam := by norm_num [lam]
theorem lam_lt : lam < 1 := by norm_num [lam]
theorem rho_pos : 0 < rho := by norm_num [rho]
theorem rho_lt : rho < 1 := by norm_num [rho]
theorem mu_pos : 0 < mu := by norm_num [mu]
theorem mu_lam : mu * lam = rho := by norm_num [mu, lam, rho]
theorem geo_pos : 0 < geo := by norm_num [geo, lam, rho]

theorem geom_le {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) (s : Finset ℕ) :
    ∑ i ∈ s, x^i ≤ 1/(1-x) := by
  rw [one_div, ← tsum_geometric_of_lt_one h0 h1]
  exact (summable_geometric_of_lt_one h0 h1).sum_le_tsum s (fun i _ => by positivity)

variable {β : Type} [Fintype β] [Inhabited β]

theorem W_succ_le (k : ℕ) : W β (k+1) ≤ (Fintype.card β - 1) * W β k := by
  have h : W β (k+1) = ∑ a : β, F [default, a] k := by
    unfold W; rw [F_succ]; rfl
  rw [h, ← sum_erase_add _ _ (mem_univ (default : β))]
  have h0 : F [(default : β), default] k = 0 := by
    apply F_bad
    intro hg
    exact hg [] [default] [] (by simp) (by simp)
  rw [h0, add_zero]
  calc _ ≤ ∑ a ∈ univ.erase (default : β), W β k := sum_le_sum fun a _ => F_le_W (by simp) k
    _ = _ := by simp [card_erase_of_mem]

theorem W_lower (k : ℕ) :
    Fintype.card β * W β k ≤ W β (k+1) + ∑ m ∈ range (k+1), W β m := by
  let y : β := default
  let E := (wordsOf β (k+1)).filter fun u => Good (y :: u.take k)
  let B := fun m => E.filter fun u => Forced [y] u (k+1-m) m (k+1)
  have hE : Fintype.card β * W β k ≤ E.card := by
    unfold W F
    rw [← card_univ, ← card_product]
    apply card_le_card_of_injOn (fun x => x.2 ++ [x.1])
    · rintro ⟨a, v⟩ hv
      simp only [coe_product, coe_univ, Set.mem_prod, Set.mem_univ, true_and, mem_coe, mem_filter,
        mem_wordsOf] at hv
      simp only [E, mem_coe, mem_filter, mem_wordsOf, List.length_append, hv.1,
        List.length_singleton, true_and]
      rw [List.take_append_of_le_length hv.1.ge, List.take_of_length_le hv.1.le]
      exact hv.2
    · rintro ⟨a, v⟩ _ ⟨a', v'⟩ _ h
      have := List.append_inj' h rfl
      simp at this
      simp [this]
  have hsub : E ⊆ ((wordsOf β (k+1)).filter fun u => Good ([y] ++ u)) ∪ (range (k+1)).biUnion B := by
    intro u hu
    have hu' := mem_filter.mp hu
    have hlen := mem_wordsOf.mp hu'.1
    rw [mem_union]
    by_cases hg : Good ([y] ++ u)
    · left; exact mem_filter.mpr ⟨hu'.1, hg⟩
    right
    obtain ⟨s, p, hp, hl, he⟩ := not_good hg
    simp only [List.length_append, List.length_singleton, hlen] at hl
    have hend : s + 2*p = k + 2 := by
      by_contra hne
      apply (good_iff _).mp hu'.2 s p
      refine ⟨hp, by simp [hlen]; omega, fun i hi => ?_⟩
      have e : y :: u.take k = ([y] ++ u).take (k+1) := by simp
      rw [e, List.getElem?_take_of_lt (by omega), List.getElem?_take_of_lt (by omega)]
      exact he i hi
    rw [mem_biUnion]
    refine ⟨k+1-p, by rw [mem_range]; omega, mem_filter.mpr ⟨hu, ?_⟩⟩
    intro i h1 h2
    have := he (i - (k+1-p)) (by omega)
    have e1 : s + p + (i - (k+1-p)) = i + 1 := by omega
    have e2 : [y].length + i - (k+1-(k+1-p)) = s + (i - (k+1-p)) := by simp; omega
    rw [e2, this, e1]
    simp
  have hB : ∀ m ∈ range (k+1), (B m).card ≤ W β m := by
    intro m hm
    rw [mem_range] at hm
    rw [← F_single y m]
    apply card_le_card_of_injOn (List.take m)
    · intro u hu
      have hu1 := mem_filter.mp (mem_filter.mp hu).1
      have hlen := mem_wordsOf.mp hu1.1
      simp only [mem_coe, mem_filter, mem_wordsOf, List.length_take, hlen]
      refine ⟨by omega, ?_⟩
      have h2 : y :: u.take k = ([y] ++ u.take m) ++ (u.take k).drop m := by
        have : u.take m = (u.take k).take m := by rw [List.take_take]; congr 1; omega
        rw [this, List.append_assoc, List.take_append_drop]; rfl
      rw [h2] at hu1
      exact hu1.2.left
    · intro u hu v hv he
      have hu1 := mem_filter.mp hu
      have hv1 := mem_filter.mp hv
      have := forced_agree (by simp) (by omega) hu1.2 hv1.2 he
      have l1 := mem_wordsOf.mp (mem_filter.mp hu1.1).1
      have l2 := mem_wordsOf.mp (mem_filter.mp hv1.1).1
      rwa [List.take_of_length_le l1.le, List.take_of_length_le l2.le] at this
  calc _ ≤ E.card := hE
    _ ≤ _ := card_le_card hsub
    _ ≤ _ := card_union_le _ _
    _ ≤ _ := by
      rw [← F_single y (k+1)]
      exact Nat.add_le_add_left (card_biUnion_le.trans (sum_le_sum hB)) _

section Large
variable (hq : 5 ≤ Fintype.card β)
include hq

/-- One rational ratio that controls all growth. -/
theorem exists_ratio : ∃ x : ℝ, 0 < x ∧ x ≤ lam ∧ ((Fintype.card β : ℝ) - 1) * x ≤ mu ∧
    ∀ k, (W β k : ℝ) ≤ x * W β (k+1) := by
  have hq' : (5:ℝ) ≤ Fintype.card β := by exact_mod_cast hq
  set q : ℝ := (Fintype.card β : ℝ) with hqdef
  let b : ℝ := q - 7/5
  have hb : 18/5 ≤ b := by simp only [b]; linarith
  have hb0 : 0 < b := by linarith
  have hx0 : 0 < b⁻¹ := by positivity
  have hxl : b⁻¹ ≤ lam := by
    have := inv_anti₀ (by norm_num : (0:ℝ) < 18/5) hb
    norm_num [lam] at this ⊢
    exact this
  have hx1 : b⁻¹ < 1 := hxl.trans_lt lam_lt
  refine ⟨b⁻¹, hx0, hxl, ?_, ?_⟩
  · rw [← div_eq_mul_inv, div_le_iff₀ hb0]
    simp only [b, mu]; linarith
  · intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      have hp : ∀ i, i ≤ k → (W β (k-i) : ℝ) ≤ (b⁻¹)^i * W β k := by
        intro i
        induction i with
        | zero => simp
        | succ i ihi =>
          intro hik
          have h1 := ih (k-(i+1)) (by omega)
          rw [show k-(i+1)+1 = k-i by omega] at h1
          calc _ ≤ _ := h1
            _ ≤ b⁻¹ * ((b⁻¹)^i * W β k) := mul_le_mul_of_nonneg_left (ihi (by omega)) hx0.le
            _ = _ := by ring
      have hs : (∑ m ∈ range (k+1), (W β m : ℝ)) ≤ 1/(1-b⁻¹) * W β k := by
        rw [← sum_range_reflect]
        calc _ ≤ ∑ i ∈ range (k+1), (b⁻¹)^i * (W β k : ℝ) := by
              apply sum_le_sum
              intro i hi
              rw [mem_range] at hi
              rw [show k+1-1-i = k-i by omega]
              exact hp i (by omega)
          _ = (∑ i ∈ range (k+1), (b⁻¹)^i) * (W β k : ℝ) := by rw [sum_mul]
          _ ≤ _ := mul_le_mul_of_nonneg_right (geom_le hx0.le hx1 _) (by positivity)
      have hl : q * W β k ≤ W β (k+1) + ∑ m ∈ range (k+1), (W β m : ℝ) := by
        have := W_lower (β := β) k
        rw [hqdef]
        exact_mod_cast this
      have hr : 1/(1-b⁻¹) ≤ 7/5 := by
        have h1 : b⁻¹ ≤ 5/18 := hxl
        rw [div_le_iff₀ (by linarith)]
        linarith
      have hw : (0:ℝ) ≤ W β k := by positivity
      have hf : b * W β k ≤ W β (k+1) := by
        have := mul_le_mul_of_nonneg_right hr hw
        simp only [b]
        nlinarith
      rw [← div_eq_inv_mul, le_div_iff₀ hb0]
      linarith

theorem W_ratio (k i : ℕ) (hi : i ≤ k) : (W β (k-i) : ℝ) ≤ lam^i * W β k := by
  obtain ⟨x, hx0, hxl, -, hx⟩ := exists_ratio hq
  induction i with
  | zero => simp
  | succ i ih =>
    have h1 := hx (k-(i+1))
    rw [show k-(i+1)+1 = k-i by omega] at h1
    calc _ ≤ _ := h1
      _ ≤ lam * (lam^i * W β k) :=
        mul_le_mul hxl (ih (by omega)) (by positivity) lam_pos.le
      _ = _ := by ring

/-- Product bound: `W_r ≤ (q-1)^r` against `t ≥ r` places. -/
theorem W_prod (N r t : ℕ) (hrt : r ≤ t) (htN : t ≤ N) :
    (W β r : ℝ) * W β (N-t) ≤ mu^r * lam^(t-r) * W β N := by
  obtain ⟨x, hx0, hxl, hqx, hx⟩ := exists_ratio hq
  have hq' : (5:ℝ) ≤ Fintype.card β := by exact_mod_cast hq
  set Q : ℝ := (Fintype.card β : ℝ) - 1 with hQ
  have hQ0 : 0 < Q := by linarith
  have h1 : ∀ m, (W β m : ℝ) ≤ Q^m := by
    intro m
    induction m with
    | zero => simp [W_zero]
    | succ m ih =>
      have h2 : (W β (m+1) : ℝ) ≤ Q * W β m := by
        have := W_succ_le (β := β) m
        have h3 : ((Fintype.card β - 1 : ℕ) : ℝ) = Q := by
          rw [Nat.cast_sub (by omega)]; simp [hQ]
        rw [← h3]; exact_mod_cast this
      calc _ ≤ _ := h2
        _ ≤ Q * Q^m := mul_le_mul_of_nonneg_left ih hQ0.le
        _ = _ := by ring
  have h2 : ∀ t ≤ N, (W β (N-t) : ℝ) ≤ x^t * W β N := by
    intro t
    induction t with
    | zero => simp
    | succ i ih =>
      intro hik
      have h1 := hx (N-(i+1))
      rw [show N-(i+1)+1 = N-i by omega] at h1
      calc _ ≤ _ := h1
        _ ≤ x * (x^i * W β N) := mul_le_mul_of_nonneg_left (ih (by omega)) hx0.le
        _ = _ := by ring
  calc (W β r : ℝ) * W β (N-t) ≤ Q^r * (x^t * W β N) :=
        mul_le_mul (h1 r) (h2 _ htN) (by positivity) (by positivity)
    _ = (Q*x)^r * x^(t-r) * W β N := by
        obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hrt
        rw [Nat.add_sub_cancel_left, mul_pow, pow_add]; ring
    _ ≤ mu^r * lam^(t-r) * W β N := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact mul_le_mul (pow_le_pow_left₀ (by positivity) hqx r)
        (pow_le_pow_left₀ hx0.le hxl _) (by positivity) (pow_nonneg mu_pos.le _)

theorem W_two (k m i : ℕ) (h : 2*m+i ≤ k) :
    (W β m : ℝ) * W β (k-(2*m+i)) ≤ rho^m * lam^i * W β k := by
  have := W_prod hq k m (2*m+i) (by omega) h
  rwa [show 2*m+i-m = m+i by omega, pow_add, ← mul_assoc, ← mul_pow, mu_lam] at this

theorem W_anti {i k : ℕ} (hi : i ≤ k) : (W β i : ℝ) ≤ W β k := by
  have := W_ratio hq k (k-i) (by omega)
  rw [show k-(k-i) = i by omega] at this
  exact this.trans (mul_le_of_le_one_left (by positivity) (pow_le_one₀ lam_pos.le lam_lt.le))

end Large

/-- Upper bound for the continuations that create a square starting at least `A` letters
before the end of the history, with its centre at or after that end. -/
noncomputable def central (β : Type) [Fintype β] [Inhabited β] (A k : ℕ) : ℝ :=
  ∑ a ∈ Icc A k, ∑ m ∈ (range (k+1)).filter (fun m => 2*m+a ≤ k),
    (W β m : ℝ) * W β (k-(2*m+a))

theorem central_nonneg (A k : ℕ) : 0 ≤ central β A k :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => by positivity

theorem central_eq_zero {A k : ℕ} (h : k < A) : central β A k = 0 := by
  unfold central; rw [Icc_eq_empty (by omega)]; rfl

theorem central_le (hq : 5 ≤ Fintype.card β) (A c k : ℕ) (hcA : c ≤ A) (hck : c ≤ k) :
    central β A k ≤ lam^(A-c) * geo * W β (k-c) := by
  unfold central
  calc _ ≤ ∑ a ∈ Icc A k, ∑ m ∈ (range (k+1)).filter (fun m => 2*m+a ≤ k),
        rho^m * lam^(a-c) * (W β (k-c) : ℝ) := by
        apply sum_le_sum; intro a ha
        apply sum_le_sum; intro m hm
        have h1 := (mem_Icc.mp ha).1
        have h2 := (mem_filter.mp hm).2
        have := W_two hq (k-c) m (a-c) (by omega)
        rwa [show k-c-(2*m+(a-c)) = k-(2*m+a) by omega] at this
    _ ≤ ∑ a ∈ Icc A k, 1/(1-rho) * lam^(a-c) * (W β (k-c) : ℝ) := by
        apply sum_le_sum; intro a _
        rw [← sum_mul, ← sum_mul]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact mul_le_mul_of_nonneg_right (geom_le rho_pos.le rho_lt _) (pow_nonneg lam_pos.le _)
    _ = 1/(1-rho) * (∑ a ∈ Icc A k, lam^(a-c)) * (W β (k-c) : ℝ) := by
        rw [mul_sum, sum_mul]
    _ ≤ 1/(1-rho) * (lam^(A-c) * (1/(1-lam))) * (W β (k-c) : ℝ) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        apply mul_le_mul_of_nonneg_left _ (by have := rho_lt; exact one_div_nonneg.mpr (by linarith))
        have : ∀ a ∈ Icc A k, lam^(a-c) = lam^(A-c) * lam^(a-A) := by
          intro a ha
          rw [← pow_add]; congr 1; have := (mem_Icc.mp ha).1; omega
        rw [sum_congr rfl this, ← mul_sum]
        apply mul_le_mul_of_nonneg_left _ (pow_nonneg lam_pos.le _)
        rw [← sum_image (s := Icc A k) (g := fun a => a - A) (f := fun i => lam^i)]
        · exact geom_le lam_pos.le lam_lt _
        · intro a ha b hb h
          have h1 := (mem_Icc.mp (mem_coe.mp ha)).1
          have h2 := (mem_Icc.mp (mem_coe.mp hb)).1
          simp only at h
          omega
    _ = _ := by unfold geo; rw [one_div_mul_eq_div, one_div, one_div, mul_inv]; ring

/-- Share of the words that start with `l` given letters. One given letter gets at most `1/(q-1)`. -/
noncomputable def wt (l : ℕ) : ℝ := if l = 1 then 1/4 else lam^l

theorem wt_nonneg (l : ℕ) : 0 ≤ wt l := by
  unfold wt; split
  · norm_num
  · exact pow_nonneg lam_pos.le _

theorem wt_le_pow (l : ℕ) : wt l ≤ lam^l := by
  unfold wt; split
  · rename_i h; rw [h]; norm_num [lam]
  · exact le_rfl

theorem wt_le_quarter {l : ℕ} (h : 1 ≤ l) : wt l ≤ 1/4 := by
  unfold wt; split
  · exact le_rfl
  · calc lam^l ≤ lam^2 := pow_le_pow_of_le_one lam_pos.le lam_lt.le (by omega)
      _ ≤ _ := by norm_num [lam]

/-- By symmetry, a given first letter occurs in at most a share `1/(q-1)`. -/
theorem count_first (hq : 5 ≤ Fintype.card β) (y c : β) (S : Finset (List β)) (k : ℕ)
    (hS : ∀ v ∈ S, v.length = k+1 ∧ Good (y :: v) ∧ v[0]? = some c) :
    (S.card : ℝ) ≤ 1/4 * W β (k+1) := by
  by_cases hc : c = y
  · have : S = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro v hv
      obtain ⟨_, h2, h3⟩ := hS v hv
      cases v with
      | nil => simp at h3
      | cons a v =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at h3
        subst h3; subst hc
        exact h2 [] [a] v (by simp) (by simp)
    rw [this]; simp
  have h1 : S.card ≤ F [y, c] k := by
    unfold F
    apply card_le_card_of_injOn List.tail
    · intro v hv
      obtain ⟨h1, h2, h3⟩ := hS v hv
      cases v with
      | nil => simp at h3
      | cons a v =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at h3
        subst h3
        simp only [mem_coe, mem_filter, mem_wordsOf, List.tail_cons]
        exact ⟨by simpa using h1, h2⟩
    · intro v hv v' hv' h
      obtain ⟨h1, h2, h3⟩ := hS v hv
      obtain ⟨h1', h2', h3'⟩ := hS v' hv'
      cases v with
      | nil => simp at h3
      | cons a v =>
        cases v' with
        | nil => simp at h3'
        | cons a' v' =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at h3 h3'
          simp only [List.tail_cons] at h
          rw [h3, h3', h]
  have h2 : ∀ a ∈ univ.erase y, F [y, a] k = F [y, c] k := by
    intro a ha
    have := F_perm (Equiv.swap c a) [y, c] k
    rw [← this]
    simp only [List.map_cons, List.map_nil, Equiv.swap_apply_left]
    rw [Equiv.swap_apply_of_ne_of_ne (Ne.symm hc) (Ne.symm (ne_of_mem_erase ha))]
  have h3 : (Fintype.card β - 1) * F [y, c] k ≤ W β (k+1) := by
    rw [← F_single y (k+1), F_succ]
    calc _ = ∑ a ∈ univ.erase y, F [y, a] k := by
          rw [sum_congr rfl h2, sum_const, card_erase_of_mem (mem_univ _), card_univ, smul_eq_mul]
      _ ≤ _ := sum_le_sum_of_subset (erase_subset _ _)
  have h4 : 4 * S.card ≤ W β (k+1) :=
    (Nat.mul_le_mul (by omega : 4 ≤ Fintype.card β - 1) h1).trans h3
  have h5 : (4:ℝ) * S.card ≤ W β (k+1) := by exact_mod_cast h4
  linarith

/-- **General lower bound.** `M` contains every period `P` that can already be seen in `h`
(the last `d ≥ 1` letters repeat those `P` places earlier, `d < P`); such a square forces at
least `l P` letters. All other new squares are counted by `central`. -/
theorem F_lower (hq : 5 ≤ Fintype.card β) (h : List β) (hh : h ≠ []) (hg : Good h) (k : ℕ) (M : Finset ℕ) (l : ℕ → ℕ)
    (hM : ∀ P d, 1 ≤ d → d < P → P + d ≤ h.length →
      (∀ i < d, h[h.length-1-i]? = h[h.length-1-i-P]?) → P ∈ M ∧ l P ≤ P - d) :
    (W β k : ℝ) ≤ F h k + central β 2 k + ∑ P ∈ M.filter (fun P => l P ≤ k), wt (l P) * (W β k : ℝ) := by
  obtain ⟨t, y, rfl⟩ : ∃ t y, h = t ++ [y] := ⟨_, _, (List.dropLast_append_getLast hh).symm⟩
  set h := t ++ [y] with hdef
  have hH : h.length = t.length + 1 := by simp [hdef]
  have gl : ∀ (v : List β) i, i < h.length → (h ++ v)[i]? = h[i]? := fun v i hi =>
    List.getElem?_append_left hi
  have gr : ∀ (v : List β) i, (h ++ v)[h.length + i]? = v[i]? := fun v i => by
    rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
  have gt : ∀ (v : List β) i, (h ++ v)[t.length + i]? = ([y] ++ v)[i]? := fun v i => by
    have : h ++ v = t ++ ([y] ++ v) := by simp [hdef]
    rw [this, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
  clear_value h
  let V := (wordsOf β k).filter fun v => Good ([y] ++ v)
  let C := fun (a m : ℕ) => V.filter fun v => Forced h v (m+a) m (2*m+a)
  let I := fun P => V.filter fun v => 0 < P ∧ Forced h v P 0 (l P)
  have hsub : V ⊆ ((wordsOf β k).filter fun v => Good (h ++ v)) ∪
      ((Icc 2 k).biUnion fun a => ((range (k+1)).filter (fun m => 2*m+a ≤ k)).biUnion (C a)) ∪
      (M.filter (fun P => l P ≤ k)).biUnion I := by
    intro v hv
    have hv' := mem_filter.mp hv
    have hlen := mem_wordsOf.mp hv'.1
    rw [mem_union, mem_union]
    by_cases hgv : Good (h ++ v)
    · left; left; exact mem_filter.mpr ⟨hv'.1, hgv⟩
    obtain ⟨s, P, hP, hl, he⟩ := not_good hgv
    rw [List.length_append, hlen] at hl
    have h1 : s + 1 < h.length := by
      by_contra hs
      apply (good_iff _).mp hv'.2 (s - t.length) P
      refine ⟨hP, by simp [hlen]; omega, fun i hi => ?_⟩
      have := he i hi
      rwa [show s + i = t.length + (s - t.length + i) by omega,
        show s + P + i = t.length + (s - t.length + P + i) by omega, gt, gt] at this
    have h2 : h.length < s + 2*P := by
      by_contra hs
      apply (good_iff _).mp hg s P
      refine ⟨hP, by omega, fun i hi => ?_⟩
      have := he i hi
      rwa [gl v _ (by omega), gl v _ (by omega)] at this
    by_cases hc : h.length ≤ s + P
    · left; right
      rw [mem_biUnion]
      refine ⟨h.length - s, mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
      rw [mem_biUnion]
      refine ⟨s + P - h.length, mem_filter.mpr ⟨mem_range.mpr (by omega), by omega⟩, ?_⟩
      refine mem_filter.mpr ⟨hv, ?_⟩
      intro i hi1 hi2
      have := he (i - (s+P-h.length)) (by omega)
      rw [show s + P + (i - (s+P-h.length)) = h.length + i by omega, gr] at this
      rw [← this]
      congr 1; omega
    · right
      obtain ⟨hPM, hlP⟩ := hM P (h.length - s - P) (by omega) (by omega) (by omega) (by
        intro i hi
        have := he (h.length - s - P - 1 - i) (by omega)
        rw [gl v _ (by omega), gl v _ (by omega)] at this
        rw [show h.length - 1 - i = s + P + (h.length - s - P - 1 - i) by omega, ← this]
        congr 1; omega)
      rw [mem_biUnion]
      refine ⟨P, mem_filter.mpr ⟨hPM, by omega⟩, mem_filter.mpr ⟨hv, hP, ?_⟩⟩
      intro i _ hi2
      have := he (h.length - s - P + i) (by omega)
      rw [show s + P + (h.length - s - P + i) = h.length + i by omega, gr] at this
      rw [← this]
      congr 1; omega
  have hV : V.card = W β k := F_single y k
  have hC : ∀ a ∈ Icc 2 k, ∀ m ∈ (range (k+1)).filter (fun m => 2*m+a ≤ k),
      (C a m).card ≤ W β m * W β (k-(2*m+a)) := by
    intro a ha m hm
    have h1 := (mem_Icc.mp ha).1
    have h2 := (mem_filter.mp hm).2
    apply count_forced h y (C a m) (P := m+a) _ hh (by omega) (by omega)
    intro v hv
    have hv1 := mem_filter.mp hv
    have hv2 := mem_filter.mp hv1.1
    exact ⟨mem_wordsOf.mp hv2.1, hv2.2, hv1.2⟩
  have hI : ∀ P ∈ M.filter (fun P => l P ≤ k), ((I P).card : ℝ) ≤ wt (l P) * W β k := by
    intro P hP
    have hlk := (mem_filter.mp hP).2
    rcases Nat.eq_zero_or_pos P with h0 | h0
    · have : I P = ∅ := by
        simp only [I]; rw [filter_eq_empty_iff]; intro v _ h; omega
      rw [this]; simpa using mul_nonneg (wt_nonneg _) (Nat.cast_nonneg _)
    have hmem : ∀ v ∈ I P, v.length = k ∧ Good (y :: v) ∧ Forced h v P 0 (l P) := by
      intro v hv
      have hv1 := mem_filter.mp hv
      have hv2 := mem_filter.mp hv1.1
      exact ⟨mem_wordsOf.mp hv2.1, hv2.2, hv1.2.2⟩
    by_cases h1 : l P = 1
    · obtain ⟨k, rfl⟩ : ∃ k', k = k'+1 := ⟨k-1, by omega⟩
      rw [h1, wt, ite_eq_left rfl]
      have hlt : h.length - P < h.length := by omega
      apply count_first hq y (h[h.length - P])
      intro v hv
      obtain ⟨a1, a2, a3⟩ := hmem v hv
      refine ⟨a1, a2, ?_⟩
      rw [a3 0 le_rfl (by omega), Nat.add_zero, gl v _ hlt, List.getElem?_eq_getElem hlt]
    · have := count_forced h y (I P) (P := P) (m := 0) (L := l P) (k := k) hmem hh h0 (by omega)
      rw [W_zero, one_mul] at this
      rw [wt, ite_eq_right h1]
      exact le_trans (by exact_mod_cast this) (W_ratio hq k _ hlk)
  have hN : W β k ≤ F h k + (∑ a ∈ Icc 2 k, ∑ m ∈ (range (k+1)).filter (fun m => 2*m+a ≤ k),
      W β m * W β (k-(2*m+a))) + ∑ P ∈ M.filter (fun P => l P ≤ k), (I P).card := by
    rw [← hV]
    refine (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add
      ((card_union_le _ _).trans (Nat.add_le_add le_rfl ?_)) ?_))
    · exact card_biUnion_le.trans (sum_le_sum fun a ha => card_biUnion_le.trans
        (sum_le_sum (hC a ha)))
    · exact card_biUnion_le
  have hN' : (W β k : ℝ) ≤ F h k + central β 2 k +
      ∑ P ∈ M.filter (fun P => l P ≤ k), ((I P).card : ℝ) := by
    unfold central
    exact_mod_cast hN
  have := sum_le_sum hI
  linarith

end LargeLists
