module

public import LargeLists.Dead
public import LargeLists.Suffix

@[expose] public section

/-!
# Fees

`Dec` assigns to an invalid word `w` the edge `t` that writes the last fresh letter `z` of the first
copy. If the charge is `Short`, it is paid by `t'` (`Second`), the first edge of the second copy whose
letter is outside the alphabet current after `t`. Otherwise `t` pays. This file bounds the sum of all
charges at one edge and compares it with the gaps.
-/

namespace LargeLists

open Finset
open scoped Classical

variable {α β : Type} [Fintype β] [Inhabited β]

omit [Inhabited β] in
theorem exists_naming (s : List α) (h : s.toFinset.card ≤ Fintype.card β) [Nonempty β] :
    ∃ e : α → β, ∀ a ∈ s, ∀ b ∈ s, e a = e b → a = b := by
  obtain ⟨f⟩ : Nonempty (↥s.toFinset ↪ β) :=
    Function.Embedding.nonempty_of_card_le (by rwa [Fintype.card_coe])
  refine ⟨fun a => if h : a ∈ s.toFinset then f ⟨a, h⟩ else Classical.arbitrary β, ?_⟩
  intro a ha b hb hab
  have ha' := List.mem_toFinset.mpr ha
  have hb' := List.mem_toFinset.mpr hb
  simp only [ha', hb', dite_eq_left] at hab
  exact congrArg Subtype.val (f.injective hab)

/-- The charge is paid at the second fresh edge. Let `S` be the current suffix with `q - 1` letters
and `T` the part of it after its oldest letter. This happens only if `2 |T| < |S|`: for the two
shortest squares, and if every letter completes a square after `S`, also for the next few. -/
def Short (q : ℕ) (u Y B : List α) : Prop :=
  2 * (suf (q-2) u).length + 1 ≤ (suf (q-1) u).length ∧
    ((B.length = (suf (q-1) u).length + 1 ∧ Y.length ≤ 1) ∨
      (Dead (suf (q-1) u) ∧ Y.length + B.length ≤ (suf (q-1) u).length + 4))

/-- `v' x` is the prefix of `w` that ends with the first letter `x` of the second copy
outside the alphabet that is current after `u z`. -/
structure Second (q : ℕ) (v' : List α) (x : α) (u : List α) (z : α) (Y B Z R : List α) : Prop where
  pre : v' = u ++ z :: (Y ++ Z)
  split : B ++ z :: Y = Z ++ x :: R
  old : ∀ a ∈ Z, a ∈ suf (q-1) u ++ [z]
  new : x ∉ suf (q-1) u ++ [z]
  len : Z.length + (suf (q-1) u).length + 1 ≤ B.length

theorem Dec.second {q : ℕ} (hq : 1 ≤ q) {w u : List α} {z : α} {Y B : List α} (h : Dec q w u z Y B) :
    ∃ v' x Z R, Second q v' x u z Y B Z R ∧ w = v' ++ [x] ++ R := by
  obtain ⟨G, o, h1, h2, h3, h4, h5⟩ := h.fresh.split hq
  have h6 : o :: suf (q-1) u <:+ B := by
    apply List.suffix_of_suffix_length_le _ h.suffix (by simpa using h.len)
    exact List.IsSuffix.trans ⟨G, h1.symm⟩ (suf_suffix q u)
  obtain ⟨B', rfl⟩ := h6
  have ho : o ∉ suf (q-1) u ++ [z] := by simp [h2, h5.symm]
  obtain ⟨Z, x, R, e1, e2, e3, e4⟩ := first_out (suf (q-1) u ++ [z]) B' (suf (q-1) u ++ z :: Y) o ho
  have e5 : B' ++ o :: suf (q-1) u ++ z :: Y = Z ++ x :: R := by rw [← e1]; simp
  refine ⟨u ++ z :: (Y ++ Z), x, Z, R, ⟨rfl, e5, e2, e3, by simp; omega⟩, ?_⟩
  rw [h.eq]
  have : u ++ z :: Y ++ (B' ++ o :: suf (q-1) u) ++ z :: Y =
    u ++ z :: Y ++ ((B' ++ o :: suf (q-1) u) ++ z :: Y) := by simp
  rw [this, e5]; simp

theorem Second.fresh {q : ℕ} (hq : 1 ≤ q) {v' w u : List α} {x z : α} {Y B Z R : List α}
    (h : Second q v' x u z Y B Z R) (hd : Dec q w u z Y B) : Fresh q v' x := by
  rw [h.pre]
  apply run_letters hq hd.fresh _ _ h.new
  intro y hy
  rcases List.mem_append.mp hy with hy | hy
  · exact hd.old y hy
  · exact h.old y hy

/-- What a charge at the second edge says about the history there, and its size. -/
theorem Second.facts {q : ℕ} (hq : 5 ≤ q) {v' w u : List α} {x z : α} {Y B Z R : List α}
    (h : Second q v' x u z Y B Z R) (hd : Dec q w u z Y B) (hs : Short q u Y B) (hu : Good u) :
    (∃ T, suf (q-1) v' = T ++ z :: (Y ++ Z) ∧ z ∉ T ∧ (Y ++ Z).length ≤ 3) ∧
    w.length + Z.length = v'.length + 1 + B.length + Y.length ∧
    ((B.length = (suf (q-1) u).length + 1 ∧ Y.length ≤ 1 ∧
        (suf (q-1) v').length + 4 ≤ B.length + Y.length + Z.length) ∨
      (suf (q-1) v').length + 8 + (B.length - (suf (q-1) u).length - 1) ≤
        B.length + Y.length + Z.length) := by
  obtain ⟨G, o, h1, h2, h3, h4, h5⟩ := hd.fresh.split (by omega)
  have hf := h.fresh (by omega) hd
  obtain ⟨G', o', k1, k2, k3, k4, k5⟩ := hf.split (by omega)
  have hE : (Y ++ Z).length ≤ 3 := by
    have := h.len; have := hs.2; have := hd.len
    rw [List.length_append]; omega
  have hrun : suf q v' = suf (q-1) u ++ z :: (Y ++ Z) := by
    rw [h.pre]
    apply suf_run (by omega) hd.fresh
    intro y hy
    rcases List.mem_append.mp hy with hy | hy
    · exact hd.old y hy
    · exact h.old y hy
  have hsub : suf (q-1) v' <:+ suf (q-1) u ++ z :: (Y ++ Z) := by
    rw [← hrun]; exact ⟨G' ++ [o'], by rw [k1]; simp⟩
  refine ⟨?_, ?_, ?_⟩
  · have h7 : z :: (Y ++ Z) <:+ suf (q-1) v' := by
      apply suf_max
      · rw [h.pre]; exact List.suffix_append _ _
      · have := List.toFinset_card_le (z :: (Y ++ Z))
        simp only [List.length_cons] at this
        omega
    obtain ⟨T, hT⟩ := h7
    refine ⟨T, hT.symm, ?_, hE⟩
    obtain ⟨A, hA⟩ := hsub
    rw [← hT, ← List.append_assoc] at hA
    have := List.append_cancel_right hA
    intro hz
    exact h4 (by rw [← this]; simp [hz])
  · have h8 := congrArg List.length h.split
    have h9 := congrArg List.length hd.eq
    rw [h.pre]
    simp only [List.length_append, List.length_cons] at h8 h9 ⊢
    omega
  · -- the oldest letter of `suf (q-1) u` is no longer needed after `z`
    obtain ⟨D, b, m1, m2, m3⟩ := suf_split (m := q-2) (u := suf (q-1) u) (by omega)
    rw [suf_suf (by omega)] at m1 m2 m3
    have h7 : (suf (q-1) v').length ≤ (suf (q-2) u).length + 1 + (Y ++ Z).length := by
      by_contra hn
      have h8 : b :: suf (q-2) u ++ z :: (Y ++ Z) <:+ suf (q-1) v' := by
        apply List.suffix_of_suffix_length_le _ hsub
        · simp at hn ⊢; omega
        · refine ⟨D, ?_⟩
          conv_rhs => rw [m1]
          simp
      have h9 := card_mono h8
      have h10 : z ∉ b :: suf (q-2) u := fun hz => h4 (by rw [m1]; exact List.mem_append_right _ hz)
      have h11 : (b :: suf (q-2) u ++ [z]).toFinset.card ≤
          (b :: suf (q-2) u ++ z :: (Y ++ Z)).toFinset.card := by
        apply card_le_card
        intro a ha
        simp only [List.mem_toFinset, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ha ⊢
        tauto
      rw [card_snoc h10, List.toFinset_cons, card_insert_of_notMem (by simpa using m2), m3] at h11
      omega
    have := h.len; have := hd.len
    rw [List.length_append] at h7
    have hT := List.toFinset_card_le (suf (q-2) u)
    obtain ⟨s1, s2⟩ := hs
    rcases s2 with ⟨s3, s4⟩ | ⟨s3, s4⟩
    · left; omega
    · right
      have hSg : Good (suf (q-1) u) := by
        obtain ⟨t, ht⟩ := suf_suffix (q-1) u
        rw [← ht] at hu; exact hu.right
      have := dead_length hSg (by omega) s3
      omega

/-- Continuations left after an invalid word `w` of a tree of depth `n`. -/
noncomputable def cost (β : Type) [Fintype β] [Inhabited β] (n : ℕ) (w : List α) : ℝ :=
  W β (n - w.length)

theorem cost_nonneg (n : ℕ) (w : List α) : 0 ≤ cost β n w := by unfold cost; positivity

section Large
variable (hq : 5 ≤ Fintype.card β)
include hq

/-! ### Charges at the first edge -/

/-- Group the charges at `u z` by `r = |Y|` and `δ = |B| - |S| - 1`; each group has at most
`W r` members. -/
theorem first_le {n : ℕ} {u : List α} {z : α} (Ω : Finset (List α)) (Y B : List α → List α)
    (p : ℕ → ℕ → Prop)
    (h : ∀ w ∈ Ω, Dec (Fintype.card β) w u z (Y w) (B w) ∧ w.length ≤ n ∧ Good (z :: Y w) ∧
      p (Y w).length ((B w).length - (suf (Fintype.card β - 1) u).length - 1)) :
    ∑ w ∈ Ω, cost β n w ≤ ∑ x ∈ (range (n+1) ×ˢ range (n+1)).filter (fun x =>
        2*x.1 + x.2 + (suf (Fintype.card β - 1) u).length + 2 ≤ n - (u.length+1) ∧ p x.1 x.2),
      (W β x.1 : ℝ) * W β (n - (u.length+1) - (2*x.1 + x.2 + (suf (Fintype.card β - 1) u).length + 2)) := by
  set L := (suf (Fintype.card β - 1) u).length with hL
  set K := (range (n+1) ×ˢ range (n+1)).filter (fun x : ℕ × ℕ =>
        2*x.1 + x.2 + L + 2 ≤ n - (u.length+1) ∧ p x.1 x.2) with hK
  let key : List α → ℕ × ℕ := fun w => ((Y w).length, (B w).length - L - 1)
  have hlen : ∀ w ∈ Ω, w.length = u.length + 1 + (2*(key w).1 + (key w).2 + L + 2) := by
    intro w hw
    have h1 := (h w hw).1
    have h2 := congrArg List.length h1.eq
    have h3 := h1.len
    simp only [List.length_append, List.length_cons] at h2
    simp only [key]
    omega
  have hmap : ∀ w ∈ Ω, key w ∈ K := by
    intro w hw
    have h1 := hlen w hw
    have h2 := (h w hw).2
    rw [hK, mem_filter, mem_product, mem_range, mem_range]
    exact ⟨⟨by omega, by omega⟩, by omega, h2.2.2⟩
  rw [← sum_fiberwise_of_maps_to hmap]
  apply sum_le_sum
  rintro ⟨r, d⟩ hx
  have hc : ∀ w ∈ Ω.filter (fun w => key w = (r,d)),
      cost β n w = W β (n - (u.length+1) - (2*r + d + L + 2)) := by
    intro w hw
    have h1 := hlen w (mem_filter.mp hw).1
    rw [(mem_filter.mp hw).2] at h1
    unfold cost
    congr 2; simp only at h1; omega
  rw [sum_congr rfl hc, sum_const, nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  norm_cast
  obtain ⟨e, he⟩ := exists_naming (β := β) (suf (Fintype.card β - 1) u ++ [z]) (by
    have h1 := suf_card (Fintype.card β - 1) u
    have h2 : (suf (Fintype.card β - 1) u ++ [z]).toFinset.card ≤
        (suf (Fintype.card β - 1) u).toFinset.card + 1 := by
      rw [List.toFinset_append]; exact (card_union_le _ _).trans (by simp)
    omega)
  rw [← F_single (e z) r]
  apply card_le_card_of_injOn (fun w => (Y w).map e)
  · intro w hw
    have hw := mem_filter.mp (mem_coe.mp hw)
    have h1 := h w hw.1
    simp only [mem_coe, mem_filter, mem_wordsOf, List.length_map]
    refine ⟨congrArg Prod.fst hw.2, ?_⟩
    have h2 : [e z] ++ (Y w).map e = (z :: Y w).map e := by simp
    rw [h2, good_map]
    · exact h1.2.2.1
    · have h3 : ∀ a ∈ z :: Y w, a ∈ suf (Fintype.card β - 1) u ++ [z] := by
        intro a ha
        rcases List.mem_cons.mp ha with rfl | ha
        · simp
        · exact h1.1.old a ha
      exact fun a ha b hb => he a (h3 a ha) b (h3 b hb)
  · intro w hw w' hw' heq
    have hw := mem_filter.mp (mem_coe.mp hw)
    have hw' := mem_filter.mp (mem_coe.mp hw')
    have h1 := (h w hw.1).1
    have h2 := (h w' hw'.1).1
    have hY : Y w = Y w' := by
      have hinj : ∀ (l l' : List α), (∀ a ∈ l, a ∈ suf (Fintype.card β - 1) u ++ [z]) →
          (∀ a ∈ l', a ∈ suf (Fintype.card β - 1) u ++ [z]) → l.map e = l'.map e → l = l' := by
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
      exact hinj _ _ h1.old h2.old heq
    have hB : B w = B w' := by
      have e1 := congrArg Prod.snd (hw.2.trans hw'.2.symm)
      simp only [key] at e1
      have := h1.len; have := h2.len
      have e2 : (B w).length = (B w').length := by omega
      exact (List.suffix_of_suffix_length_le h1.suffix h2.suffix e2.le).eq_of_length e2
    rw [h1.eq, h2.eq, hY, hB]

/-- All charges at one edge, relative to any earlier point `c ≤ L + 2`. -/
theorem sum_all (j L N c : ℕ) (hc : c ≤ L + 2) (hcj : c ≤ j) :
    ∑ x ∈ (range N ×ˢ range N).filter (fun x : ℕ × ℕ => 2*x.1 + x.2 + L + 2 ≤ j ∧ True),
      (W β x.1 : ℝ) * W β (j - (2*x.1 + x.2 + L + 2)) ≤ lam^(L+2-c) * geo * W β (j-c) := by
  calc _ ≤ ∑ x ∈ (range N ×ˢ range N).filter (fun x : ℕ × ℕ => 2*x.1 + x.2 + L + 2 ≤ j ∧ True),
        rho^x.1 * lam^x.2 * (lam^(L+2-c) * (W β (j-c) : ℝ)) := by
        apply sum_le_sum
        rintro ⟨r, d⟩ hx
        have h1 := (mem_filter.mp hx).2.1
        simp only at h1 ⊢
        have := W_two hq (j-c) r (d+(L+2-c)) (by omega)
        rw [show j-c-(2*r+(d+(L+2-c))) = j-(2*r+d+L+2) by omega, pow_add] at this
        linarith
    _ ≤ ∑ x ∈ range N ×ˢ range N, rho^x.1 * lam^x.2 * (lam^(L+2-c) * (W β (j-c) : ℝ)) := by
        apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        intro x _ _
        have := rho_pos; have := lam_pos
        positivity
    _ = (∑ r ∈ range N, rho^r) * (∑ d ∈ range N, lam^d) * (lam^(L+2-c) * (W β (j-c) : ℝ)) := by
        rw [← sum_mul, sum_product, sum_mul_sum]
    _ ≤ (1/(1-rho)) * (1/(1-lam)) * (lam^(L+2-c) * (W β (j-c) : ℝ)) := by
        have h1 := geom_le rho_pos.le rho_lt (range N)
        have h2 := geom_le lam_pos.le lam_lt (range N)
        have := lam_pos; have := rho_lt
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact mul_le_mul h1 h2 (sum_nonneg fun _ _ => by positivity)
          (one_div_nonneg.mpr (by linarith))
    _ = _ := by unfold geo; rw [one_div_mul_one_div, mul_comm (1-lam) (1-rho)]; ring

/-- The charges that stay at the first edge when some letter can follow `S`. -/
theorem sum_mid (j L N : ℕ) (hj : L + 2 ≤ j) :
    ∑ x ∈ (range N ×ˢ range N).filter (fun x : ℕ × ℕ => 2*x.1 + x.2 + L + 2 ≤ j ∧
        ¬ (x.2 = 0 ∧ x.1 ≤ 1)),
      (W β x.1 : ℝ) * W β (j - (2*x.1 + x.2 + L + 2)) ≤ 7/10 * W β (j-(L+2)) := by
  have hl := lam_pos; have hr := rho_pos; have hr1 := rho_lt; have hl1 := lam_lt
  calc _ ≤ ∑ x ∈ range N ×ˢ range N,
        ((rho^x.1 * (if 1 ≤ x.2 then lam^x.2 else 0)) +
          ((if 2 ≤ x.1 then rho^x.1 else 0) * (if x.2 = 0 then 1 else 0))) * (W β (j-(L+2)) : ℝ) := by
        refine le_trans (sum_le_sum ?_) (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) ?_)
        · rintro ⟨r, d⟩ hx
          have h1 := (mem_filter.mp hx).2
          simp only at h1 ⊢
          have := W_two hq (j-(L+2)) r d (by omega)
          rw [show j-(L+2)-(2*r+d) = j-(2*r+d+L+2) by omega] at this
          refine this.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
          rcases Nat.eq_zero_or_pos d with h | h
          · subst h
            rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_left rfl]; simp
          · rw [ite_eq_left (show 1 ≤ d from h), ite_eq_right (by omega : ¬ d = 0)]; simp
        · intro x _ _
          have a1 : (0:ℝ) ≤ if 1 ≤ x.2 then lam^x.2 else 0 := by split <;> positivity
          have a2 : (0:ℝ) ≤ if 2 ≤ x.1 then rho^x.1 else 0 := by split <;> positivity
          have a3 : (0:ℝ) ≤ if x.2 = 0 then 1 else 0 := by split <;> norm_num
          positivity
    _ = ((∑ r ∈ range N, rho^r) * (∑ d ∈ range N, (if 1 ≤ d then lam^d else 0)) +
          (∑ r ∈ range N, (if 2 ≤ r then rho^r else 0)) *
            (∑ d ∈ range N, (if d = 0 then (1:ℝ) else 0))) * (W β (j-(L+2)) : ℝ) := by
        rw [← sum_mul, sum_add_distrib, sum_product, sum_product, sum_mul_sum, sum_mul_sum]
    _ ≤ ((1/(1-rho)) * (lam^1/(1-lam)) + (rho^2*(1/(1-rho))) * 1) * (W β (j-(L+2)) : ℝ) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        have b1 := geom_le hr.le hr1 (range N)
        have b2 : ∑ d ∈ range N, (if 1 ≤ d then lam^d else 0) ≤ lam^1/(1-lam) := by
          rw [← sum_filter]
          exact inj_sum _ (fun d => d) 1 (fun _ _ _ _ h => h) (fun a ha => (mem_filter.mp ha).2)
        have b3 : ∑ r ∈ range N, (if 2 ≤ r then rho^r else 0) ≤ rho^2*(1/(1-rho)) := by
          have e : ∀ r ∈ (range N).filter (2 ≤ ·), rho^r = rho^2 * rho^(r-2) := by
            intro r h; rw [← pow_add]; congr 1; have := (mem_filter.mp h).2; omega
          rw [← sum_filter, sum_congr rfl e, ← mul_sum]
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          rw [← sum_image (s := (range N).filter (2 ≤ ·)) (g := fun r => r - 2) (f := fun i => rho^i)]
          · exact geom_le hr.le hr1 _
          · intro a ha b hb h
            have := (mem_filter.mp (mem_coe.mp ha)).2
            have := (mem_filter.mp (mem_coe.mp hb)).2
            simp only at h; omega
        have b4 : ∑ d ∈ range N, (if d = 0 then (1:ℝ) else 0) ≤ 1 := by
          rw [sum_ite_eq']; split <;> norm_num
        have c1 : (0:ℝ) ≤ 1/(1-rho) := one_div_nonneg.mpr (by linarith)
        apply add_le_add
        · exact mul_le_mul b1 b2 (sum_nonneg fun _ _ => by split <;> positivity) c1
        · exact mul_le_mul b3 b4 (sum_nonneg fun _ _ => by split <;> norm_num) (by positivity)
    _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        norm_num [lam, rho]

/-- The charges that stay at the first edge when no letter can follow `S`. -/
theorem sum_long (j L N : ℕ) (hj : L + 4 ≤ j) :
    ∑ x ∈ (range N ×ˢ range N).filter (fun x : ℕ × ℕ => 2*x.1 + x.2 + L + 2 ≤ j ∧ 4 ≤ x.1 + x.2),
      (W β x.1 : ℝ) * W β (j - (2*x.1 + x.2 + L + 2)) ≤ 3/4 * W β (j-(L+4)) := by
  let g : ℕ → ℝ := fun r => (if r = 0 then lam^2 else 0) + (if r = 1 then mu*lam^2 else 0) +
    (if r = 2 then mu^2*lam^2 else 0) + (if r = 3 then mu^3*lam^2 else 0) +
    (if 4 ≤ r then mu^2*rho^2*rho^(r-4) else 0)
  have hl := lam_pos; have hm := mu_pos; have hr := rho_pos; have hl1 := lam_lt
  calc _ ≤ ∑ x ∈ (range N ×ˢ range N).filter (fun x : ℕ × ℕ => 4 ≤ x.1 + x.2),
        mu^x.1 * lam^(x.1+x.2-2) * (W β (j-(L+4)) : ℝ) := by
        refine le_trans (sum_le_sum (g := fun x : ℕ × ℕ => mu^x.1 * lam^(x.1+x.2-2) * (W β (j-(L+4)) : ℝ)) ?_)
          (sum_le_sum_of_subset_of_nonneg ?_ ?_)
        · rintro ⟨r, d⟩ hx
          have h1 := (mem_filter.mp hx).2
          simp only at h1 ⊢
          have := W_prod hq (j-(L+4)) r (2*r+d-2) (by omega) (by omega)
          rwa [show j-(L+4)-(2*r+d-2) = j-(2*r+d+L+2) by omega,
            show 2*r+d-2-r = r+d-2 by omega] at this
        · intro x hx
          exact mem_filter.mpr ⟨(mem_filter.mp hx).1, (mem_filter.mp hx).2.2⟩
        · intro x _ _; positivity
    _ = ∑ r ∈ range N, (∑ d ∈ (range N).filter (fun d => 4 ≤ r + d), mu^r * lam^(r+d-2)) *
          (W β (j-(L+4)) : ℝ) := by
        rw [sum_filter, sum_product]
        apply sum_congr rfl; intro r _
        rw [sum_mul, sum_filter]
    _ ≤ ∑ r ∈ range N, (g r * (1/(1-lam))) * (W β (j-(L+4)) : ℝ) := by
        apply sum_le_sum; intro r _
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        rw [← mul_sum]
        have h1 := inj_sum ((range N).filter (fun d => 4 ≤ r + d)) (fun d => r+d-2) (max 2 (r-2))
          (by
            intro a ha b hb h
            have := (mem_filter.mp ha).2
            have := (mem_filter.mp hb).2
            omega) (by
            intro a ha
            have := (mem_filter.mp ha).2
            omega)
        calc _ ≤ mu^r * (lam^(max 2 (r-2))/(1-lam)) := mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = (mu^r * lam^(max 2 (r-2))) * (1/(1-lam)) := by ring
          _ ≤ _ := by
            apply mul_le_mul_of_nonneg_right _ (one_div_nonneg.mpr (by linarith))
            rcases Nat.lt_or_ge r 4 with h | h
            · interval_cases r <;> simp [g]
            · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
              have : max 2 (4+m-2) = m+2 := by omega
              rw [this]
              simp only [g]
              rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h,
                Nat.add_sub_cancel_left, ← mu_lam, mul_pow, mul_pow]
              apply le_of_eq; ring
    _ = (∑ r ∈ range N, g r) * (1/(1-lam)) * (W β (j-(L+4)) : ℝ) := by rw [← sum_mul, ← sum_mul]
    _ ≤ (lam^2 + mu*lam^2 + mu^2*lam^2 + mu^3*lam^2 + mu^2*rho^2*(1/(1-rho))) * (1/(1-lam)) *
          (W β (j-(L+4)) : ℝ) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        apply mul_le_mul_of_nonneg_right _ (one_div_nonneg.mpr (by linarith))
        simp only [g]
        rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, sum_add_distrib]
        have b : ∀ (c : ℕ) (y : ℝ), 0 ≤ y → ∑ r ∈ range N, (if r = c then y else 0) ≤ y := by
          intro c y hy
          rw [sum_ite_eq']; split
          · exact le_rfl
          · exact hy
        have b1 := b 0 (lam^2) (by positivity)
        have b2 := b 1 (mu*lam^2) (by positivity)
        have b3 := b 2 (mu^2*lam^2) (by positivity)
        have b3' := b 3 (mu^3*lam^2) (by positivity)
        have b4 : ∑ r ∈ range N, (if 4 ≤ r then mu^2*rho^2*rho^(r-4) else 0) ≤ mu^2*rho^2*(1/(1-rho)) := by
          rw [← sum_filter, ← mul_sum]
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          rw [← sum_image (s := (range N).filter (4 ≤ ·)) (g := fun r => r - 4) (f := fun i => rho^i)]
          · exact geom_le hr.le rho_lt _
          · intro a ha b hb h
            have := (mem_filter.mp (mem_coe.mp ha)).2
            have := (mem_filter.mp (mem_coe.mp hb)).2
            simp only at h; omega
        linarith
    _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        norm_num [lam, mu, rho]

/-! ### Charges at the second edge -/

omit hq in
/-- Given the edge, a charge is determined by `|Y|`, `|B| - |S| - 1` and `|Z|`. -/
theorem second_sum {n : ℕ} {v' : List α} {x : α} (Ω : Finset (List α))
    (u : List α → List α) (z : List α → α) (Y B Z R : List α → List α)
    (h : ∀ w ∈ Ω, Dec (Fintype.card β) w (u w) (z w) (Y w) (B w) ∧
      Second (Fintype.card β) v' x (u w) (z w) (Y w) (B w) (Z w) (R w))
    (K : Finset (ℕ × ℕ × ℕ)) (f : ℕ × ℕ × ℕ → ℝ) (hf : ∀ k, 0 ≤ f k) (X : ℝ) (hX : 0 ≤ X)
    (hK : ∀ w ∈ Ω, ((Y w).length, (B w).length - (suf (Fintype.card β - 1) (u w)).length - 1,
        (Z w).length) ∈ K ∧ cost β n w ≤ f ((Y w).length,
          (B w).length - (suf (Fintype.card β - 1) (u w)).length - 1, (Z w).length) * X) :
    ∑ w ∈ Ω, cost β n w ≤ (∑ k ∈ K, f k) * X := by
  let key : List α → ℕ × ℕ × ℕ := fun w =>
    ((Y w).length, (B w).length - (suf (Fintype.card β - 1) (u w)).length - 1, (Z w).length)
  have hinj : Set.InjOn key (Ω : Set (List α)) := by
    intro w hw w' hw' he
    obtain ⟨h1, h4⟩ := h w hw
    obtain ⟨h1', h4'⟩ := h w' hw'
    simp only [key, Prod.mk.injEq] at he
    obtain ⟨e1, e2, e3⟩ := he
    have hp := h4.pre.symm.trans h4'.pre
    have hu := List.append_inj_left' hp (by simp [e1, e3])
    have hr := List.append_inj_right' hp (by simp [e1, e3])
    have hz := (List.cons.inj hr).1
    have hY := List.append_inj_left (List.cons.inj hr).2 e1
    have hB : B w = B w' := by
      have a1 := h1.len; have a2 := h1'.len
      rw [← hu] at a2 e2
      have e4 : (B w).length = (B w').length := by omega
      exact (List.suffix_of_suffix_length_le h1.suffix (hu ▸ h1'.suffix) e4.le).eq_of_length e4
    rw [h1.eq, h1'.eq, hu, hz, hY, hB]
  calc _ ≤ ∑ w ∈ Ω, f (key w) * X := sum_le_sum fun w hw => (hK w hw).2
    _ = (∑ k ∈ Ω.image key, f k) * X := by rw [sum_image hinj, sum_mul]
    _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ hX
        apply sum_le_sum_of_subset_of_nonneg
        · intro k hk
          obtain ⟨w, hw, rfl⟩ := mem_image.mp hk
          exact (hK w hw).1
        · intro _ _ _; exact hf _

theorem second_le {n : ℕ} {v' : List α} {x : α} (Ω : Finset (List α))
    (u : List α → List α) (z : List α → α) (Y B Z R : List α → List α)
    (h : ∀ w ∈ Ω, Dec (Fintype.card β) w (u w) (z w) (Y w) (B w) ∧ w.length ≤ n ∧
      Short (Fintype.card β) (u w) (Y w) (B w) ∧
      Second (Fintype.card β) v' x (u w) (z w) (Y w) (B w) (Z w) (R w) ∧ Good (u w)) :
    ∑ w ∈ Ω, cost β n w ≤
      2/125 * W β (n - (v'.length+1) - (suf (Fintype.card β - 1) v').length) := by
  set M := (suf (Fintype.card β - 1) v').length with hM
  let f : ℕ × ℕ × ℕ → ℝ := fun k =>
    if k.2.1 = 0 ∧ k.1 ≤ 1 then lam^4 else lam^(8 + k.2.1 - 2*k.2.2)
  let K := (range 4 ×ˢ range 4 ×ˢ range 4).filter fun x : ℕ × ℕ × ℕ =>
    x.1 + x.2.1 ≤ 3 ∧ x.2.2 ≤ x.2.1
  have hf : ∀ k, 0 ≤ f k := fun k => by
    simp only [f]; split <;> exact pow_nonneg lam_pos.le _
  refine (second_sum Ω u z Y B Z R (fun w hw => ⟨(h w hw).1, (h w hw).2.2.2.1⟩) K f hf
    (W β (n - (v'.length+1) - M)) (by positivity) ?_).trans ?_
  · intro w hw
    obtain ⟨h1, h2, h3, h4, h5⟩ := h w hw
    obtain ⟨-, f1, f2⟩ := h4.facts hq h1 h3 h5
    have a1 := h1.len; have a2 := h4.len; have a3 := h3.2
    constructor
    · simp only [K, mem_filter, mem_product, mem_range]; omega
    · have := W_ratio hq (n - (v'.length+1) - M)
        ((B w).length + (Y w).length - (Z w).length - M) (by omega)
      rw [show n - (v'.length+1) - M - ((B w).length + (Y w).length - (Z w).length - M) =
        n - w.length by omega] at this
      unfold cost
      refine this.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
      simp only [f]
      split
      · exact pow_le_pow_of_le_one lam_pos.le lam_lt.le (by omega)
      · exact pow_le_pow_of_le_one lam_pos.le lam_lt.le (by omega)
  · apply mul_le_mul_of_nonneg_right _ (by positivity)
    simp only [K, f]
    rw [sum_filter]
    simp only [sum_product, sum_range_succ, sum_range_zero]
    norm_num [lam]

/-- When exactly three letters follow `z`, only four charges are possible, all of them small. -/
theorem second_three {n : ℕ} {v' : List α} {x : α} (Ω : Finset (List α))
    (u : List α → List α) (z : List α → α) (Y B Z R : List α → List α)
    (h : ∀ w ∈ Ω, Dec (Fintype.card β) w (u w) (z w) (Y w) (B w) ∧ w.length ≤ n ∧
      Short (Fintype.card β) (u w) (Y w) (B w) ∧
      Second (Fintype.card β) v' x (u w) (z w) (Y w) (B w) (Z w) (R w) ∧ Good (u w))
    (h3 : ∀ w ∈ Ω, (Y w).length + (Z w).length = 3) :
    ∑ w ∈ Ω, cost β n w ≤
      82/10000 * W β (n - (v'.length+1) - ((suf (Fintype.card β - 1) v').length + 1)) := by
  set M := (suf (Fintype.card β - 1) v').length with hM
  let f : ℕ × ℕ × ℕ → ℝ := fun k => lam^(7 + k.2.1 - 2*k.2.2)
  let K := (range 4 ×ˢ range 4 ×ˢ range 4).filter fun x : ℕ × ℕ × ℕ =>
    x.1 + x.2.1 ≤ 3 ∧ x.2.2 ≤ x.2.1 ∧ x.1 + x.2.2 = 3
  have hf : ∀ k, 0 ≤ f k := fun k => pow_nonneg lam_pos.le _
  refine (second_sum Ω u z Y B Z R (fun w hw => ⟨(h w hw).1, (h w hw).2.2.2.1⟩) K f hf
    (W β (n - (v'.length+1) - (M+1))) (by positivity) ?_).trans ?_
  · intro w hw
    obtain ⟨h1, h2, h3', h4, h5⟩ := h w hw
    obtain ⟨-, f1, f2⟩ := h4.facts hq h1 h3' h5
    have a1 := h1.len; have a2 := h4.len; have a3 := h3'.2; have a4 := h3 w hw
    constructor
    · simp only [K, mem_filter, mem_product, mem_range]; omega
    · have := W_ratio hq (n - (v'.length+1) - (M+1))
        ((B w).length + (Y w).length - (Z w).length - (M+1)) (by omega)
      rw [show n - (v'.length+1) - (M+1) - ((B w).length + (Y w).length - (Z w).length - (M+1)) =
        n - w.length by omega] at this
      unfold cost
      refine this.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
      simp only [f]
      exact pow_le_pow_of_le_one lam_pos.le lam_lt.le (by omega)
  · apply mul_le_mul_of_nonneg_right _ (by positivity)
    simp only [K, f]
    rw [sum_filter]
    simp only [sum_product, sum_range_succ, sum_range_zero]
    norm_num [lam]

/-! ### Inequality (1) -/

/-- The condition on the total charge `fee` at the edge `u → u c`, with `j` letters still to come.
`S` is the current suffix with `q - 1` letters and `T` the part after its oldest letter. The cases:
nothing is paid; some charge is received (two shapes of `S`); no charge is received and `S` is
balanced, extendable, or anything else. -/
def FeeOk (β : Type) [Fintype β] [Inhabited β] (u : List α) (j : ℕ) (fee : ℝ) : Prop :=
  let S := suf (Fintype.card β - 1) u
  let T := suf (Fintype.card β - 2) u
  fee ≤ 0 ∨ (S.length ≤ j ∧ fee ≤ 9/50 * W β (j - S.length) ∧
    ((∃ T' z E, S = T' ++ z :: E ∧ z ∉ T' ∧ E.length ≤ 3 ∧ ∀ x y, E ≠ [x, y, x]) ∨
     (S.length + 1 ≤ j ∧ fee ≤ 113/200 * W β (j - (S.length + 1)) ∧
        ∃ T' z x y, S = T' ++ z :: [x, y, x] ∧ z ∉ T') ∨
     (S.length + 1 ≤ j ∧ fee ≤ 557/1000 * W β (j - (S.length + 1)) ∧ S.length ≤ 2 * T.length) ∨
     (S.length + 2 ≤ j ∧ fee ≤ 7/10 * W β (j - (S.length + 2)) ∧ ∃ y ∈ S, Good (S ++ [y])) ∨
     (S.length + 4 ≤ j ∧ fee ≤ 3/4 * W β (j - (S.length + 4)))))

theorem fee_ok {u : List α} {o : α} {G : List α} (hu : Good u) (j : ℕ) (fee : ℝ)
    (h1 : suf (Fintype.card β) u = G ++ o :: suf (Fintype.card β - 1) u)
    (h2 : o ∉ suf (Fintype.card β - 1) u)
    (h3 : (suf (Fintype.card β - 1) u).toFinset.card = Fintype.card β - 1)
    (e : α → β) (he : ∀ a ∈ suf (Fintype.card β) u, ∀ b ∈ suf (Fintype.card β) u, e a = e b → a = b)
    (hfee : FeeOk β u j fee) (y : β) :
    (F ((suf (Fintype.card β) u).map e ++ [y]) j : ℝ) + fee ≤
      F ((suf (Fintype.card β - 1) u).map e ++ [e o]) j := by
  set q := Fintype.card β with hqdef
  set S := suf (q-1) u with hS
  have hsub : ∀ a ∈ o :: S, a ∈ suf q u := fun a ha => by rw [h1]; exact List.mem_append_right _ ha
  have hGS : Good S := by
    obtain ⟨t, ht⟩ := suf_suffix (q-1) u
    rw [← ht] at hu; exact hu.right
  have hG' : Good (S.map e) := (good_map (fun a ha b hb => he a (hsub a (by simp [ha]))
    b (hsub b (by simp [hb])))).mpr hGS
  have ho' : e o ∉ S.map e := by
    intro h
    obtain ⟨a, ha, hae⟩ := List.mem_map.mp h
    have := he a (hsub a (by simp [ha])) o (hsub o (by simp)) hae
    exact h2 (this ▸ ha)
  have hLS : (S.map e).length = S.length := List.length_map _
  have hL4 : 4 ≤ S.length := by have := List.toFinset_card_le S; omega
  have hinS : ∀ a ∈ S, ∀ b ∈ S, e a = e b → a = b := fun a ha b hb =>
    he a (hsub a (by simp [ha])) b (hsub b (by simp [hb]))
  have hmem : ∀ (l : List α), (∀ a ∈ l, a ∈ S) → ∀ a ∈ S, a ∉ l → e a ∉ l.map e := by
    intro l hl a ha hal h
    obtain ⟨b, hb, hbe⟩ := List.mem_map.mp h
    exact hal (hinS b (hl b hb) a ha hbe ▸ hb)
  unfold FeeOk at hfee
  simp only [← hqdef, ← hS] at hfee
  by_cases hy : y = e o
  · subst hy
    have hle : (F ((suf q u).map e ++ [e o]) j : ℝ) ≤ F (e o :: S.map e ++ [e o]) j := by
      rw [h1]
      have := F_append (G.map e) (e o :: S.map e ++ [e o]) j
      simp only [List.map_append, List.map_cons]
      exact_mod_cast (by simpa using this)
    have hbase : (F (e o :: S.map e ++ [e o]) j : ℝ) ≤ F (S.map e ++ [e o]) j := by
      have := F_append [e o] (S.map e ++ [e o]) j
      exact_mod_cast (by simpa using this)
    have hW : ∀ i, (0:ℝ) ≤ W β i := fun i => by positivity
    rcases hfee with h | ⟨a1, a2, h⟩
    · linarith
    rcases h with ⟨T, z, E, a3, a4, a5, a6⟩ | ⟨b1, b2, T, z, x, y, a3, a4⟩ | ⟨b1, b2, b3⟩ |
      ⟨b1, b2, y, b3, b4⟩ | ⟨b1, b2⟩
    · have c1 : S.map e = T.map e ++ e z :: E.map e := by rw [a3]; simp
      have c2 : e z ∉ T.map e := hmem T (fun a ha => by rw [a3]; simp [ha]) z (by rw [a3]; simp) a4
      have c3 : ∀ x y, E.map e ≠ [x, y, x] := by
        intro x y h
        match E, h with
        | [a, b, c], h =>
          simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at h
          have : a = c := hinS a (by rw [a3]; simp) c (by rw [a3]; simp) (h.1.trans h.2.2.symm)
          exact a6 a b (by rw [this])
      have := gap_tail hq (T := T.map e) (E := E.map e) (z := e z) (o := e o) (by rwa [← c1])
        (by rwa [← c1]) c2 (by simpa using a5) c3 j (by rw [← c1, hLS]; exact a1)
      rw [← c1, hLS] at this
      have := hW (j - S.length)
      linarith
    · have c1 : S.map e = T.map e ++ e z :: [e x, e y, e x] := by rw [a3]; simp
      have c2 : e z ∉ T.map e := hmem T (fun a ha => by rw [a3]; simp [ha]) z (by rw [a3]; simp) a4
      obtain ⟨a, c3, c4, c5⟩ : ∃ a ∈ T, a ≠ x ∧ a ≠ y := by
        by_contra hn
        push Not at hn
        have : S.toFinset ⊆ {z, x, y} := by
          intro b hb
          rw [List.mem_toFinset, a3] at hb
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hb
          simp only [mem_insert, mem_singleton]
          rcases hb with hb | hb
          · by_cases hbx : b = x
            · exact Or.inr (Or.inl hbx)
            · exact Or.inr (Or.inr (hn b hb hbx))
          · tauto
        have := (card_le_card this).trans card_le_three
        omega
      have ne : ∀ b, b ∈ S → a ≠ b → e a ≠ e b := fun b hb hab h =>
        hab (hinS a (by rw [a3]; simp [c3]) b hb h)
      have := gap_xyx hq (T := T.map e) (z := e z) (o := e o) (x := e x) (y := e y) (a := e a)
        (by rwa [← c1]) (by rwa [← c1]) c2 (List.mem_map_of_mem c3)
        (ne x (by rw [a3]; simp) c4) (ne y (by rw [a3]; simp) c5) j
        (by rw [← c1, hLS]; exact b1)
      rw [← c1, hLS] at this
      linarith
    · obtain ⟨D, b, m1, m2, m3⟩ := suf_split (m := q-2) (u := S) (by omega)
      have hss : suf (q-2) S = suf (q-2) u := suf_suf (by omega) u
      rw [hss] at m1 m2 m3
      have c1 : S.map e = D.map e ++ e b :: (suf (q-2) u).map e := by
        conv_lhs => rw [m1]
        simp
      have c2 : e b ∉ (suf (q-2) u).map e :=
        hmem _ (fun a ha => by rw [m1]; simp [ha]) b (by rw [m1]; simp) m2
      have c3 := congrArg List.length m1
      simp only [List.length_append, List.length_cons] at c3
      have c4 := List.toFinset_card_le (suf (q-2) u)
      have := gap_left hq (D := D.map e) (S₂ := (suf (q-2) u).map e) (b := e b) (o := e o)
        (by rwa [← c1]) (by rwa [← c1]) c2 (by simp; omega) (by simp; omega) j
        (by rw [← c1, hLS]; exact b1)
      rw [← c1, hLS] at this
      linarith
    · have c1 : Good (S.map e ++ [e y]) := by
        have : S.map e ++ [e y] = (S ++ [y]).map e := by simp
        rw [this, good_map]
        · exact b4
        · have h : ∀ a ∈ S ++ [y], a ∈ S := by
            intro a ha
            rcases List.mem_append.mp ha with h | h
            · exact h
            · rw [List.mem_singleton.mp h]; exact b3
          exact fun a ha b hb => hinS a (h a ha) b (h b hb)
      have := gap_mid hq hG' ho' (List.mem_map_of_mem b3) c1 (by omega) j (by omega)
      rw [hLS] at this
      have := hW (j - (S.length + 2))
      linarith
    · have := gap_beta hq hG' ho' (by omega) j (by omega)
      rw [hLS] at this
      have := hW (j - (S.length+4))
      linarith
  · have hyS : y ∈ S.map e := by
      have h4 : (insert (e o) (S.map e).toFinset).card = q := by
        rw [card_insert_of_notMem (by simpa using ho')]
        have : (S.map e).toFinset = S.toFinset.image e := by ext a; simp
        rw [this, card_image_of_injOn]
        · omega
        · intro a ha b hb
          exact he a (hsub a (by simp at ha; simp [ha])) b (hsub b (by simp at hb; simp [hb]))
      have h5 := (card_eq_iff_eq_univ _).mp h4
      have := h5 ▸ mem_univ y
      rcases mem_insert.mp this with h | h
      · exact absurd h hy
      · simpa using h
    have hle : (F ((suf q u).map e ++ [y]) j : ℝ) ≤ F (S.map e ++ [y]) j := by
      rw [h1]
      have := F_append (G.map e ++ [e o]) (S.map e ++ [y]) j
      simp only [List.map_append, List.map_cons]
      exact_mod_cast (by simpa using this)
    obtain ⟨g1, g2⟩ := gap_ne hq hG' ho' hyS j
    rw [hLS] at g2
    rcases hfee with h | ⟨a1, a2, _⟩
    · linarith
    · have := g2 _ le_rfl a1
      linarith

end Large

end LargeLists
