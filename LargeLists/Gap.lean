module

public import LargeLists.Growth

@[expose] public section

/-!
# Gaps: how much better a new letter is than an old one

`S` is a square-free word that does not contain `o`. After renaming, `F (S ++ [o])` counts
continuations after a fresh letter, and `F (S ++ [y])` or `F (o :: S ++ [o])` those after an old one.
-/

namespace LargeLists

open Finset
open scoped Classical

/-! ## Word lemmas -/

section Words
variable {α : Type}

theorem get_ne {S : List α} {o : α} (h : o ∉ S) (i : ℕ) : S[i]? ≠ some o :=
  fun hi => h (List.mem_of_getElem? hi)

theorem mid_mid (S R : List α) (o : α) : (S ++ o :: R)[S.length]? = some o := by simp

theorem mid_right (S R : List α) (o : α) (i : ℕ) :
    (S ++ o :: R)[S.length + 1 + i]? = R[i]? := by
  rw [List.getElem?_append_right (by omega), show S.length + 1 + i - S.length = i + 1 by omega]
  simp

theorem mid_left {S R : List α} {i : ℕ} (hi : i < S.length) : (S ++ R)[i]? = S[i]? :=
  List.getElem?_append_left hi

theorem good_insert {S R : List α} {o : α} (hS : Good S) (hR : Good R) (h1 : o ∉ S) (h2 : o ∉ R) :
    Good (S ++ o :: R) := by
  rw [good_iff]
  rintro s p ⟨hp, hl, he⟩
  simp only [List.length_append, List.length_cons] at hl
  by_cases c1 : s + 2*p ≤ S.length
  · apply (good_iff _).mp hS s p
    refine ⟨hp, c1, fun i hi => ?_⟩
    have := he i hi
    rwa [mid_left (by omega), mid_left (by omega)] at this
  by_cases c2 : S.length < s
  · apply (good_iff _).mp hR (s - S.length - 1) p
    refine ⟨hp, by omega, fun i hi => ?_⟩
    have := he i hi
    rw [show s + i = S.length + 1 + (s - S.length - 1 + i) by omega,
      show s + p + i = S.length + 1 + (s - S.length - 1 + p + i) by omega,
      mid_right, mid_right] at this
    exact this
  by_cases c3 : S.length < s + p
  · have := he (S.length - s) (by omega)
    rw [show s + (S.length - s) = S.length by omega,
      show s + p + (S.length - s) = S.length + 1 + (p - 1) by omega, mid_mid, mid_right] at this
    exact get_ne h2 _ this.symm
  · have := he (S.length - s - p) (by omega)
    rw [show s + p + (S.length - s - p) = S.length by omega, mid_mid, mid_left (by omega)] at this
    exact get_ne h1 _ this

theorem good_snoc {w : List α} {c : α} (hw : Good w)
    (h : ∀ P, 1 ≤ P → 2*P ≤ w.length + 1 →
      (∀ i < P, (w ++ [c])[w.length - i]? = (w ++ [c])[w.length - i - P]?) → False) :
    Good (w ++ [c]) := by
  rw [good_iff]
  rintro s p ⟨hp, hl, he⟩
  simp only [List.length_append, List.length_singleton] at hl
  by_cases c1 : s + 2*p ≤ w.length
  · apply (good_iff _).mp hw s p
    refine ⟨hp, c1, fun i hi => ?_⟩
    have := he i hi
    rwa [mid_left (by omega), mid_left (by omega)] at this
  · apply h p hp (by omega)
    intro i hi
    have := he (p - 1 - i) (by omega)
    rw [show w.length - i = s + p + (p - 1 - i) by omega, ← this]
    congr 1; omega

theorem good_adj {w : List α} (hw : Good w) {i : ℕ} (hi : i + 1 < w.length) : w[i]? ≠ w[i+1]? := by
  intro h
  apply (good_iff _).mp hw i 1
  refine ⟨by omega, by omega, fun j hj => ?_⟩
  obtain rfl : j = 0 := by omega
  exact h

end Words

/-! ## Lower bounds for the counts after particular words -/

/-- Distinct exponents, all at least `e`. -/
theorem inj_sum (s : Finset ℕ) (f : ℕ → ℕ) (e : ℕ) (hf : ∀ a ∈ s, ∀ b ∈ s, f a = f b → a = b)
    (he : ∀ a ∈ s, e ≤ f a) : ∑ a ∈ s, lam^(f a) ≤ lam^e/(1-lam) := by
  have h1 : ∀ a ∈ s, lam^(f a) = lam^e * lam^(f a - e) := by
    intro a ha; rw [← pow_add]; congr 1; have := he a ha; omega
  rw [sum_congr rfl h1, ← mul_sum, div_eq_mul_one_div]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg lam_pos.le _)
  rw [← sum_image (s := s) (g := fun a => f a - e) (f := fun i => lam^i)]
  · exact geom_le lam_pos.le lam_lt _
  · intro a ha b hb h
    have h1 := he a ha
    have h2 := he b hb
    simp only at h
    exact hf a ha b hb (by omega)

variable {β : Type} [Fintype β] [Inhabited β]

section Large
variable (hq : 5 ≤ Fintype.card β)
include hq

theorem F_lower' {h : List β} (hh : h ≠ []) (hg : Good h) (M : Finset ℕ) (l : ℕ → ℕ)
    (hM : ∀ P d, 1 ≤ d → d < P → P + d ≤ h.length →
      (∀ i < d, h[h.length-1-i]? = h[h.length-1-i-P]?) → P ∈ M ∧ l P ≤ P - d)
    (K : ℝ) (hK : ∑ P ∈ M, wt (l P) ≤ K) (k : ℕ) :
    (1 - lam^2*geo - K) * W β k ≤ F h k := by
  have h1 := F_lower hq h hh hg k M l hM
  have h2 := central_le (β := β) hq 2 0 k (by omega) (by omega)
  rw [Nat.sub_zero, Nat.sub_zero] at h2
  have h3 : ∑ P ∈ M.filter (fun P => l P ≤ k), wt (l P) * (W β k : ℝ) ≤ K * W β k := by
    rw [← sum_mul]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => wt_nonneg _).trans hK
  linarith

theorem F_So {S : List β} {o : β} (hS : Good S) (ho : o ∉ S) (k : ℕ) :
    21/25 * (W β k : ℝ) ≤ F (S ++ [o]) k := by
  have hg : Good (S ++ [o]) := good_insert hS (by simpa using (good_single o).left (w := []))
    ho (by simp)
  have := F_lower' hq (by simp) hg ∅ (fun _ => 0) (by
    intro P d h1 h2 h3 h4
    exfalso
    have := h4 0 (by omega)
    simp only [List.length_append, List.length_singleton] at this h3
    rw [show S.length + 1 - 1 - 0 = S.length by omega, mid_mid, mid_left (by omega)] at this
    exact get_ne ho _ this.symm) 0 (by simp) k
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (by positivity)) this
  norm_num [lam, geo, rho]

/-- Lemma 2: after `S o R y`, where `S = B y R`. -/
theorem F_SoRy {B R : List β} {y o : β} (hS : Good (B ++ y :: R)) (hy : y ∉ R) (hR : R ≠ [])
    (ho : o ∉ B ++ y :: R) (k : ℕ) :
    369/500 * (W β k : ℝ) ≤ F ((B ++ y :: R) ++ o :: (R ++ [y])) k := by
  set S := B ++ y :: R with hSdef
  have hL : S.length = B.length + 1 + R.length := by simp [hSdef]; omega
  have hR0 := List.length_pos_iff.mpr hR
  have hyo : y ≠ o := by rintro rfl; exact ho (by simp [hSdef])
  have hoR : o ∉ R := fun h => ho (by simp [hSdef, h])
  have hRg : Good R := by
    have : S = (B ++ [y]) ++ R := by simp [hSdef]
    rw [this] at hS; exact hS.right
  have hoRy : o ∉ R ++ [y] := by simp [hoR, hyo.symm]
  have hg : Good (S ++ o :: (R ++ [y])) :=
    good_insert hS (good_insert hRg (by simpa using (good_single o).left (w := [])) hy (by simp)) ho hoRy
  have hlen : (S ++ o :: (R ++ [y])).length = S.length + 2 + R.length := by simp; omega
  have hlast : (S ++ o :: (R ++ [y]))[S.length + 1 + R.length]? = some y := by
    rw [mid_right, mid_mid]
  have hSy : ∀ j, S[j]? = some y → j ≤ B.length := by
    intro j hj
    by_contra hc
    rw [hSdef, show j = B.length + 1 + (j - B.length - 1) by omega, mid_right] at hj
    exact get_ne hy _ hj
  have key : ∀ P d, 1 ≤ d → d < P → P + d ≤ (S ++ o :: (R ++ [y])).length →
      (∀ i < d, (S ++ o :: (R ++ [y]))[(S ++ o :: (R ++ [y])).length-1-i]? =
        (S ++ o :: (R ++ [y]))[(S ++ o :: (R ++ [y])).length-1-i-P]?) →
      2*(R.length+1) ≤ P ∧ d ≤ R.length + 1 := by
    intro P d h1 h2 h3 h4
    rw [hlen] at h3 h4
    constructor
    · have := h4 0 (by omega)
      rw [show S.length + 2 + R.length - 1 - 0 = S.length + 1 + R.length by omega, hlast] at this
      by_contra hc
      rcases Nat.lt_trichotomy (S.length + 1 + R.length - P) S.length with h | h | h
      · rw [mid_left h] at this
        have := hSy _ this.symm
        omega
      · rw [h, mid_mid] at this
        exact hyo (Option.some.inj this)
      · rw [show S.length + 1 + R.length - P = S.length + 1 + (R.length - P) by omega,
          mid_right, mid_left (by omega)] at this
        exact get_ne hy _ this.symm
    · by_contra hc
      have := h4 (R.length + 1) (by omega)
      rw [show S.length + 2 + R.length - 1 - (R.length + 1) = S.length by omega, mid_mid,
        mid_left (by omega)] at this
      exact get_ne ho _ this.symm
  have := F_lower' hq (by simp) hg
    ((range (S.length + 2 + R.length)).filter fun P => 2*(R.length+1) ≤ P)
    (fun P => P - (R.length+1)) (by
      intro P d h1 h2 h3 h4
      obtain ⟨h5, h6⟩ := key P d h1 h2 h3 h4
      rw [hlen] at h3
      exact ⟨mem_filter.mpr ⟨mem_range.mpr (by omega), h5⟩, by omega⟩) (lam^2/(1-lam)) (by
      refine (sum_le_sum fun P _ => wt_le_pow _).trans ?_
      apply inj_sum
      · intro a ha b hb h
        have := (mem_filter.mp ha).2
        have := (mem_filter.mp hb).2
        omega
      · intro a ha
        have := (mem_filter.mp ha).2
        omega) k
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (by positivity)) this
  norm_num [lam, geo, rho]

/-- Lemma 3 (β): after `S o x o S o x`. -/
theorem F_beta {S : List β} {o x : β} (hS : Good S) (ho : o ∉ S) (hL : 4 ≤ S.length)
    (hxo : x ≠ o) (hx0 : S[0]? ≠ some x) (hx1 : S[S.length-1]? ≠ some x) (k : ℕ) :
    12/25 * (W β k : ℝ) ≤ F (S ++ o :: x :: o :: (S ++ [o, x])) k := by
  set h := S ++ o :: x :: o :: (S ++ [o, x]) with hh
  set L := S.length with hLdef
  have hlen : h.length = 2*L+5 := by simp [hh]; omega
  have g0 : ∀ j, j < L → h[j]? = S[j]? := fun j hj => mid_left hj
  have g1 : h[L]? = some o := mid_mid _ _ _
  have g2 : h[L+1]? = some x := mid_right S (x :: o :: (S ++ [o,x])) o 0
  have g3 : h[L+2]? = some o := by have := mid_right S (x :: o :: (S ++ [o,x])) o 1; simpa using this
  have gr : ∀ j, h[L+3+j]? = (S ++ [o,x])[j]? := by
    intro j
    have := mid_right S (x :: o :: (S ++ [o,x])) o (j+2)
    rw [show S.length + 1 + (j+2) = L+3+j by omega] at this
    simpa using this
  have g4 : ∀ j, j < L → h[L+3+j]? = S[j]? := fun j hj => by rw [gr, mid_left hj]
  have g5 : h[2*L+3]? = some o := by
    rw [show 2*L+3 = L+3+L by omega, gr]; exact mid_mid S [x] o
  have g6 : h[2*L+4]? = some x := by
    rw [show 2*L+4 = L+3+(L+1) by omega, gr]
    exact mid_right S [x] o 0
  have hox : ∀ j, h[j]? = some o → j = L ∨ j = L+2 ∨ j = 2*L+3 := by
    intro j hj
    by_contra hc
    push Not at hc
    obtain ⟨c1, c2, c3⟩ := hc
    rcases Nat.lt_or_ge j L with h1 | h1
    · rw [g0 j h1] at hj; exact get_ne ho _ hj
    rcases Nat.lt_or_ge j (L+2) with h2 | h2
    · rw [show j = L+1 by omega, g2] at hj; exact hxo (Option.some.inj hj)
    rcases Nat.lt_or_ge j (2*L+3) with h3 | h3
    · rw [show j = L+3+(j-(L+3)) by omega, g4 _ (by omega)] at hj; exact get_ne ho _ hj
    rcases Nat.lt_or_ge j (2*L+5) with h4 | h4
    · rw [show j = 2*L+4 by omega, g6] at hj; exact hxo (Option.some.inj hj)
    · rw [List.getElem?_eq_none (by omega)] at hj; simp at hj
  have hg : Good h := by
    rw [good_iff]
    rintro s p ⟨hp, hl, he⟩
    rw [hlen] at hl
    by_cases c1 : s + 2*p ≤ L
    · apply (good_iff _).mp hS s p
      refine ⟨hp, c1, fun i hi => ?_⟩
      have := he i hi
      rwa [g0 _ (by omega), g0 _ (by omega)] at this
    by_cases c2 : s ≤ L
    · by_cases c3 : L < s + p
      · have := he (L-s) (by omega)
        rw [show s + (L-s) = L by omega, show s + p + (L-s) = L + p by omega, g1] at this
        have := hox _ this.symm
        obtain rfl : p = 2 := by omega
        rcases Nat.lt_or_ge s L with c4 | c4
        · have := he 0 (by omega)
          rw [show s + 0 = L - 1 by omega, show s + 2 + 0 = L+1 by omega, g2, g0 _ (by omega)] at this
          exact hx1 this
        · have := he 1 (by omega)
          rw [show s + 1 = L + 1 by omega, show s + 2 + 1 = L+3+0 by omega, g2, g4 _ (by omega)] at this
          exact hx0 this.symm
      · have := he (L-s-p) (by omega)
        rw [show s + p + (L-s-p) = L by omega, g1] at this
        have := hox _ this
        omega
    by_cases c5 : s ≤ L+2
    · by_cases c3 : L+2 < s + p
      · have := he (L+2-s) (by omega)
        rw [show s + (L+2-s) = L+2 by omega, g3] at this
        have := hox _ this.symm
        omega
      · have := he (L+2-s-p) (by omega)
        rw [show s + p + (L+2-s-p) = L+2 by omega, g3] at this
        have := hox _ this
        omega
    by_cases c6 : s + 2*p ≤ 2*L+3
    · apply (good_iff _).mp hS (s-(L+3)) p
      refine ⟨hp, by omega, fun i hi => ?_⟩
      have := he i hi
      rw [show s + i = L+3+(s-(L+3)+i) by omega, show s + p + i = L+3+(s-(L+3)+p+i) by omega,
        g4 _ (by omega), g4 _ (by omega)] at this
      exact this
    · by_cases c3 : 2*L+3 < s + p
      · have := he 0 (by omega)
        rw [show s + 0 = 2*L+3 by omega, show s + p + 0 = 2*L+4 by omega, g5, g6] at this
        exact hxo (Option.some.inj this).symm
      · have := he (2*L+3-s-p) (by omega)
        rw [show s + p + (2*L+3-s-p) = 2*L+3 by omega, g5] at this
        have := hox _ this
        omega
  have := F_lower' hq (by simp [hh]) hg ((range (2*L+5)).filter fun P => 3 ≤ P)
    (fun P => if P = L+3 then 1 else P-1) (by
      intro P d h1 h2 h3 h4
      rw [hlen] at h3 h4
      have a0 := h4 0 (by omega)
      rw [show 2*L+5-1-0 = 2*L+4 by omega, g6] at a0
      have hP3 : 3 ≤ P := by
        by_contra hc
        obtain rfl : P = 2 := by omega
        rw [show 2*L+4-2 = L+3+(L-1) by omega, g4 _ (by omega)] at a0
        exact hx1 a0.symm
      refine ⟨mem_filter.mpr ⟨mem_range.mpr (by omega), hP3⟩, ?_⟩
      by_cases hd : d = 1
      · split <;> omega
      · have a1 := h4 1 (by omega)
        rw [show 2*L+5-1-1 = 2*L+3 by omega, g5] at a1
        have := hox _ a1.symm
        have hP : P = L+3 := by
          by_contra hne
          obtain rfl : P = L+1 := by omega
          rw [show 2*L+4-(L+1) = L+3+0 by omega, g4 _ (by omega)] at a0
          exact hx0 a0.symm
        rw [ite_eq_left hP]; omega) (1/4 + lam^2/(1-lam)) (by
      calc _ ≤ ∑ P ∈ (range (2*L+5)).filter (fun P => 3 ≤ P),
              ((if P = L+3 then 1/4 else 0) + lam^(P-1)) := by
            apply sum_le_sum
            intro P _
            have := pow_nonneg lam_pos.le (P-1)
            split
            · have := wt_le_quarter le_rfl; linarith
            · rw [zero_add]; exact wt_le_pow _
        _ ≤ _ := by
            rw [sum_add_distrib]
            apply add_le_add
            · rw [sum_ite_eq']; split
              · exact le_rfl
              · norm_num
            · apply inj_sum
              · intro a ha b hb h
                have := (mem_filter.mp ha).2
                have := (mem_filter.mp hb).2
                omega
              · intro a ha
                have := (mem_filter.mp ha).2
                omega) k
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (by positivity)) this
  norm_num [lam, geo, rho]

/-- After `S o S`, when `S = T z E` with `z ∉ T`, `|E| ≤ 3` and `E ≠ x y x`. -/
theorem F_tail {T E : List β} {o z : β} (hS : Good (T ++ z :: E)) (ho : o ∉ T ++ z :: E)
    (hz : z ∉ T) (hE : E.length ≤ 3) (hx : ∀ x y, E ≠ [x, y, x]) (k : ℕ) :
    23/100 * (W β k : ℝ) ≤ F ((T ++ z :: E) ++ o :: (T ++ z :: E)) k := by
  set S := T ++ z :: E with hSdef
  set L := S.length with hLdef
  set h := S ++ o :: S with hh
  have hLT : L = T.length + 1 + E.length := by simp [hLdef, hSdef]; omega
  have hlen : h.length = 2*L+1 := by simp [hh]; omega
  have g0 : ∀ j, j < L → h[j]? = S[j]? := fun j hj => mid_left hj
  have g1 : h[L]? = some o := mid_mid _ _ _
  have g2 : ∀ j, h[L+1+j]? = S[j]? := fun j => mid_right _ _ _ _
  have hzT : S[T.length]? = some z := mid_mid _ _ _
  have hzS : ∀ j, S[j]? = some z → T.length ≤ j := by
    intro j hj
    by_contra hc
    rw [hSdef, mid_left (by omega)] at hj
    exact get_ne hz _ hj
  have hoz : o ≠ z := by rintro rfl; exact ho (by simp [hSdef])
  have hg : Good h := good_insert hS hS ho ho
  -- a repeat that contains the first `z` of the tail has period `L + 1`
  have key : ∀ P d, E.length + 1 ≤ d → d < P → P + d ≤ 2*L+1 →
      (∀ i < d, h[2*L+1-1-i]? = h[2*L+1-1-i-P]?) → P = L+1 := by
    intro P d h1 h2 h3 h4
    have a := h4 E.length (by omega)
    rw [show 2*L+1-1-E.length = L+1+T.length by omega, g2, hzT] at a
    rcases Nat.lt_trichotomy (L+1+T.length-P) L with c | c | c
    · rw [g0 _ c] at a
      have b := hzS _ a.symm
      by_contra hne
      have a1 := h4 (L - P) (by omega)
      rw [show 2*L+1-1-(L-P)-P = L by omega, g1,
        show 2*L+1-1-(L-P) = L+1+(P-1) by omega, g2] at a1
      exact get_ne ho _ a1
    · rw [c, g1] at a
      exact absurd (Option.some.inj a).symm hoz
    · rw [show L+1+T.length-P = L+1+(T.length-P) by omega, g2] at a
      have := hzS _ a.symm
      omega
  have hP2 : E.length = 3 → h[2*L]? = h[2*L-2]? → False := by
    intro h3 h4
    obtain ⟨x, y, g, rfl⟩ : ∃ x y g, E = [x, y, g] := by
      match E, h3 with
      | [x, y, g], _ => exact ⟨x, y, g, rfl⟩
    simp only [List.length_cons, List.length_nil] at hLT
    rw [show 2*L = L+1+(T.length+1+2) by omega, show L+1+(T.length+1+2)-2 = L+1+(T.length+1+0) by omega,
      g2, g2, hSdef, mid_right, mid_right] at h4
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at h4
    exact hx x y (by rw [h4])
  let M := (range (2*L+1)).filter fun P => 2 ≤ P ∧ h[2*L]? = h[2*L-P]?
  have hM : ∀ P, P ∈ M ↔ P < 2*L+1 ∧ 2 ≤ P ∧ h[2*L]? = h[2*L-P]? := fun P => by
    simp only [M, mem_filter, mem_range]
  -- at most one short period other than `L + 1`
  have hsmall : ∑ P ∈ M, (if P ≤ E.length + 1 then (1/4 : ℝ) else 0) ≤ 1/4 := by
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    have : (M.filter fun P => P ≤ E.length + 1).card ≤ 1 := by
      rw [card_le_one]
      intro a ha b hb
      obtain ⟨a1, a2⟩ := mem_filter.mp ha
      obtain ⟨b1, b2⟩ := mem_filter.mp hb
      obtain ⟨a3, a4, a5⟩ := (hM a).mp a1
      obtain ⟨b3, b4, b5⟩ := (hM b).mp b1
      have adj : ∀ c, c + 1 ≤ 2*L → h[2*L]? = h[2*L-c]? → h[2*L]? = h[2*L-(c+1)]? → False := by
        intro c c1 c2 c3
        apply good_adj hg (i := 2*L-(c+1)) (by omega)
        rw [← c3, c2]; congr 1; omega
      have n2a : E.length = 3 → a ≠ 2 := fun h3 h => hP2 h3 (h ▸ a5)
      have n2b : E.length = 3 → b ≠ 2 := fun h3 h => hP2 h3 (h ▸ b5)
      by_contra hne
      have : b = a + 1 ∨ a = b + 1 := by omega
      rcases this with rfl | rfl
      · exact adj a (by omega) a5 b5
      · exact adj b (by omega) b5 a5
    have h1 : ((M.filter fun P => P ≤ E.length + 1).card : ℝ) ≤ 1 := by exact_mod_cast this
    linarith
  have := F_lower' hq (by simp [hh]) hg M
    (fun P => if P = L+1 ∨ P ≤ E.length + 1 then 1 else P - E.length) (by
      intro P d h1 h2 h3 h4
      rw [hlen] at h3 h4
      refine ⟨(hM P).mpr ⟨by omega, by omega, by simpa using h4 0 (by omega)⟩, ?_⟩
      by_cases hd : d ≤ E.length
      · split <;> omega
      · rw [ite_eq_left (Or.inl (key P d (by omega) h2 h3 h4))]; omega) (1/4 + 1/4 + lam^2/(1-lam)) (by
      calc _ ≤ ∑ P ∈ M, ((if P = L+1 then (1/4 : ℝ) else 0) + (if P ≤ E.length + 1 then 1/4 else 0)
                + (if E.length + 2 ≤ P then lam^(P-E.length) else 0)) := by
            apply sum_le_sum
            intro P _
            have := pow_nonneg lam_pos.le (P-E.length)
            have hw := wt_le_quarter (l := 1) le_rfl
            by_cases c1 : P = L+1
            · have a3 : (0:ℝ) ≤ if E.length + 2 ≤ P then lam^(P-E.length) else 0 := by split <;> linarith
              have a2 : (0:ℝ) ≤ if P ≤ E.length + 1 then 1/4 else 0 := by split <;> norm_num
              rw [ite_eq_left (Or.inl c1), ite_eq_left c1]
              linarith
            by_cases c2 : P ≤ E.length + 1
            · rw [ite_eq_left (Or.inr c2), ite_eq_right c1, ite_eq_left c2, ite_eq_right (by omega)]
              linarith
            · rw [ite_eq_right (by omega), ite_eq_right c1, ite_eq_right c2, ite_eq_left (by omega)]
              have := wt_le_pow (P-E.length)
              linarith
        _ ≤ _ := by
            rw [sum_add_distrib, sum_add_distrib]
            refine add_le_add (add_le_add ?_ hsmall) ?_
            · rw [sum_ite_eq']; split
              · exact le_rfl
              · norm_num
            · rw [← sum_filter]
              apply inj_sum
              · intro a ha b hb h
                have := (mem_filter.mp ha).2
                have := (mem_filter.mp hb).2
                omega
              · intro a ha
                have := (mem_filter.mp ha).2
                omega) k
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (by positivity)) this
  norm_num [lam, geo, rho]

/-- After `S o S a`, when `S = T z x y x` and `a` is a letter of `T` other than `x`, `y`. -/
theorem F_xyx {T : List β} {o z x y a : β} (hS : Good (T ++ z :: [x, y, x]))
    (ho : o ∉ T ++ z :: [x, y, x]) (hz : z ∉ T) (haT : a ∈ T) (hax : a ≠ x) (hay : a ≠ y) (k : ℕ) :
    113/200 * (W β k : ℝ) ≤ F (((T ++ z :: [x, y, x]) ++ o :: (T ++ z :: [x, y, x])) ++ [a]) k := by
  set S := T ++ z :: [x, y, x] with hSdef
  set L := S.length with hLdef
  set w := S ++ o :: S with hw
  have hLT : L = T.length + 4 := by simp [hLdef, hSdef]
  have hwl : w.length = 2*L+1 := by simp [hw]; omega
  set h := w ++ [a] with hh
  have hlen : h.length = 2*L+2 := by simp [hh, hwl]
  have haz : a ≠ z := by rintro rfl; exact hz haT
  have g0 : ∀ j, j < L → h[j]? = S[j]? := fun j hj => by
    rw [hh, mid_left (by omega)]; exact mid_left hj
  have g1 : h[L]? = some o := by rw [hh, mid_left (by omega)]; exact mid_mid _ _ _
  have g2 : ∀ j, j < L → h[L+1+j]? = S[j]? := fun j hj => by
    rw [hh, mid_left (by omega)]; exact mid_right _ _ _ _
  have g3 : h[2*L+1]? = some a := by rw [hh, ← hwl]; exact mid_mid _ _ _
  have hao : a ≠ o := by rintro rfl; exact ho (by simp [hSdef, haT])
  have hoz : o ≠ z := by rintro rfl; exact ho (by simp [hSdef])
  have hzT : S[T.length]? = some z := mid_mid _ _ _
  have hzS : ∀ j, S[j]? = some z → T.length ≤ j := by
    intro j hj
    by_contra hc
    rw [hSdef, mid_left (by omega)] at hj
    exact get_ne hz _ hj
  have haS : ∀ j, S[j]? = some a → j < T.length := by
    intro j hj
    by_contra hc
    rcases Nat.lt_or_ge T.length j with c | c
    · rw [hSdef, show j = T.length + 1 + (j - T.length - 1) by omega, mid_right] at hj
      have := List.mem_of_getElem? hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at this
      tauto
    · rw [show j = T.length by omega, hzT] at hj
      exact haz (Option.some.inj hj).symm
  -- a repeat never reaches back to the `z` before `x y x`
  have key : ∀ P d, 1 ≤ d → 1 ≤ P → P + d ≤ 2*L+2 →
      (∀ i < d, h[2*L+1-i]? = h[2*L+1-i-P]?) → 5 ≤ P ∧ d ≤ 4 := by
    intro P d h1 h2 h3 h4
    have b := h4 0 (by omega)
    rw [Nat.sub_zero, g3] at b
    have hP5 : 5 ≤ P := by
      by_contra hc
      rw [show 2*L+1-P = L+1+(L-P) by omega, g2 _ (by omega)] at b
      have := haS _ b.symm
      omega
    refine ⟨hP5, ?_⟩
    by_contra hc
    have c := h4 4 (by omega)
    rw [show 2*L+1-4 = L+1+T.length by omega, g2 _ (by omega), hzT] at c
    rcases Nat.lt_trichotomy (L+1+T.length-P) L with e | e | e
    · rw [g0 _ e] at c
      have e1 := hzS _ c.symm
      rcases Nat.lt_or_ge P (L+1) with e2 | e2
      · rw [show 2*L+1-P = L+1+(L-P) by omega] at b
        have e3 := haS _ ((g2 _ (by omega)).symm.trans b.symm)
        have e4 := h4 (L+1-P) (by omega)
        rw [show 2*L+1-(L+1-P)-P = L by omega, g1,
          show 2*L+1-(L+1-P) = L+1+(P-1) by omega, g2 _ (by omega)] at e4
        exact get_ne ho _ e4
      · have : P = L+1 := by omega
        rw [show 2*L+1-P = L by omega, g1] at b
        exact hao (Option.some.inj b)
    · rw [e, g1] at c
      exact hoz (Option.some.inj c).symm
    · rw [show L+1+T.length-P = L+1+(T.length-P) by omega, g2 _ (by omega)] at c
      have := hzS _ c.symm
      omega
  have hg : Good h := by
    apply good_snoc (good_insert hS hS ho ho)
    intro P h1 h2 h3
    rw [← hw, hwl] at h2
    have := key P P h1 h1 (by omega) (by
      intro i hi
      have := h3 i hi
      rwa [← hw, hwl] at this)
    omega
  let M := (range (2*L+2)).filter fun P => 5 ≤ P ∧ h[2*L+1]? = h[2*L+1-P]?
  have hM : ∀ P, P ∈ M ↔ P < 2*L+2 ∧ 5 ≤ P ∧ h[2*L+1]? = h[2*L+1-P]? := fun P => by
    simp only [M, mem_filter, mem_range]
  have h56 : 5 ∈ M → 6 ∉ M := by
    intro h5 h6
    obtain ⟨a1, _, a2⟩ := (hM 5).mp h5
    obtain ⟨b1, _, b2⟩ := (hM 6).mp h6
    apply good_adj hg (i := 2*L+1-6) (by omega)
    rw [← b2, a2]; congr 1; omega
  have hinj : ∀ N : Finset ℕ, (∀ P ∈ N, 5 ≤ P) → ∀ a ∈ N, ∀ b ∈ N, a - 4 = b - 4 → a = b := by
    intro N hN a ha b hb h
    have := hN a ha
    have := hN b hb
    omega
  have := F_lower' hq (by simp [hh]) hg M (fun P => P-4) (by
      intro P d h1 h2 h3 h4
      rw [hlen] at h3 h4
      have h5 := key P d h1 (by omega) h3 (fun i hi => h4 i hi)
      exact ⟨(hM P).mpr ⟨by omega, h5.1, by simpa using h4 0 (by omega)⟩, by omega⟩)
      (1/4 + lam^3/(1-lam)) (by
      by_cases h5 : 5 ∈ M
      · rw [← add_sum_erase _ _ h5]
        apply add_le_add (wt_le_quarter le_rfl)
        refine (sum_le_sum fun P _ => wt_le_pow _).trans ?_
        apply inj_sum
        · exact hinj _ (fun P hP => ((hM P).mp (mem_of_mem_erase hP)).2.1)
        · intro P hP
          have a1 := ne_of_mem_erase hP
          have a2 := mem_of_mem_erase hP
          have a3 := ((hM P).mp a2).2.1
          have : P ≠ 6 := by rintro rfl; exact h56 h5 a2
          omega
      · refine (sum_le_sum fun P _ => wt_le_pow _).trans ?_
        refine (inj_sum M _ 2 (hinj M (fun P hP => ((hM P).mp hP).2.1)) ?_).trans ?_
        · intro P hP
          have a3 := ((hM P).mp hP).2.1
          have : P ≠ 5 := by rintro rfl; exact h5 hP
          omega
        · norm_num [lam]) k
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (by positivity)) this
  norm_num [lam, geo, rho]

/-- After `S o S y o`, when `S y` is square-free. -/
theorem F_mid {S : List β} {o y : β} (hS : Good S) (ho : o ∉ S) (hy : y ∈ S) (hSy : Good (S ++ [y]))
    (hL : 4 ≤ S.length) (k : ℕ) :
    4/5 * (W β k : ℝ) ≤ F ((S ++ o :: (S ++ [y])) ++ [o]) k := by
  set L := S.length with hLdef
  set w := S ++ o :: (S ++ [y]) with hw
  have hwl : w.length = 2*L+2 := by simp [hw]; omega
  set h := w ++ [o] with hh
  have hlen : h.length = 2*L+3 := by simp [hh, hwl]
  have hyo : y ≠ o := by rintro rfl; exact ho hy
  have ho' : o ∉ S ++ [y] := by simp [ho, hyo.symm]
  have g0 : ∀ j, j < L → h[j]? = S[j]? := fun j hj => by
    rw [hh, mid_left (by omega)]; exact mid_left hj
  have g2 : ∀ j, j < L+1 → h[L+1+j]? = (S ++ [y])[j]? := fun j hj => by
    rw [hh, mid_left (by omega)]; exact mid_right _ _ _ _
  have g3 : h[2*L+2]? = some o := by rw [hh, ← hwl]; exact mid_mid _ _ _
  have key : ∀ P d, 1 ≤ d → 1 ≤ P → P + d ≤ 2*L+3 →
      (∀ i < d, h[2*L+2-i]? = h[2*L+2-i-P]?) → P = L+2 ∧ d = 1 := by
    intro P d h1 h2 h3 h4
    have a := h4 0 (by omega)
    rw [Nat.sub_zero, g3] at a
    have hP : P = L+2 := by
      by_contra hne
      rcases Nat.lt_or_ge (2*L+2-P) L with c | c
      · rw [g0 _ c] at a; exact get_ne ho _ a.symm
      · rw [show 2*L+2-P = L+1+(L+1-P) by omega, g2 _ (by omega)] at a
        exact get_ne ho' _ a.symm
    refine ⟨hP, ?_⟩
    by_contra hd
    have b := h4 1 (by omega)
    rw [show 2*L+2-1 = L+1+L by omega, g2 _ (by omega), mid_mid,
      show L+1+L-P = L-1 by omega, g0 _ (by omega)] at b
    apply good_adj hSy (i := L-1) (by simp; omega)
    rw [mid_left (by omega), ← b, show L-1+1 = L by omega, mid_mid]
  have hg : Good h := by
    apply good_snoc (good_insert hS hSy ho ho')
    intro P h1 h2 h3
    rw [← hw, hwl] at h2
    have := key P P h1 h1 (by omega) (by
      intro i hi
      have := h3 i hi
      rwa [← hw, hwl] at this)
    omega
  have := F_lower' hq (by simp [hh]) hg {L+2} (fun P => P-1) (by
      intro P d h1 h2 h3 h4
      rw [hlen] at h3 h4
      have h5 := key P d h1 (by omega) h3 (fun i hi => h4 i hi)
      exact ⟨by rw [mem_singleton]; exact h5.1, by omega⟩) (lam^3) (by
      rw [sum_singleton]
      exact (wt_le_pow _).trans (pow_le_pow_of_le_one lam_pos.le lam_lt.le (by omega))) k
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (by positivity)) this
  norm_num [lam, geo, rho]

/-- After `S o S b`, when `S = D b S₂` with `b ∉ S₂` and `|D| < |S₂|`. -/
theorem F_left {D S₂ : List β} {o b : β} (hS : Good (D ++ b :: S₂)) (ho : o ∉ D ++ b :: S₂)
    (hb : b ∉ S₂) (hD : D.length < S₂.length) (hS2 : 3 ≤ S₂.length) (k : ℕ) :
    557/1000 * (W β k : ℝ) ≤ F (((D ++ b :: S₂) ++ o :: (D ++ b :: S₂)) ++ [b]) k := by
  set S := D ++ b :: S₂ with hSdef
  set L := S.length with hLdef
  set w := S ++ o :: S with hw
  have hLT : L = D.length + 1 + S₂.length := by simp [hLdef, hSdef]; omega
  have hwl : w.length = 2*L+1 := by simp [hw]; omega
  set h := w ++ [b] with hh
  have hlen : h.length = 2*L+2 := by simp [hh, hwl]
  have g0 : ∀ j, j < L → h[j]? = S[j]? := fun j hj => by
    rw [hh, mid_left (by omega)]; exact mid_left hj
  have g1 : h[L]? = some o := by rw [hh, mid_left (by omega)]; exact mid_mid _ _ _
  have g2 : ∀ j, j < L → h[L+1+j]? = S[j]? := fun j hj => by
    rw [hh, mid_left (by omega)]; exact mid_right _ _ _ _
  have g3 : h[2*L+1]? = some b := by rw [hh, ← hwl]; exact mid_mid _ _ _
  have hbS : ∀ j, S[j]? = some b → j ≤ D.length := by
    intro j hj
    by_contra hc
    rw [hSdef, show j = D.length + 1 + (j - D.length - 1) by omega, mid_right] at hj
    exact get_ne hb _ hj
  have hob : o ≠ b := by rintro rfl; exact ho (by simp [hSdef])
  have key : ∀ P d, 1 ≤ d → 1 ≤ P → P + d ≤ 2*L+2 →
      (∀ i < d, h[2*L+1-i]? = h[2*L+1-i-P]?) →
      (P ≤ L → P + d ≤ L+1 ∧ L ≤ P + D.length) ∧ (L < P → d ≤ L+1 ∧ 2*L+1 ≤ P + D.length) := by
    intro P d h1 h2 h3 h4
    have a := h4 0 (by omega)
    rw [Nat.sub_zero, g3] at a
    constructor
    · intro hP
      constructor
      · by_contra hc
        have := h4 (L+1-P) (by omega)
        rw [show 2*L+1-(L+1-P)-P = L by omega, g1,
          show 2*L+1-(L+1-P) = L+1+(P-1) by omega, g2 _ (by omega)] at this
        exact get_ne ho _ this
      · rw [show 2*L+1-P = L+1+(L-P) by omega, g2 _ (by omega)] at a
        have := hbS _ a.symm
        omega
    · intro hP
      constructor
      · by_contra hc
        omega
      · rcases Nat.lt_or_ge (2*L+1-P) L with c | c
        · rw [g0 _ c] at a
          have := hbS _ a.symm
          omega
        · rw [show 2*L+1-P = L by omega, g1] at a
          exact absurd (Option.some.inj a).symm hob
  have hg : Good h := by
    apply good_snoc (good_insert hS hS ho ho)
    intro P h1 h2 h3
    rw [← hw, hwl] at h2
    have := key P P h1 h1 (by omega) (by
      intro i hi
      have := h3 i hi
      rwa [← hw, hwl] at this)
    rcases Nat.lt_or_ge L P with c | c
    · have := this.2 c; omega
    · have := this.1 c; omega
  have := F_lower' hq (by simp [hh]) hg
    ((range (2*L+2)).filter fun P => (P ≤ L ∧ L ≤ P + D.length) ∨ (L < P ∧ 2*L+1 ≤ P + D.length))
    (fun P => if P ≤ L then 2*P-L-1 else P-L-1) (by
      intro P d h1 h2 h3 h4
      rw [hlen] at h3 h4
      have h5 := key P d h1 (by omega) h3 (fun i hi => h4 i hi)
      rcases Nat.lt_or_ge L P with c | c
      · have := h5.2 c
        exact ⟨mem_filter.mpr ⟨mem_range.mpr (by omega), Or.inr ⟨c, this.2⟩⟩, by
          rw [ite_eq_right (by omega)]; omega⟩
      · have := h5.1 c
        exact ⟨mem_filter.mpr ⟨mem_range.mpr (by omega), Or.inl ⟨c, this.2⟩⟩, by
          rw [ite_eq_left c]; omega⟩) ((1/4 + lam^3/(1-lam)) + lam^4/(1-lam)) (by
      rw [← sum_filter_add_sum_filter_not _ (fun P => P ≤ L)]
      apply add_le_add
      · calc _ ≤ ∑ P ∈ ((range (2*L+2)).filter fun P => (P ≤ L ∧ L ≤ P + D.length) ∨
                  (L < P ∧ 2*L+1 ≤ P + D.length)).filter (fun P => P ≤ L),
                ((if P = S₂.length + 1 then (1/4:ℝ) else 0) +
                  (if P ≠ S₂.length + 1 then lam^(2*P-L-1) else 0)) := by
              apply sum_le_sum
              intro P hP
              have a1 := (mem_filter.mp hP).2
              have a2 := (mem_filter.mp (mem_filter.mp hP).1).2
              rw [ite_eq_left a1]
              by_cases c : P = S₂.length + 1
              · rw [ite_eq_left c, ite_eq_right (by simpa using c), add_zero]
                exact wt_le_quarter (by omega)
              · rw [ite_eq_right c, ite_eq_left c, zero_add]; exact wt_le_pow _
          _ ≤ _ := by
              rw [sum_add_distrib]
              apply add_le_add
              · rw [sum_ite_eq']; split
                · exact le_rfl
                · norm_num
              · rw [← sum_filter]
                apply inj_sum
                · intro a ha b hb h
                  have a1 := (mem_filter.mp (mem_filter.mp ha).1).2
                  have b1 := (mem_filter.mp (mem_filter.mp hb).1).2
                  have a2 := (mem_filter.mp (mem_filter.mp (mem_filter.mp ha).1).1).2
                  have b2 := (mem_filter.mp (mem_filter.mp (mem_filter.mp hb).1).1).2
                  omega
                · intro a ha
                  have a0 := (mem_filter.mp ha).2
                  have a1 := (mem_filter.mp (mem_filter.mp ha).1).2
                  have a2 := (mem_filter.mp (mem_filter.mp (mem_filter.mp ha).1).1).2
                  omega
      · refine (sum_le_sum (g := fun P => lam^(P-L-1)) (by
          intro P hP; rw [ite_eq_right (mem_filter.mp hP).2]; exact wt_le_pow _)).trans ?_
        apply inj_sum
        · intro a ha b hb h
          have a1 := (mem_filter.mp ha).2
          have b1 := (mem_filter.mp hb).2
          omega
        · intro a ha
          have a1 := (mem_filter.mp ha).2
          have a2 := (mem_filter.mp (mem_filter.mp ha).1).2
          omega) k
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (by positivity)) this
  norm_num [lam, geo, rho]

end Large

/-! ## Comparing a new letter with an old one -/

/-- Lemma 1, in counting form: exchange `o` and `y` in the continuation. -/
theorem exchange {B R : List β} {y o : β} (hS : Good (B ++ y :: R)) (hy : y ∉ R)
    (ho : o ∉ B ++ y :: R) (k : ℕ) :
    (F ((B ++ y :: R) ++ [y]) k : ℝ) +
      (if R.length ≤ k then (F ((B ++ y :: R) ++ o :: R) (k - R.length) : ℝ) else 0) ≤
      F ((B ++ y :: R) ++ [o]) k + central β (R.length + 2) k := by
  set S := B ++ y :: R with hSdef
  have hL : S.length = B.length + 1 + R.length := by simp [hSdef]; omega
  let σ : β ≃ β := Equiv.swap o y
  have hσo : σ o = y := Equiv.swap_apply_left _ _
  have hσy : σ y = o := Equiv.swap_apply_right _ _
  have hσR : R.map σ = R := by
    conv_rhs => rw [← List.map_id R]
    apply List.map_congr_left
    intro a ha
    exact Equiv.swap_apply_of_ne_of_ne (by rintro rfl; exact ho (by simp [hSdef, ha]))
      (by rintro rfl; exact hy ha)
  have hσσ : ∀ l : List β, (l.map σ).map σ = l := by
    intro l; rw [List.map_map]
    conv_rhs => rw [← List.map_id l]
    apply List.map_congr_left
    intro a _; simp [σ]
  let P1 := ((wordsOf β k).filter fun v => Good (S ++ [y] ++ v)).image (List.map σ)
  let P2 := (wordsOf β k).filter fun v => Good (S ++ [o] ++ v)
  let G := if R.length ≤ k then
    ((wordsOf β (k - R.length)).filter fun v => Good (S ++ o :: R ++ v)).image (fun v => R ++ v) else ∅
  let C := fun (a m : ℕ) => (wordsOf β k).filter fun v =>
    Good (o :: v) ∧ Forced (S ++ [o]) v (m+a) m (2*m+a)
  have hP1 : P1.card = F (S ++ [y]) k :=
    card_image_of_injective _ (List.map_injective_iff.mpr σ.injective)
  have hG : (G.card : ℝ) = if R.length ≤ k then (F (S ++ o :: R) (k - R.length) : ℝ) else 0 := by
    simp only [G]
    split
    · rw [card_image_of_injective _ (List.append_right_injective R)]; rfl
    · simp
  have hdis : Disjoint P1 G := by
    rw [disjoint_left]
    intro v hv hv'
    simp only [G] at hv'
    split at hv'
    swap
    · simp at hv'
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hv
    obtain ⟨u', hu', he⟩ := mem_image.mp hv'
    have hgu := (mem_filter.mp hu).2
    have : u = R ++ u'.map σ := by
      rw [← hσσ u, ← he, List.map_append, hσR]
    rw [this] at hgu
    exact hgu B (y :: R) (u'.map σ) (by simp) (by simp [hSdef])
  have hsub : P1 ∪ G ⊆ P2 ∪ (Icc (R.length+2) k).biUnion fun a =>
      ((range (k+1)).filter (fun m => 2*m+a ≤ k)).biUnion (C a) := by
    intro v hv
    rw [mem_union] at hv ⊢
    rcases hv with hv | hv
    swap
    · left
      simp only [G] at hv
      split at hv
      swap
      · simp at hv
      obtain ⟨u, hu, rfl⟩ := mem_image.mp hv
      have h1 := mem_filter.mp hu
      refine mem_filter.mpr ⟨?_, by simpa using h1.2⟩
      have := mem_wordsOf.mp h1.1
      rw [mem_wordsOf, List.length_append]; omega
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hv
    have hu1 := mem_filter.mp hu
    have hul := mem_wordsOf.mp hu1.1
    set v := u.map σ with hvdef
    have hvl : v.length = k := by simp [hvdef, hul]
    by_cases hgv : Good (S ++ [o] ++ v)
    · left; exact mem_filter.mpr ⟨mem_wordsOf.mpr hvl, hgv⟩
    right
    obtain ⟨s, P, hP, hl, he⟩ := not_good hgv
    have hSo : S ++ [o] ++ v = S ++ o :: v := by simp
    have hSy : S ++ [y] ++ u = S ++ y :: u := by simp
    rw [hSo] at hl he
    rw [hSy] at hu1
    simp only [List.length_append, List.length_cons, hvl] at hl
    -- on positions after the last `y` the two words correspond under the exchange
    have hcor : ∀ i, B.length < i → (S ++ o :: v)[i]? = ((S ++ y :: u)[i]?).map σ := by
      intro i hi
      rcases Nat.lt_trichotomy i S.length with c | c | c
      · rw [mid_left c, mid_left c, hSdef, show i = B.length + 1 + (i - B.length - 1) by omega,
          mid_right]
        conv_lhs => rw [← hσR]
        rw [List.getElem?_map]
      · rw [c, mid_mid, mid_mid]; simp [hσy]
      · rw [show i = S.length + 1 + (i - S.length - 1) by omega, mid_right, mid_right, hvdef,
          List.getElem?_map]
    have hsB : s ≤ B.length := by
      by_contra hc
      apply (good_iff _).mp hu1.2 s P
      refine ⟨hP, by simp [hul]; omega, fun i hi => ?_⟩
      have := he i hi
      rw [hcor _ (by omega), hcor _ (by omega)] at this
      exact Option.map_injective σ.injective this
    have hgSo : Good (S ++ [o]) := good_insert hS (by simpa using (good_single o).left (w := [])) ho (by simp)
    have hend : S.length + 1 < s + 2*P := by
      by_contra hc
      apply (good_iff _).mp hgSo s P
      refine ⟨hP, by simp; omega, fun i hi => ?_⟩
      have := he i hi
      rwa [← hSo, mid_left (S := S ++ [o]) (R := v) (by simp; omega),
        mid_left (S := S ++ [o]) (R := v) (by simp; omega)] at this
    have hcen : S.length + 1 ≤ s + P := by
      by_contra hc
      have := he (S.length - s - P) (by omega)
      rw [show s + P + (S.length - s - P) = S.length by omega, mid_mid, mid_left (by omega)] at this
      exact get_ne ho _ this
    rw [mem_biUnion]
    refine ⟨S.length + 1 - s, mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
    rw [mem_biUnion]
    refine ⟨s + P - (S.length+1), mem_filter.mpr ⟨mem_range.mpr (by omega), by omega⟩, ?_⟩
    refine mem_filter.mpr ⟨mem_wordsOf.mpr hvl, ?_, ?_⟩
    · have h1 : Good (y :: u) := hu1.2.right
      have h2 : o :: v = (y :: u).map σ := by simp [hvdef, hσy]
      rw [h2, good_map (fun a _ b _ h => σ.injective h)]
      exact h1
    · intro i hi1 hi2
      have := he (i - (s+P-(S.length+1))) (by omega)
      rw [show s + P + (i - (s+P-(S.length+1))) = S.length + 1 + i by omega, mid_right] at this
      rw [← this, hSo]
      congr 1; simp; omega
  have hC : ∀ a ∈ Icc (R.length+2) k, ∀ m ∈ (range (k+1)).filter (fun m => 2*m+a ≤ k),
      (C a m).card ≤ W β m * W β (k-(2*m+a)) := by
    intro a ha m hm
    have h1 := (mem_Icc.mp ha).1
    have h2 := (mem_filter.mp hm).2
    apply count_forced (S ++ [o]) o (C a m) (P := m+a) _ (by simp) (by omega) (by omega)
    intro v hv
    have hv1 := mem_filter.mp hv
    exact ⟨mem_wordsOf.mp hv1.1, hv1.2⟩
  have hN : P1.card + G.card ≤ P2.card + ∑ a ∈ Icc (R.length+2) k,
      ∑ m ∈ (range (k+1)).filter (fun m => 2*m+a ≤ k), W β m * W β (k-(2*m+a)) := by
    rw [← card_union_of_disjoint hdis]
    refine (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_left ?_ _))
    exact card_biUnion_le.trans (sum_le_sum fun a ha => card_biUnion_le.trans (sum_le_sum (hC a ha)))
  have hN' : (P1.card : ℝ) + G.card ≤ P2.card + central β (R.length+2) k := by
    unfold central; exact_mod_cast hN
  rw [hG, hP1] at hN'
  exact hN'

omit [Fintype β] [Inhabited β] in
theorem last_split {S : List β} {y : β} (hy : y ∈ S) : ∃ B R, S = B ++ y :: R ∧ y ∉ R := by
  obtain ⟨a, b, h, hn⟩ := List.eq_append_cons_of_mem (List.mem_reverse.mpr hy)
  refine ⟨b.reverse, a.reverse, ?_, by simpa using hn⟩
  have := congrArg List.reverse h
  simpa using this

section Large
variable (hq : 5 ≤ Fintype.card β)
include hq

/-- A new letter is at least as good as an old letter `y`, and better by a fixed share of
the words that are left after `c ≥ |S|` more letters. -/
theorem gap_ne {S : List β} {y o : β} (hS : Good S) (ho : o ∉ S) (hy : y ∈ S) (k : ℕ) :
    (F (S ++ [y]) k : ℝ) ≤ F (S ++ [o]) k ∧
    ∀ c, S.length ≤ c → c ≤ k → (F (S ++ [y]) k : ℝ) + 9/50 * W β (k-c) ≤ F (S ++ [o]) k := by
  obtain ⟨B, R, rfl, hyR⟩ := last_split hy
  have hlen : (B ++ y :: R).length = B.length + 1 + R.length := by simp; omega
  by_cases hR : R = []
  · subst hR
    have h0 : F (B ++ [y] ++ [y]) k = 0 := by
      apply F_bad; intro hg; exact hg B [y] [] (by simp) (by simp)
    have h1 := F_So hq hS ho k
    rw [h0]
    refine ⟨by exact_mod_cast Nat.zero_le _, fun c _ hck => ?_⟩
    have := W_anti hq (show k - c ≤ k by omega)
    have : (0:ℝ) ≤ W β k := by positivity
    push_cast
    linarith
  have h1 := exchange hS hyR ho k
  rcases Nat.lt_or_ge R.length k with hk | hk
  · rw [ite_eq_left hk.le] at h1
    have h2 := F_SoRy hq hS hyR hR ho (k - (R.length+1))
    have h3 : F ((B ++ y :: R) ++ o :: (R ++ [y])) (k - (R.length+1)) ≤
        F ((B ++ y :: R) ++ o :: R) (k - R.length) := by
      rw [show k - R.length = k - (R.length+1) + 1 by omega, F_succ]
      have := single_le_sum (f := fun a => F ((B ++ y :: R) ++ o :: R ++ [a]) (k - (R.length+1)))
        (fun _ _ => Nat.zero_le _) (mem_univ y)
      simpa using this
    have h3' : (F ((B ++ y :: R) ++ o :: (R ++ [y])) (k - (R.length+1)) : ℝ) ≤
        F ((B ++ y :: R) ++ o :: R) (k - R.length) := by exact_mod_cast h3
    have h4 := central_le (β := β) hq (R.length+2) (R.length+1) k (by omega) (by omega)
    rw [show R.length + 2 - (R.length+1) = 1 by omega, pow_one] at h4
    have h5 : lam * geo ≤ 5564/10000 := by norm_num [lam, geo, rho]
    have h6 : (0:ℝ) ≤ W β (k-(R.length+1)) := by positivity
    have h7 := mul_le_mul_of_nonneg_right h5 h6
    refine ⟨by linarith, fun c hc hck => ?_⟩
    have := W_anti hq (show k - c ≤ k - (R.length+1) by omega)
    linarith
  · rw [central_eq_zero (by omega)] at h1
    have h2 : (0:ℝ) ≤ if R.length ≤ k then (F ((B ++ y :: R) ++ o :: R) (k - R.length) : ℝ) else 0 := by
      split <;> positivity
    exact ⟨by linarith, fun c _ _ => by omega⟩

omit hq [Inhabited β] in
/-- Lemma 3 (α). -/
theorem gap_alpha {S : List β} {o : β} (k : ℕ) (hk : S.length ≤ k) :
    F (o :: S ++ [o]) k + F (S ++ o :: S) (k - S.length) ≤ F (S ++ [o]) k := by
  unfold F
  rw [← card_image_of_injective ((wordsOf β (k - S.length)).filter _) (List.append_right_injective S),
    ← card_union_of_disjoint]
  · apply card_le_card
    intro v hv
    rw [mem_filter]
    rcases mem_union.mp hv with h | h
    · have := mem_filter.mp h
      exact ⟨this.1, Good.right (x := [o]) (by simpa using this.2)⟩
    · obtain ⟨u, hu, rfl⟩ := mem_image.mp h
      have := mem_filter.mp hu
      refine ⟨?_, by simpa using this.2⟩
      have := mem_wordsOf.mp this.1
      rw [mem_wordsOf, List.length_append]; omega
  · rw [disjoint_left]
    intro v h1 h2
    obtain ⟨u, hu, rfl⟩ := mem_image.mp h2
    exact (mem_filter.mp h1).2 [] (o :: S) u (by simp) (by simp)

theorem gap_tail {T E : List β} {o z : β} (hS : Good (T ++ z :: E)) (ho : o ∉ T ++ z :: E)
    (hz : z ∉ T) (hE : E.length ≤ 3) (hx : ∀ x y, E ≠ [x, y, x]) (k : ℕ)
    (hk : (T ++ z :: E).length ≤ k) :
    (F (o :: (T ++ z :: E) ++ [o]) k : ℝ) + 23/100 * W β (k - (T ++ z :: E).length) ≤
      F ((T ++ z :: E) ++ [o]) k := by
  have h1 := F_tail hq hS ho hz hE hx (k - (T ++ z :: E).length)
  have h2 := gap_alpha (S := T ++ z :: E) (o := o) k hk
  have h3 : (F (o :: (T ++ z :: E) ++ [o]) k : ℝ) +
    F ((T ++ z :: E) ++ o :: (T ++ z :: E)) (k - (T ++ z :: E).length) ≤
      F ((T ++ z :: E) ++ [o]) k := by exact_mod_cast h2
  linarith

omit hq [Inhabited β] in
theorem F_ext (w : List β) (a : β) (k : ℕ) : F (w ++ [a]) k ≤ F w (k+1) := by
  rw [F_succ]
  exact single_le_sum (f := fun a => F (w ++ [a]) k) (fun _ _ => Nat.zero_le _) (mem_univ a)

theorem gap_xyx {T : List β} {o z x y a : β} (hS : Good (T ++ z :: [x, y, x]))
    (ho : o ∉ T ++ z :: [x, y, x]) (hz : z ∉ T) (haT : a ∈ T) (hax : a ≠ x) (hay : a ≠ y) (k : ℕ)
    (hk : (T ++ z :: [x, y, x]).length + 1 ≤ k) :
    (F (o :: (T ++ z :: [x, y, x]) ++ [o]) k : ℝ) +
      113/200 * W β (k - ((T ++ z :: [x, y, x]).length + 1)) ≤ F ((T ++ z :: [x, y, x]) ++ [o]) k := by
  have h1 := F_xyx hq hS ho hz haT hax hay (k - ((T ++ z :: [x, y, x]).length + 1))
  set S := T ++ z :: [x, y, x] with hSdef
  have h2 := gap_alpha (S := S) (o := o) k (by omega)
  have h4 := F_ext (S ++ o :: S) a (k - (S.length+1))
  rw [show k - (S.length+1) + 1 = k - S.length by omega] at h4
  have h3 : (F (o :: S ++ [o]) k : ℝ) + F ((S ++ o :: S) ++ [a]) (k - (S.length+1)) ≤
      F (S ++ [o]) k := by exact_mod_cast (Nat.add_le_add_left h4 _).trans h2
  linarith

theorem gap_mid {S : List β} {o y : β} (hS : Good S) (ho : o ∉ S) (hy : y ∈ S)
    (hSy : Good (S ++ [y])) (hL : 4 ≤ S.length) (k : ℕ) (hk : S.length + 2 ≤ k) :
    (F (o :: S ++ [o]) k : ℝ) + 4/5 * W β (k - (S.length + 2)) ≤ F (S ++ [o]) k := by
  have h1 := F_mid hq hS ho hy hSy hL (k - (S.length + 2))
  have h2 := gap_alpha (S := S) (o := o) k (by omega)
  have h4 := F_ext (S ++ o :: S) y (k - (S.length+1))
  have h5 := F_ext (S ++ o :: (S ++ [y])) o (k - (S.length+2))
  rw [show k - (S.length+1) + 1 = k - S.length by omega] at h4
  rw [show k - (S.length+2) + 1 = k - (S.length+1) by omega] at h5
  have h6 : (S ++ o :: S) ++ [y] = S ++ o :: (S ++ [y]) := by simp
  rw [h6] at h4
  have h3 : (F (o :: S ++ [o]) k : ℝ) + F ((S ++ o :: (S ++ [y])) ++ [o]) (k - (S.length+2)) ≤
      F (S ++ [o]) k := by exact_mod_cast (Nat.add_le_add_left (h5.trans h4) _).trans h2
  linarith

theorem gap_left {D S₂ : List β} {o b : β} (hS : Good (D ++ b :: S₂)) (ho : o ∉ D ++ b :: S₂)
    (hb : b ∉ S₂) (hD : D.length < S₂.length) (hS2 : 3 ≤ S₂.length) (k : ℕ)
    (hk : (D ++ b :: S₂).length + 1 ≤ k) :
    (F (o :: (D ++ b :: S₂) ++ [o]) k : ℝ) + 557/1000 * W β (k - ((D ++ b :: S₂).length + 1)) ≤
      F ((D ++ b :: S₂) ++ [o]) k := by
  set S := D ++ b :: S₂ with hSdef
  have h1 := F_left hq hS ho hb hD hS2 (k - (S.length + 1))
  rw [← hSdef] at h1
  have h2 := gap_alpha (S := S) (o := o) k (by omega)
  have h4 := F_ext (S ++ o :: S) b (k - (S.length+1))
  rw [show k - (S.length+1) + 1 = k - S.length by omega] at h4
  have h3 : (F (o :: S ++ [o]) k : ℝ) + F ((S ++ o :: S) ++ [b]) (k - (S.length+1)) ≤
      F (S ++ [o]) k := by exact_mod_cast (Nat.add_le_add_left h4 _).trans h2
  linarith

theorem gap_beta {S : List β} {o : β} (hS : Good S) (ho : o ∉ S) (hL : 4 ≤ S.length) (k : ℕ)
    (hk : S.length + 4 ≤ k) :
    (F (o :: S ++ [o]) k : ℝ) + 24/25 * W β (k - (S.length + 4)) ≤ F (S ++ [o]) k := by
  obtain ⟨f, hf⟩ : ∃ f, S[0]? = some f := ⟨S[0], by simp⟩
  obtain ⟨l, hl⟩ : ∃ l, S[S.length-1]? = some l := ⟨S[S.length-1], by simp⟩
  let X : Finset β := univ \ {o, f, l}
  have hX : 2 ≤ X.card := by
    have h1 : ({o, f, l} : Finset β).card ≤ 3 := card_le_three
    have h2 := le_card_sdiff ({o, f, l} : Finset β) univ
    rw [card_univ] at h2
    simp only [X]; omega
  let pre := fun x : β => x :: o :: (S ++ [o, x])
  let A := fun x : β => ((wordsOf β (k - (S.length+4))).filter fun v =>
    Good (S ++ o :: x :: o :: (S ++ [o, x]) ++ v)).image (fun v => pre x ++ v)
  have hA : ∀ x, (A x).card = F (S ++ o :: x :: o :: (S ++ [o, x])) (k - (S.length+4)) := fun x =>
    card_image_of_injective _ (List.append_right_injective (pre x))
  let P0 := (wordsOf β k).filter fun v => Good (o :: S ++ [o] ++ v)
  have hd1 : Disjoint P0 (X.biUnion A) := by
    rw [disjoint_left]
    intro v h1 h2
    obtain ⟨x, _, hx⟩ := mem_biUnion.mp h2
    obtain ⟨u, _, rfl⟩ := mem_image.mp hx
    exact (mem_filter.mp h1).2 [] (o :: S ++ [o, x]) u (by simp) (by simp [pre])
  have hd2 : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → Disjoint (A x) (A y) := by
    intro x _ y _ hne
    rw [disjoint_left]
    intro v h1 h2
    obtain ⟨u, _, rfl⟩ := mem_image.mp h1
    obtain ⟨u', _, h⟩ := mem_image.mp h2
    simp only [pre, List.cons_append, List.cons.injEq] at h
    exact hne h.1.symm
  have hsub : P0 ∪ X.biUnion A ⊆ (wordsOf β k).filter fun v => Good (S ++ [o] ++ v) := by
    intro v hv
    rw [mem_filter]
    rcases mem_union.mp hv with h | h
    · have := mem_filter.mp h
      exact ⟨this.1, Good.right (x := [o]) (by simpa using this.2)⟩
    · obtain ⟨x, _, hx⟩ := mem_biUnion.mp h
      obtain ⟨u, hu, rfl⟩ := mem_image.mp hx
      have := mem_filter.mp hu
      refine ⟨?_, by simpa [pre] using this.2⟩
      have := mem_wordsOf.mp this.1
      rw [mem_wordsOf]; simp [pre]; omega
  have hN : F (o :: S ++ [o]) k + ∑ x ∈ X, F (S ++ o :: x :: o :: (S ++ [o, x])) (k - (S.length+4)) ≤
      F (S ++ [o]) k := by
    have := card_le_card hsub
    rw [card_union_of_disjoint hd1, card_biUnion hd2, sum_congr rfl (fun x _ => hA x)] at this
    exact this
  have hN' : (F (o :: S ++ [o]) k : ℝ) +
      ∑ x ∈ X, (F (S ++ o :: x :: o :: (S ++ [o, x])) (k - (S.length+4)) : ℝ) ≤ F (S ++ [o]) k := by
    exact_mod_cast hN
  have h1 : (X.card : ℝ) * (12/25 * W β (k - (S.length+4))) ≤
      ∑ x ∈ X, (F (S ++ o :: x :: o :: (S ++ [o, x])) (k - (S.length+4)) : ℝ) := by
    rw [← nsmul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro x hx
    simp only [X, mem_sdiff, mem_univ, true_and, mem_insert, mem_singleton, not_or] at hx
    apply F_beta hq hS ho hL hx.1
    · rw [hf]; exact fun h => hx.2.1 (Option.some.inj h).symm
    · rw [hl]; exact fun h => hx.2.2 (Option.some.inj h).symm
  have h2 : (2:ℝ) ≤ X.card := by exact_mod_cast hX
  have h3 : (0:ℝ) ≤ W β (k - (S.length+4)) := by positivity
  nlinarith

end Large

end LargeLists
