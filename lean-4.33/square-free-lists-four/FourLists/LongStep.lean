module

public import FourLists.ExchangeAll
public import FourLists.GapData.Ends
public import FourLists.GapStep
public import FourLists.LongGaps

/-!
# The gap after a word with at least ten letters

The new letter is 0, and `S` is a square-free word over 1, 2, 3. Three cases: some letter can follow
`S` (`gap_live`); none can, and the history ends in `Z 0 S` with a nonempty end `Z` of `S`
(`gap_repeat`); none can (`gap_dead`).
-/

@[expose] public section

namespace LargeLists.Check.Data

open LargeLists Finset
open scoped Classical

theorem W_mono {k l : ℕ} (h : k ≤ l) : W (Fin 4) k ≤ W (Fin 4) l := by
  have h1 := W_pow l (l-k) (by omega)
  rw [show l - (l-k) = k by omega] at h1
  have h2 : ((B:ℝ)/D)^(l-k) ≤ 1 := pow_le_one₀ (by positivity) (by norm_num [B, D])
  have h3 : (W (Fin 4) k : ℝ) ≤ W (Fin 4) l :=
    h1.trans (mul_le_of_le_one_left (Nat.cast_nonneg _) h2)
  exact_mod_cast h3

/-- Losses are bounded by multiples of `W k`. -/
theorem pairs_le (k a n : ℕ) : ((∑ y ∈ pairs a n 0 k, W (Fin 4) (k - (y.1 + y.2)) : ℕ) : ℝ) ≤
    tailSum ((B:ℝ)/D) a 0 * W (Fin 4) k :=
  pairs_W (by norm_num [B, D]) (by norm_num [B, D]) (W_pow k) a n 0

theorem less_le (k m : ℕ) : ((if m ≤ k then W (Fin 4) (k-m) else 0 : ℕ) : ℝ) ≤ ((B:ℝ)/D)^m *
    W (Fin 4) k := by
  split
  · rename_i h; exact W_pow k m h
  · rw [Nat.cast_zero]; positivity

/-- Lower bound for all words `U 0`. -/
theorem ends_low {n v : ℕ} {Us : Words} (h : endsOk lower n v Us = true) (hw : HasWords n Us)
    {U : List (Fin 4)}
    (hl : U.length = n) (hg : Good U) (h0 : 0 ∉ U) (k : ℕ) : v * W (Fin 4) k ≤ F (U ++ [0]) k *
      D := by
  obtain ⟨seen, h1, h2⟩ := hw U hl hg h0
  have h3 := Nat.le_of_ble_eq_true (List.all_eq_true.mp h _ h2)
  simp only at h3
  have hn0 : nm seen 0 = 0 := by unfold nm; rw [if_pos rfl]
  have e : U.map (nm seen) ++ [0] = (U ++ [0]).map (nm seen) := by simp [hn0]
  have h4 := lowerValid (U.map (nm seen) ++ [0]) (by simp) k
  rw [enc_snoc, List.length_append, List.length_map, hl] at h4
  have h5 : F (U.map (nm seen) ++ [0]) k = F (U ++ [0]) k := by
    rw [e]
    have := F_rename (s := U ++ [0]) (e := nm seen) (e' := id) (fun a ha b hb =>
      nm_inj h1 a ?_ b ?_)
      (fun a _ b _ h => h) k
    · rwa [List.map_id] at this
    all_goals simp only [List.mem_append, List.mem_cons] at *; tauto
  rw [h5] at h4
  exact (Nat.mul_le_mul_right _ h3).trans h4

theorem has_eight : HasWords 8 eightWords := hasWords_succ
    (hasWords_succ (hasWords_succ (hasWords_succ
  (hasWords_succ (hasWords_succ (hasWords_succ hasWords_one))))))

theorem has_nine : HasWords 9 nineWords := hasWords_succ has_eight

theorem last_part {l : List (Fin 4)} {n : ℕ} (h : n ≤ l.length) : ∃ x V, l = x ++ V ∧ V.length =
    n :=
  ⟨l.take (l.length - n), l.drop (l.length - n),
    (List.take_append_drop _ _).symm, by rw [List.length_drop]; omega⟩

/-! ## Some letter can follow -/

theorem live_one {S : List (Fin 4)} (hL : 10 ≤ S.length) (h0 : 0 ∉ S) {y : Fin 4} (hy : y ≠ 0)
    (hSy : Good (S ++ [y]))
    (k : ℕ) : nineGap * W (Fin 4) k ≤ F (S ++ [0] ++ (S ++ [y] ++ [0])) k * D := by
  obtain ⟨x', V, h1, h2⟩ := last_part (l := S ++ [y]) (n := 9) (by simp; omega)
  have hV0 : 0 ∉ V := by
    intro h
    have : (0 : Fin 4) ∈ S ++ [y] := h1 ▸ List.mem_append_right _ h
    simp only [List.mem_append, List.mem_singleton] at this
    exact this.elim h0 fun h => hy h.symm
  have h3 := ends_low nine_ok has_nine h2 (h1 ▸ hSy).right hV0 k
  have h4 := F_long_one (x := S ++ [0] ++ x') (V := V) h0 hy hSy hL
    (by rw [List.append_assoc (S ++ [0]) S, h1]; simp) k
  rw [h2] at h4
  have h5 := pairs_le k (9+2) (2*S.length+3)
  have h6 := less_le k 11
  have hW : (0:ℝ) ≤ W (Fin 4) k := Nat.cast_nonneg _
  have h3 : (nineValue : ℝ) * W (Fin 4) k ≤ F (V ++ [0]) k * D := by exact_mod_cast h3
  have h4 : (F (V ++ [0]) k : ℝ) ≤ F (S ++ [0] ++ S ++ [y] ++ [0]) k +
      (∑ y ∈ pairs (9+2) (2*S.length+3) 0 k, W (Fin 4) (k - (y.1 + y.2)) : ℕ) +
      (if 11 ≤ k then W (Fin 4) (k-11) else 0 : ℕ) := by exact_mod_cast h4
  have h7 : (nineGap : ℝ) ≤ nineValue - D * (tailSum ((B:ℝ)/D) (9+2) 0 + ((B:ℝ)/D)^11) := by
    norm_num [nineGap, nineValue, B, D, tailSum, sum_range_succ]
  have h8 := mul_le_mul_of_nonneg_right h7 hW
  have hD : (0:ℝ) ≤ D := Nat.cast_nonneg _
  have h9 := mul_le_mul_of_nonneg_left h4 hD
  have h10 := mul_le_mul_of_nonneg_left h5 hD
  have h11 := mul_le_mul_of_nonneg_left h6 hD
  have : (nineGap : ℝ) * W (Fin 4) k ≤ F (S ++ [0] ++ (S ++ [y] ++ [0])) k * D := by
    rw [show S ++ [0] ++ (S ++ [y] ++ [0]) = S ++ [0] ++ S ++ [y] ++ [0] by simp]
    linarith
  exact_mod_cast this

/-- Each letter `y` that can follow `S` adds a word `S y 0` that is lost. -/
theorem gap_live {S : List (Fin 4)} (hL : 10 ≤ S.length) (h0 : 0 ∉ S) (x : List (Fin 4))
    (Y : Finset (Fin 4))
    (hY : ∀ y ∈ Y, y ≠ 0 ∧ Good (S ++ [y])) {j : ℕ} (hj : S.length + 2 ≤ j) :
    F (x ++ 0 :: S ++ [0]) j * D + Y.card * (nineGap * W (Fin 4) (j - S.length - 2)) ≤
      F (S ++ [0]) j * D := by
  have h1 := gap_words (x ++ [0]) (S ++ [0]) j (Y.image fun y => S ++ [y] ++ [0]) (by
    intro c hc hg
    obtain ⟨y, _, rfl⟩ := mem_image.mp hc
    refine hg x ([0] ++ S) ([y] ++ [0]) (by simp) (by simp)) (by
    intro c hc c' hc' h
    obtain ⟨y, _, rfl⟩ := mem_image.mp hc
    obtain ⟨y', _, rfl⟩ := mem_image.mp hc'
    exact h.eq_of_length (by simp))
  rw [sum_image (by intro a _ b _ h; simpa using h)] at h1
  have h2 : Y.card * (nineGap * W (Fin 4) (j - S.length - 2)) ≤
    (∑ y ∈ Y, Fp (S ++ [0]) (S ++ [y] ++ [0]) j) * D := by
    rw [sum_mul, ← smul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro y hy
    have e : (S ++ [y] ++ [0]).length = S.length + 2 := by simp
    unfold Fp
    rw [if_pos (by omega), e, ← Nat.sub_sub]
    exact live_one hL h0 (hY y hy).1 (hY y hy).2 _
  have h3 := Nat.mul_le_mul_right D h1
  rw [add_mul] at h3
  rw [show x ++ 0 :: S ++ [0] = x ++ [0] ++ (S ++ [0]) by simp]
  exact (Nat.add_le_add_left h2 _).trans h3

/-! ## The history repeats the end of `S` -/

theorem gap_repeat {C Z : List (Fin 4)} (hL : 11 ≤ (C ++ Z).length) (h0 : 0 ∉ C ++ Z)
    (hS : Good (C ++ Z))
    (hZ : 1 ≤ Z.length) (hZ3 : Z.length ≤ 3) (x : List (Fin 4)) {j : ℕ} (hj : (C ++ Z).length ≤ j) :
    F (x ++ Z ++ 0 :: (C ++ Z) ++ [0]) j * D + eightGap * W (Fin 4) (j - (C ++ Z).length) ≤
      F (C ++ Z ++ [0]) j * D := by
  have hCl : (C ++ Z).length = C.length + Z.length := List.length_append
  have h1 := gap_words (x ++ Z ++ [0]) (C ++ Z ++ [0]) j {C ++ [0]} (by
    intro c hc hg
    rw [mem_singleton.mp hc] at hg
    exact hg x (Z ++ [0] ++ C) [0] (by simp) (by simp)) (by
    intro c hc c' hc' _
    rw [mem_singleton.mp hc, mem_singleton.mp hc'])
  rw [sum_singleton] at h1
  obtain ⟨x', V, h2, h3⟩ := last_part (l := C) (n := 8) (by omega)
  set k := j - (C ++ [0]).length with hk
  have hkl : (C ++ [0]).length = C.length + 1 := by simp
  have hV0 : 0 ∉ V := fun h => h0 (List.mem_append_left _ (h2 ▸ List.mem_append_right _ h))
  have hVg : Good V := by have := hS.left; rw [h2] at this; exact this.right
  have h4 := ends_low eight_ok has_eight h3 hVg hV0 k
  have h5 := F_long_repeat (x := C ++ Z ++ [0] ++ x') (V := V) h0 hS hL hZ hZ3
    (by conv_lhs => rw [h2]
        conv_rhs => rw [h2]
        simp) k
  rw [h3] at h5
  have h6 := pairs_le k (8+2) ((C ++ Z).length + C.length + 2)
  have h7 := less_le k 6
  have hW : (0:ℝ) ≤ W (Fin 4) k := Nat.cast_nonneg _
  have h4 : (eightValue : ℝ) * W (Fin 4) k ≤ F (V ++ [0]) k * D := by exact_mod_cast h4
  have h5 : (F (V ++ [0]) k : ℝ) ≤ F (C ++ Z ++ [0] ++ C ++ [0]) k +
      (∑ y ∈ pairs (8+2) ((C ++ Z).length + C.length + 2) 0 k, W (Fin 4) (k - (y.1 + y.2)) : ℕ) +
      (if 6 ≤ k then W (Fin 4) (k-6) else 0 : ℕ) := by exact_mod_cast h5
  have h8 : (eightGap : ℝ) ≤ eightValue - D * (tailSum ((B:ℝ)/D) (8+2) 0 + ((B:ℝ)/D)^6) := by
    norm_num [eightGap, eightValue, B, D, tailSum, sum_range_succ]
  have h9 := mul_le_mul_of_nonneg_right h8 hW
  have hD : (0:ℝ) ≤ D := Nat.cast_nonneg _
  have h10 := mul_le_mul_of_nonneg_left h5 hD
  have h11 := mul_le_mul_of_nonneg_left h6 hD
  have h12 := mul_le_mul_of_nonneg_left h7 hD
  have h13 : (eightGap : ℝ) * W (Fin 4) k ≤ F (C ++ Z ++ [0] ++ C ++ [0]) k * D := by linarith
  have h13 : eightGap * W (Fin 4) k ≤ F (C ++ Z ++ [0] ++ C ++ [0]) k * D := by exact_mod_cast h13
  have h14 : Fp (C ++ Z ++ [0]) (C ++ [0]) j = F (C ++ Z ++ [0] ++ C ++ [0]) k := by
    unfold Fp
    rw [if_pos (by omega), ← List.append_assoc]
  rw [h14] at h1
  have h15 : W (Fin 4) (j - (C ++ Z).length) ≤ W (Fin 4) k := W_mono (by omega)
  have h16 := Nat.mul_le_mul_right D h1
  rw [add_mul] at h16
  rw [show x ++ Z ++ 0 :: (C ++ Z) ++ [0] = x ++ Z ++ [0] ++ (C ++ Z ++ [0]) by simp]
  exact (Nat.add_le_add_left ((Nat.mul_le_mul_left _ h15).trans h13) _).trans h16

/-! ## No letter can follow -/

/-- `U 0 E` against `S 0 E 0 S 0 E`, without the continuations that begin with 0. -/
theorem dead_one (hLow : LowerValid D lowerLong) {S y U E : List (Fin 4)} (hSU : S = y ++ U)
    (hU : U.length = 9)
    (hL : 11 ≤ S.length) (h0 : 0 ∉ S) (hS : Good S) (hE0 : 0 ∉ E) (hgE : Good E)
      (hE1 : 1 ≤ E.length)
    (hE3 : E.length ≤ 3) (hhead : E[0]? ≠ S[0]?) (hsuf : ¬ E <:+ S) (k : ℕ) :
    (exactAny lowerLong (U ++ [0] ++ E).length (enc (U ++ [0] ++ E)) - deadLoss E.length) *
      W (Fin 4) k ≤
      F (S ++ [0] ++ (E ++ [0] ++ S ++ [0] ++ E)) k * D := by
  obtain ⟨E', l, rfl⟩ : ∃ E' l, E = E' ++ [l] :=
    ⟨E.dropLast, E.getLast (by rintro rfl; simp at hE1), (List.dropLast_append_getLast _).symm⟩
  set E := E' ++ [l] with hE
  have hl : l ≠ 0 := by rintro rfl; exact hE0 (by simp [hE])
  have hEl : E.length = E'.length + 1 := by simp [hE]
  have h1 := hLow (U ++ [0] ++ E) (by simp) k
  set v := exactAny lowerLong (U ++ [0] ++ E).length (enc (U ++ [0] ++ E)) with hv
  have hVl : (U ++ [0] ++ E').length = 9 + E.length := by simp [hU, hE]
  have h2 := F_long_dead (S := S) (E := E) (E' := E') (x := S ++ [0] ++ E ++ [0] ++ y) (V := U ++
    [0] ++ E') (o := 0)
    (l := l) hE h0 hE0 hS hgE hL hE3 hhead hsuf (by rw [hSU]; simp) hVl k
  rw [hVl, show U ++ [0] ++ E' ++ [l] = U ++ [0] ++ E by simp [hE]] at h2
  set N := 2*S.length+2*E.length+3 with hN
  have hW : (0:ℝ) ≤ W (Fin 4) k := Nat.cast_nonneg _
  have hD : (0:ℝ) ≤ D := Nat.cast_nonneg _
  have h3 := pairs_le k (9 + E.length + 2) N
  -- the letter 0
  have h4 : (Fp [l] [0] k : ℝ) ≤ 1/3 * W (Fin 4) k := by
    unfold Fp
    split
    · rename_i hk
      have h5 := F_two (β := Fin 4) hl (k-1)
      rw [show k - 1 + 1 = k by simp at hk; omega, Fintype.card_fin] at h5
      push_cast at h5
      show (F [l, 0] (k-1) : ℝ) ≤ _
      linarith
    · rw [Nat.cast_zero]; positivity
  -- long periods
  have h5 : ((∑ y ∈ ((Icc 11 N).image fun P => (P, P - E.length)).filter (fun y => y.2 ≤ k),
    W (Fin 4) (k - y.2) : ℕ) : ℝ) ≤
      ((B:ℝ)/D)^(11 - E.length) / (1 - (B:ℝ)/D) * W (Fin 4) k := by
    set ξ := (B:ℝ)/D with hξ
    have x0 : 0 ≤ ξ := by positivity
    have x1 : ξ < 1 := by norm_num [hξ, B, D]
    have x2 : 0 < 1 - ξ := by linarith
    rw [Nat.cast_sum]
    calc _ ≤ ∑ y ∈ ((Icc 11 N).image fun P => (P, P - E.length)).filter (fun y => y.2 ≤ k), ξ^y.2 *
             W (Fin 4) k :=
          sum_le_sum fun y hy => W_pow k _ (mem_filter.mp hy).2
      _ ≤ ∑ y ∈ (Icc 11 N).image fun P => (P, P - E.length), ξ^y.2 * W (Fin 4) k :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
      _ = ∑ P ∈ Icc 11 N, ξ^(P - E.length) * W (Fin 4) k :=
          sum_image fun a _ b _ h => (Prod.mk.inj h).1
      _ = (∑ P ∈ Icc 11 N, ξ^(P - E.length)) * W (Fin 4) k := by rw [sum_mul]
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right ?_ hW
          have e : ∀ n, ∑ P ∈ Ico 11 (11+n), ξ^(P - E.length) = ξ^(11 - E.length) * ∑ i ∈ range n,
            ξ^i := by
            intro n
            rw [sum_Ico_eq_sum_range, Nat.add_sub_cancel_left, mul_sum]
            apply sum_congr rfl
            intro i _
            rw [← pow_add]; congr 1; omega
          have h6 : Icc 11 N = Ico 11 (11 + (N + 1 - 11)) := by
            ext a; simp only [mem_Icc, mem_Ico]; omega
          rw [h6, e, div_eq_mul_inv]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [geom_sum_eq x1.ne, ← neg_div_neg_eq, neg_sub, neg_sub, ← one_div]
          exact div_le_div_of_nonneg_right (by have : 0 ≤ ξ^(N+1-11) := by positivity
                                               linarith) x2.le
  have h2 : (F (U ++ [0] ++ E) k : ℝ) ≤ F (S ++ [0] ++ E ++ [0] ++ S ++ [0] ++ E) k +
      (∑ y ∈ pairs (9 + E.length + 2) N 0 k, W (Fin 4) (k - (y.1 + y.2)) : ℕ) +
      (∑ y ∈ ((Icc 11 N).image fun P => (P, P - E.length)).filter (fun y => y.2 ≤ k),
        W (Fin 4) (k - y.2) : ℕ) +
      Fp [l] [0] k := by exact_mod_cast h2
  have h1 : (v : ℝ) * W (Fin 4) k ≤ F (U ++ [0] ++ E) k * D := by exact_mod_cast h1
  have h7 : D * (tailSum ((B:ℝ)/D) (9 + E.length + 2) 0 +
    ((B:ℝ)/D)^(11 - E.length) / (1 - (B:ℝ)/D) + 1/3) ≤
      (deadLoss E.length : ℝ) := by
    have : E.length = 1 ∨ E.length = 2 ∨ E.length = 3 := by omega
    rcases this with h | h | h <;> rw [h] <;> norm_num [deadLoss, B, D, tailSum, sum_range_succ]
  have h8 := mul_le_mul_of_nonneg_right h7 hW
  have h9 := mul_le_mul_of_nonneg_left h2 hD
  have h10 := mul_le_mul_of_nonneg_left h3 hD
  have h11 := mul_le_mul_of_nonneg_left h4 hD
  have h12 := mul_le_mul_of_nonneg_left h5 hD
  rw [show S ++ [0] ++ (E ++ [0] ++ S ++ [0] ++ E) = S ++ [0] ++ E ++ [0] ++ S ++ [0] ++ E by simp]
  rcases Nat.le_total v (deadLoss E.length) with h | h
  · rw [Nat.sub_eq_zero_of_le h, zero_mul]; exact Nat.zero_le _
  · have : ((v - deadLoss E.length : ℕ) : ℝ) * W (Fin 4) k ≤ F (S ++ [0] ++ E ++ [0] ++ S ++ [0] ++
      E) k * D := by
      rw [Nat.cast_sub h]
      linarith
    exact_mod_cast this

/-- The words `E` that count after `U` if `S` begins with `f`. -/
def Counts (U : List (Fin 4)) (f : ℕ) (E : List (Fin 4)) : Prop := enc (E.take 1) ≠ f ∧ ¬ E <:+ U

theorem deadTerms_eq (L : Trie) (U : List (Fin 4)) (loss : ℕ → ℕ) (f : ℕ) : ∀ Es :
    List (List (Fin 4)),
    (∀ E ∈ Es, 1 ≤ E.length ∧ E.length ≤ U.length) →
    deadTerms L (enc U) U.length loss f (Es.map pack) = (Es.filter (Counts U f ·)).map fun E =>
      (2 * E.length + 6, exactAny L (U ++ [0] ++ E).length (enc (U ++ [0] ++ E)) - loss E.length)
  | [], _ => rfl
  | E :: Es, h => by
    obtain ⟨h1, h2⟩ := h E List.mem_cons_self
    have ih := deadTerms_eq L U loss f Es fun E hE => h E (List.mem_cons_of_mem _ hE)
    have e1 : shr (enc E) (Nat.pred E.length) = enc (E.take 1) := by
      rw [enc_shr]; congr 2; show E.length - (E.length - 1) = 1; omega
    have e2 : low (enc U) E.length = enc E ↔ E <:+ U := by
      rw [enc_low]
      constructor
      · intro h
        have := enc_inj (by rw [List.length_drop]; omega) h
        rw [← this]; exact List.drop_suffix _ _
      · intro h
        rw [List.suffix_iff_eq_drop.mp h, List.length_drop]
        congr 2; omega
    rw [List.map_cons]
    unfold deadTerms
    simp only [e1]
    split
    · rename_i h3
      have : ¬ Counts U f E := by
        rintro ⟨c1, c2⟩
        rcases Bool.or_eq_true_iff.mp h3 with h3 | h3
        · exact c1 (Nat.eq_of_beq_eq_true h3)
        · exact c2 (e2.mp (Nat.eq_of_beq_eq_true h3))
      rw [ih, List.filter_cons_of_neg (by simpa using this)]
    · rename_i h3
      rw [Bool.or_eq_false_iff] at h3
      have : Counts U f E := by
        refine ⟨fun h => ?_, fun h => ?_⟩
        · rw [h, Nat.beq_refl] at h3; cases h3.1
        · rw [e2.mpr h, Nat.beq_refl] at h3; cases h3.2
      rw [force_eq, ih, List.filter_cons_of_pos (by simpa using this), List.map_cons]
      have q1 : Nat.add U.length (Nat.succ E.length) = (U ++ [0] ++ E).length := by
        rw [List.length_append, List.length_append, List.length_singleton]
        show U.length + (E.length + 1) = _; ring
      have q2 : Nat.add (shl (enc U) (Nat.succ E.length)) (enc E) = enc (U ++ [0] ++ E) := by
        rw [show U ++ [0] ++ E = U ++ ([0] ++ E) by simp, enc_append U, shl_eq, enc_append [0]]
        rw [show enc [0] = 0 from rfl, zero_mul, zero_add, List.length_append,
          List.length_singleton, Nat.add_comm 1]
        rfl
      rw [q1, q2]
      rfl

/-- The listed words `E`. -/
theorem endWords_spec : ∃ Es : List (List (Fin 4)), endWords = Es.map pack ∧ Es.Nodup ∧
    ∀ E ∈ Es, 1 ≤ E.length ∧ E.length ≤ 3 ∧ Good E ∧ 0 ∉ E := by
  have key : ∀ l : Words, (l.all fun e => Nat.beq (low e.2 e.1) e.2) = true →
      ∃ Es : List (List (Fin 4)), l = Es.map pack := by
    intro l
    induction l with
    | nil => intro _; exact ⟨[], rfl⟩
    | cons e l ih =>
      intro h
      rw [List.all_cons, Bool.and_eq_true] at h
      obtain ⟨Es, rfl⟩ := ih h.2
      have h1 := Nat.eq_of_beq_eq_true h.1
      rw [low_eq] at h1
      obtain ⟨q, h2, h3⟩ := exists_word e.1 e.2 (by rw [← h1]; exact Nat.mod_lt _ (by positivity))
      exact ⟨q :: Es, by rw [List.map_cons]; congr 1; exact Prod.ext h2.symm h3.symm⟩
  obtain ⟨Es, h1⟩ := key endWords endWords_low
  refine ⟨Es, h1, List.Nodup.of_map pack (h1 ▸ endWords_nodup), fun E hE => ?_⟩
  have h2 : pack E ∈ endWords := h1 ▸ List.mem_map_of_mem hE
  have h3 := endWords_length _ h2
  have h4 := List.all_eq_true.mp endWords_ok _ h2
  simp only [Bool.and_eq_true] at h3 h4
  refine ⟨h3.1, h3.2, isGood_sound _ _ rfl h4.1, fun h0 => ?_⟩
  have h5 := List.all_eq_true.mp h4.2 0 (by
    rw [lets_enc _ _ le_rfl, List.take_of_length_le (by rw [code_length])]
    unfold code
    rw [List.mem_reverse]
    exact List.mem_map_of_mem (f := Fin.val) h0)
  simp at h5

theorem prefix_marked {E E' r r' : List (Fin 4)} (h0 : 0 ∉ E) (h0' : 0 ∉ E')
    (h : E ++ 0 :: r <+: E' ++ 0 :: r') :
    E = E' := by
  induction E generalizing E' with
  | nil =>
    cases E' with
    | nil => rfl
    | cons a E' =>
      have := (List.cons_prefix_cons.mp h).1
      exact absurd this (by rintro rfl; exact h0' (by simp))
  | cons a E ih =>
    cases E' with
    | nil =>
      have := (List.cons_prefix_cons.mp h).1
      exact absurd this (by rintro rfl; exact h0 (by simp))
    | cons b E' =>
      obtain ⟨rfl, h2⟩ := List.cons_prefix_cons.mp h
      rw [ih (E' := E') (fun h => h0 (by simp [h])) (fun h => h0' (by simp [h])) h2]

/-- The gap for a word whose last nine letters have the names of the list. -/
theorem dead_named (hLow : LowerValid D lowerLong) (hR : GapRows D gapRows) {S : List (Fin 4)}
    (hL : 11 ≤ S.length)
    (h0 : 0 ∉ S) (hS : Good S) {y U : List (Fin 4)} (hSU : S = y ++ U) (hU : U.length = 9) {m : ℕ}
    (hm : (enc U, m) ∈ nineWords) (x : List (Fin 4)) {j : ℕ} (hj : S.length ≤ j) :
    F (x ++ 0 :: S ++ [0]) j * D + deadRow.getD (min (j - S.length) 44) 0 *
      W (Fin 4) (j - S.length) ≤
      F (S ++ [0]) j * D := by
  obtain ⟨Es, e1, e2, e3⟩ := endWords_spec
  obtain ⟨f, S', hS'⟩ : ∃ f S', S = f :: S' := List.exists_cons_of_length_pos (by omega)
  have hf : f ≠ 0 := by rintro rfl; exact h0 (by simp [hS'])
  have h1 := List.all_eq_true.mp (List.all_eq_true.mp dead_ok _ hm) f.val (by
    have := f.isLt
    have : f.val ≠ 0 := fun h => hf (Fin.ext h)
    simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
  simp only [e1] at h1
  rw [show (9:ℕ) = U.length from hU.symm, deadTerms_eq _ _ _ _ _ (fun E hE =>
    ⟨(e3 E hE).1, by have := e3 E hE; omega⟩)] at h1
  set i := j - S.length with hi
  have h2 := feesOk_spec _ 0 h1 (min i 44) (by rw [gapRows_length]; omega)
  rw [Nat.zero_add, lowSum_eq, Nat.zero_add, List.map_map] at h2
  simp only [show min (min i 44) 44 = min i 44 by omega] at h2
  set G := Es.filter (Counts U f.val ·) with hG
  have hGn : G.Nodup := e2.filter _
  have hGm : ∀ E ∈ G, E ∈ Es ∧ Counts U f.val E := fun E hE => by
    obtain ⟨a, b⟩ := List.mem_filter.mp hE
    exact ⟨a, by simpa using b⟩
  let c : List (Fin 4) → List (Fin 4) := fun E => E ++ [0] ++ S ++ [0] ++ E
  have hc : ∀ E ∈ G, ∀ E' ∈ G, c E <+: c E' → E = E' := fun E hE E' hE' h =>
    prefix_marked (e3 E (hGm E hE).1).2.2.2 (e3 E' (hGm E' hE').1).2.2.2
      (r := S ++ [0] ++ E) (r' := S ++ [0] ++ E') (by simpa [c] using h)
  have h3 := gap_words (x ++ [0]) (S ++ [0]) j (G.toFinset.image c) (by
    intro d hd hg
    obtain ⟨E, _, rfl⟩ := mem_image.mp hd
    exact hg x ([0] ++ S ++ [0] ++ E) [] (by simp) (by simp [c])) (by
    intro d hd d' hd' h
    obtain ⟨E, hE, rfl⟩ := mem_image.mp hd
    obtain ⟨E', hE', rfl⟩ := mem_image.mp hd'
    rw [hc E (List.mem_toFinset.mp hE) E' (List.mem_toFinset.mp hE') h])
  rw [sum_image (fun E hE E' hE' h => hc E (List.mem_toFinset.mp hE) E' (List.mem_toFinset.mp hE')
    ⟨[], by rw [List.append_nil]; exact h⟩)] at h3
  have h4 : (G.map ((fun y => if y.1 ≤ min i 44 + 4 then fld (gapRows.getD (min i 44) 0) y.1 *
    y.2 else 0) ∘ fun E =>
      (2 * E.length + 6, exactAny lowerLong (U ++ [0] ++ E).length (enc (U ++ [0] ++ E)) - deadLoss
        E.length))).sum *
        W (Fin 4) i ≤ D * D * ∑ E ∈ G.toFinset, Fp (S ++ [0]) (c E) j := by
    rw [← List.sum_toFinset _ hGn, sum_mul, mul_sum]
    apply sum_le_sum
    intro E hE
    obtain ⟨a1, a2, a3⟩ := hGm E (List.mem_toFinset.mp hE)
    obtain ⟨b1, b2, b3, b4⟩ := e3 E a1
    simp only [Function.comp]
    split
    · rename_i h5
      have hcl : (c E).length = S.length + 2 * E.length + 2 := by simp [c]; ring
      have h6 : (c E).length ≤ j := by omega
      have h7 := hR j S.length (c E).length hj h6 (by omega) (by omega)
      rw [show (c E).length + 4 - S.length = 2 * E.length + 6 by omega] at h7
      have h8 := dead_one hLow hSU hU hL h0 hS b4 b3 b1 b2 (by
          intro h
          apply a2
          obtain ⟨g, E', rfl⟩ := List.exists_cons_of_length_pos b1
          rw [hS'] at h
          obtain rfl : g = f := by simpa using h
          simp [enc, code]) (by
          intro h
          apply a3
          rw [hSU] at h
          exact List.suffix_of_suffix_length_le h (List.suffix_append _ _) (by omega))
            (j - (c E).length)
      unfold Fp
      rw [if_pos h6]
      set v := exactAny lowerLong (U ++ [0] ++ E).length (enc (U ++ [0] ++ E)) - deadLoss E.length
      calc _ = (fld (gapRows.getD (min i 44) 0) (2 * E.length + 6) * W (Fin 4) i) * v := by ring
        _ ≤ (D * W (Fin 4) (j - (c E).length)) * v := Nat.mul_le_mul_right _ h7
        _ = D * (v * W (Fin 4) (j - (c E).length)) := by ring
        _ ≤ D * (F (S ++ [0] ++ c E) (j - (c E).length) * D) := Nat.mul_le_mul_left _ h8
        _ = _ := by ring
    · rw [zero_mul]; exact Nat.zero_le _
  have h5 := (Nat.mul_le_mul_right (W (Fin 4) i) h2).trans h4
  have h6 := Nat.mul_le_mul_left (D*D) h3
  rw [show x ++ 0 :: S ++ [0] = x ++ [0] ++ (S ++ [0]) by simp]
  refine Nat.le_of_mul_le_mul_left ?_ D_pos
  rw [mul_add] at h6 ⊢
  linarith

/-- If all letters occur in `V`, names are a permutation. -/
theorem F_map {e : Fin 4 → Fin 4} (he : Function.Injective e) (w : List (Fin 4)) (k : ℕ) :
    F (w.map e) k = F w k :=
  F_perm (Equiv.ofBijective e (Finite.injective_iff_bijective.mp he)) w k

theorem gap_dead (hLow : LowerValid D lowerLong) (hR : GapRows D gapRows) {S : List (Fin 4)}
    (hL : 11 ≤ S.length)
    (h0 : 0 ∉ S) (hS : Good S) (x : List (Fin 4)) {j : ℕ} (hj : S.length ≤ j) :
    F (x ++ 0 :: S ++ [0]) j * D + deadRow.getD (min (j - S.length) 44) 0 *
      W (Fin 4) (j - S.length) ≤
      F (S ++ [0]) j * D := by
  obtain ⟨y, U, h1, h2⟩ := last_part (l := S) (n := 9) (by omega)
  have hU0 : 0 ∉ U := fun h => h0 (h1 ▸ List.mem_append_right _ h)
  have hUg : Good U := by rw [h1] at hS; exact hS.right
  obtain ⟨seen, h3, h4⟩ := has_nine U h2 hUg hU0
  have hall : ∀ a : Fin 4, a ∈ 0 :: U := fun a => by
    by_cases ha : a = 0
    · simp [ha]
    · exact List.mem_cons_of_mem _ (mem_of_nine h2 hUg hU0 ha)
  have hinj : Function.Injective (nm seen) := fun a b h => nm_inj h3 a (hall a) b (hall b) h
  have hn0 : nm seen 0 = 0 := by unfold nm; rw [if_pos rfl]
  have h5 := dead_named hLow hR (S := S.map (nm seen)) (by rwa [List.length_map]) (by
      intro h
      obtain ⟨a, ha, h⟩ := List.mem_map.mp h
      exact h0 (hinj (h.trans hn0.symm) ▸ ha))
    ((good_map fun a _ b _ h => hinj h).mpr hS) (y := y.map (nm seen)) (U := U.map (nm seen))
    (by rw [h1, List.map_append]) (by rw [List.length_map, h2]) h4 (x.map (nm seen)) (j := j)
    (by rwa [List.length_map])
  rw [List.length_map] at h5
  rw [← F_map hinj (x ++ 0 :: S ++ [0]), ← F_map hinj (S ++ [0])]
  simpa [hn0] using h5

end LargeLists.Check.Data
