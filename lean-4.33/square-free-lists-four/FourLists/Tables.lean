module

public import FourLists.GrowthStep
public import FourLists.Link
public import FourLists.Ratios
public import FourLists.Data.CountsOk
public import FourLists.Data.GrowthOk
public import FourLists.Data.LinkOk
public import FourLists.Data.Numbers
public import FourLists.Data.ShapeOk
public import FourLists.Data.UpperOk
public import FourLists.Data.WordsOk

/-!
# The tables are correct for every length

`tables_sound`: the numbers in `lower` and `upper`, divided by `D`, bound `F w k / W k` for all `k`,
and `W (k-1) / W k` lies between `A/D` and `B/D` for `k > 10`. All finite checks were made by the
kernel.
-/

public section

namespace LargeLists.Check

open LargeLists Finset
open scoped Classical

/-- Proves `EOk` from a list of levels. -/
theorem eok_of_levels {E : List (List ℕ)} (h : levelsOk 0 E = true) (h0 : E.head? = some [0]) :
    EOk E :=
  fun j hj c hc hg => ⟨E[j], List.getElem?_eq_getElem hj, after0_complete h h0 j hj c hc hg⟩

theorem root_spec {T : Trie} (h : Data.rootOk T = true) (t : List ℕ) (ht : t.length ≤ 1)
    (hn : Trie.find t T ≠ 0) : Trie.find t T = Data.top := by
  have hlt := find_lt _ _ hn
  match T, t, ht with
  | .nil, t, _ => exact absurd (find_nil t) hn
  | .node v a b c d, [], _ =>
    simp only [Data.rootOk, Bool.and_eq_true] at h
    exact Nat.eq_of_beq_eq_true h.1
  | .node v a b c d, [y], _ =>
    simp only [Data.rootOk, Bool.and_eq_true, List.all_cons, List.all_nil, and_true] at h
    obtain ⟨_, h1, h2, h3, h4⟩ := h
    have key : ∀ S : Trie, (match S with | .nil => true | .node u _ _ _ _ => Nat.beq u Data.top) =
      true →
        Trie.find [] S ≠ 0 → Trie.find [] S = Data.top := by
      intro S hS hn
      cases S with
      | nil => exact absurd rfl hn
      | node u _ _ _ _ => exact Nat.eq_of_beq_eq_true hS
    have hy := hlt y (by simp)
    interval_cases y
    · exact key a h1 hn
    · exact key b h2 hn
    · exact key c h3 hn
    · exact key d h4 hn

namespace Data

theorem D_pos : 0 < D := by decide

theorem firstW_eq : ∀ j ≤ 10, firstW.getD j 0 = W (Fin 4) j := by
  intro j hj
  have h := firstW_ok
  simp only [Bool.and_eq_true] at h
  have hl := lengths_ok.2.2.2.1
  cases hf : firstW with
  | nil => rw [hf] at hl; simp at hl
  | cons a l =>
    rw [hf] at h hl
    cases j with
    | zero => rw [W_zero]; exact Nat.eq_of_beq_eq_true h.1
    | succ j =>
      have h3 : j < l.length := by simp at hl; omega
      have := countsOk_spec l 0 h.2 j h3
      rw [List.getD_cons_succ, List.getD_eq_getElem _ _ h3, this, Nat.zero_add]

theorem W_pos10 : ∀ j ≤ 10, 0 < W (Fin 4) j := fun j hj => by
  rw [← firstW_eq j hj]; exact (firstW_bounds j (by omega)).1

theorem getD_get {α : Type} (l : List α) (i : ℕ) (d : α) (h : i < l.length) : l.getD i d = l[i] :=
  List.getD_eq_getElem _ _ h

theorem shared : Shared D upper after0 ratios top two (rat B D) where
  hD := D_pos
  hT := upper_shape
  hE := eok_of_levels after0_ok lengths_ok.2.2.2.2.2.2.1
  hR := lengths_ok.1
  ratio k n h1 h2 h3 h := by
    apply pr_le_row (K := 22) firstW_eq W_pos10 D_pos (by omega) (by omega)
    have := ratios_ok (min k 22) (by omega) n (by omega) h1 (by omega)
    rwa [getD_get _ _ _ h] at this
  htwo i h1 h := by
    have hl := lengths_ok.1
    have := two_ok i (by omega) h1
    rwa [getD_get _ _ _ h] at this
  htop := ⟨lengths_ok.2.2.2.2.2.2.2.2, top_stable, fun j hj => top_ok j (by omega)⟩
  hroot := root_spec root_ok

theorem listed_words {L : Trie}
    (hL : L.all (fun x n v => match Nat.beq v 0 with | true => true | false => isGood x n) 0 0 =
    true)
    (t : List (Fin 4)) (h : Trie.find (code t) L ≠ 0) : Good t := by
  have h1 := all_word hL h
  have h2 : Nat.beq (Trie.find (code t) L) 0 = false := by
    rw [← Bool.not_eq_true]; exact fun hc => h (Nat.eq_of_beq_eq_true hc)
  simp only [h2] at h1
  exact isGood_sound _ _ rfl h1

theorem lower_words (t : List (Fin 4)) (h : Trie.find (code t) lower ≠ 0) : Good t :=
    listed_words lower_good t h

theorem lowerData : Lower D counts lower firstW ratiosLow (Nat.div (Nat.mul D D) 3) (rat A D) where
  hC := counts_ok
  hCne := counts_ne
  hW j h := by
    have hl := lengths_ok.2.2.2.1
    rw [← getD_get _ _ 0 h]; exact firstW_eq j (by omega)
  hWl := by rw [lengths_ok.2.2.2.1]; norm_num
  hL := lower_words
  hR := lengths_ok.2.1
  ratio k n h0 h1 h2 h := by
    have := ratiosLow_ok (min k 22 - 10) (by omega) n (by omega) h1 (by omega)
    rw [getD_get _ _ _ h, show min k 22 - 10 + 10 = min k 22 by omega] at this
    rcases this with h3 | ⟨h3, h4⟩
    · rw [h3, Nat.cast_zero]
      exact mul_nonneg (pr_nonneg (rat_nonneg _ _) _ _) (Nat.cast_nonneg _)
    · exact row_le_pr (K := 22) firstW_eq W_pos10 D_pos h2 (by omega) h4
  hthird := Nat.mul_div_le _ _

theorem tail_get (j : ℕ) (hj : j < after0Long.tail.length) (h : j+1 < after0Long.length) :
    after0Long.tail[j] = after0Long[j+1] := by
  rw [List.getElem_tail]

theorem growData : GrowData D A B beyondGrow upper lower top two after0Long.tail ratiosGrow
    (rat A D) (rat B D) where
  hD := D_pos
  hT := upper_shape
  htop := shared.htop
  hroot := shared.hroot
  hL := lower_words
  hEl := by rw [List.length_tail, lengths_ok.2.2.2.2.2.1]
  hE j hj c hc hg := by
    have h1 : j+1 < after0Long.length := by rw [List.length_tail] at hj; omega
    rw [tail_get j hj h1]
    exact after0_complete after0Long_ok lengths_ok.2.2.2.2.2.2.2.1 _ h1 c hc hg
  hEs j hj := by
    have h1 : j+1 < after0Long.length := by rw [List.length_tail] at hj; omega
    rw [tail_get j hj h1]
    have := sorted_spec after0Long 0 after0Long_sorted _ h1
    rwa [Nat.zero_add] at this
  hR := lengths_ok.2.2.1
  hhi k n h0 h1 h2 h3 h := by
    apply pr_le_row (K := 26) firstW_eq W_pos10 D_pos h2 (by omega)
    have := (ratiosGrow_ok (min k 26 - 10) (by omega) n (by omega) h1 (by omega)).1
    rwa [getD_get _ _ _ h, show min k 26 - 10 + 10 = min k 26 by omega] at this
  hlo k n h0 h1 h2 h3 h := by
    apply row_le_pr (K := 26) firstW_eq W_pos10 D_pos h2 (by omega)
    have := (ratiosGrow_ok (min k 26 - 10) (by omega) n (by omega) h1 (by omega)).2
    rwa [getD_get _ _ _ h, show min k 26 - 10 + 10 = min k 26 by omega] at this
  hrest := by norm_num [B, D, beyondGrow]
  hBD := by decide

/-- What is lost beyond the lists of kills. -/
theorem beyond_ok {n M : ℕ} (h6 : 6 ≤ M) (h12 : M ≤ 12) (h11 : M ≠ 11) :
    tailSum ((B:ℝ)/D) 2 M + (n : ℕ) * ((B:ℝ)/D)^(M+1) ≤ (beyond (n+1) M : ℝ) / D := by
  have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
  have e : (B:ℝ)/D = 769/2000 := by norm_num [B, D]
  have eD : (D:ℝ) = 1000000000 := by norm_num [D]
  rw [e, eD]
  have key : ∀ (a b : ℕ), (beyond (n+1) M : ℝ) = a + (n+1) * b →
      tailSum (769/2000) 2 M ≤ (a:ℝ)/1000000000 → ((769:ℝ)/2000)^(M+1) ≤ (b:ℝ)/1000000000 →
      tailSum (769/2000) 2 M + (n : ℕ) * ((769:ℝ)/2000)^(M+1) ≤
        (beyond (n+1) M : ℝ) / 1000000000 := by
    intro a b h1 h2 h3
    have h4 := mul_le_mul_of_nonneg_left h3 hn
    have h5 : (0:ℝ) ≤ b := Nat.cast_nonneg b
    rw [h1, add_div, add_mul, one_mul, add_div, mul_div_assoc]
    have : (0:ℝ) ≤ (b:ℝ)/1000000000 := by positivity
    linarith
  have cast : ∀ a b : ℕ, ((Nat.add a (Nat.mul (n+1) b) : ℕ) : ℝ) = a + (n+1) * b := fun a b => by
    show ((a + (n+1) * b : ℕ) : ℝ) = _
    push_cast; ring
  interval_cases M
  · exact key _ _ (cast _ _) (by norm_num [tailSum, sum_range_succ]) (by norm_num)
  · exact key _ _ (cast _ _) (by norm_num [tailSum, sum_range_succ]) (by norm_num)
  · exact key _ _ (cast _ _) (by norm_num [tailSum, sum_range_succ]) (by norm_num)
  · exact key _ _ (cast _ _) (by norm_num [tailSum, sum_range_succ]) (by norm_num)
  · exact key _ _ (cast _ _) (by norm_num [tailSum, sum_range_succ]) (by norm_num)
  · exact absurd rfl h11
  · exact key _ _ (cast _ _) (by norm_num [tailSum, sum_range_succ]) (by norm_num)

theorem lowerOk_spec : ∀ (l : List (ℕ × ℕ × ℕ × ℕ)), lowerOk l = true → ∀ y ∈ l,
    loOk D upper after0 ratios top two y.1 y.2.1 y.2.2.1 y.2.2.2 (beyond y.2.1 y.2.2.2) = true
  | [], _, _, hy => by simp at hy
  | (h, n, v, M) :: l, hl, y, hy => by
    unfold lowerOk at hl
    split at hl
    · rename_i h1
      rcases List.mem_cons.mp hy with rfl | hy
      · exact h1
      · exact lowerOk_spec l hl y hy
    · cases hl

theorem linked_step {L : Trie} {ls : List (List (ℕ × ℕ × ℕ × ℕ))}
    (hlink : linkOk D (L.flat 0 0 []) ls.flatten = true)
    (hall : ∀ l ∈ ls, lowerOk l = true) (j : ℕ) (w : List (Fin 4)) (hne : w ≠ []) (hg : Good w) :
    lowF D L w j * W (Fin 4) j ≤ F w j ∨ LoStep ((B:ℝ)/D) (rat B D) (lowF D L) (hiF D upper) j
      w := by
  have hD : (0:ℝ) < D := by exact_mod_cast D_pos
  by_cases h0 : Trie.find (code w) L = 0
  · left; unfold lowF; rw [h0]; simp
  obtain ⟨M, h1, h2⟩ := entry_of_link hlink h0
  obtain ⟨l, hl, h1⟩ := List.mem_flatten.mp h1
  have h3 := lowerOk_spec l (hall l hl) _ h1
  simp only [entryOk, Bool.and_eq_true] at h2
  obtain ⟨⟨⟨⟨⟨a1, a2⟩, _⟩, a4⟩, a5⟩, a6⟩ := h2
  have a1 := Nat.le_of_ble_eq_true a1
  have a2 := Nat.eq_of_beq_eq_true a2
  have a4 := Nat.le_of_ble_eq_true a4
  have a5 := Nat.le_of_ble_eq_true a5
  have a6 : M ≠ 11 := by rintro rfl; simp at a6
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · left
    rw [W_zero, F_zero, if_pos hg]
    unfold lowF
    rw [Nat.cast_one, mul_one, div_le_one hD]
    exact_mod_cast a1
  · right
    obtain ⟨x, a, rfl⟩ : ∃ x a, w = x ++ [a] :=
      ⟨w.dropLast, w.getLast hne, (List.dropLast_append_getLast hne).symm⟩
    obtain rfl : a = 0 := by
      rw [enc_snoc] at a2
      apply Fin.ext
      have h4 : (4 * enc x + a.val) % 4 = 0 := a2
      have := a.isLt
      show a.val = 0
      omega
    have hl2 : (x ++ [(0 : Fin 4)]).length = x.length + 1 := by simp
    simp only [hl2] at h3
    refine lo_of_check shared a5 (by rw [lengths_ok.2.2.2.2.1]; omega) (beyond_ok a4 a5 a6) h3 hj ?_
    exact le_rfl

theorem lower_step (j : ℕ) (w : List (Fin 4)) (hne : w ≠ []) (hg : Good w) :
    lowF D lower w j * W (Fin 4) j ≤ F w j ∨ LoStep ((B:ℝ)/D) (rat B D) (lowF D lower) (hiF D upper)
      j w :=
  linked_step link_ok lowerAll_ok j w hne hg

theorem rat_le (k : ℕ) : rat B D k ≤ (B:ℝ)/D := by
  by_cases h : 1 ≤ k ∧ k ≤ 10
  · unfold rat; rw [if_pos h]
    have h1 := (firstW_bounds k (by omega)).2 h.1
    rw [firstW_eq _ (by omega), firstW_eq _ (by omega)] at h1
    have h2 : (0:ℝ) < W (Fin 4) k := by exact_mod_cast W_pos10 k h.2
    rw [div_le_div_iff₀ h2 (by exact_mod_cast D_pos)]
    exact_mod_cast h1
  · unfold rat; rw [if_neg h]

/-- The tables are correct, and the ratios hold, for every length. -/
theorem tables_sound (k : ℕ) :
    (1 ≤ k → RatioLo (Fin 4) (rat A D) k ∧ RatioHi (Fin 4) (rat B D) k) ∧
      LoValid (Fin 4) (lowF D lower) k ∧ HiValid (Fin 4) (hiF D upper) k := by
  have hD : (0:ℝ) < D := by exact_mod_cast D_pos
  have hB : (0:ℝ) < B := by norm_num [B]
  refine table_sound (x₀ := (B:ℝ)/D) (by positivity) (by norm_num [B, D]) (rat_nonneg _ _)
    (rat_nonneg _ _)
    rat_le (fun i => ?_) (fun j w hne hg => ?_) lower_step k
  · rcases Nat.lt_or_ge i 10 with h | h
    · left
      have h2 : (W (Fin 4) (i+1) : ℝ) ≠ 0 := by exact_mod_cast (W_pos10 (i+1) (by omega)).ne'
      unfold RatioLo RatioHi rat
      rw [if_pos (by omega), if_pos (by omega), div_mul_cancel₀ _ h2]
      exact ⟨le_rfl, le_rfl⟩
    · right
      exact grow_of_check growData growth_ok h (rat_beyond _ _ (by omega))
        (rat_beyond _ _ (by omega))
  · exact upper_of_check D_pos lowerData upper_shape shared.htop.2.2 upper_ok j w hne hg

/-- Further lower entries, checked with the same upper entries, are correct as well. -/
theorem lower_of_link {L : Trie} {ls : List (List (ℕ × ℕ × ℕ × ℕ))}
    (hlink : linkOk D (L.flat 0 0 []) ls.flatten = true)
    (hall : ∀ l ∈ ls, lowerOk l = true) (k : ℕ) (w : List (Fin 4)) (hne : w ≠ []) (hg : Good w) :
    lowF D L w k * W (Fin 4) k ≤ F w k := by
  rcases linked_step hlink hall k w hne hg with h | h
  · exact h
  · exact lo_step (by norm_num [B, D]) (by norm_num [B, D]) h hg (rat_nonneg _ _) rat_le
      (fun j h1 _ => ((tables_sound j).1 h1).2)
      fun j _ => (tables_sound j).2.2

end Data

end LargeLists.Check
