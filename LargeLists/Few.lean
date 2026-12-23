module

public import LargeLists.Examples

@[expose] public section

/-!
# At most two letters

For `q ≤ 2` there are no square-free words of length four, and up to length three only equal
neighbours matter. So the main inequality holds here too.
-/

namespace LargeLists

open Finset
open scoped Classical

variable {α : Type}

theorem F_eq_zero {β : Type} [Fintype β] {s : List β} {k n : ℕ} (h : F s k = 0) (hn : k ≤ n) :
    F s n = 0 := by
  unfold F at h ⊢
  rw [card_eq_zero, filter_eq_empty_iff] at h ⊢
  intro v hv hg
  rw [mem_wordsOf] at hv
  refine h (x := v.take k) (by rw [mem_wordsOf, List.length_take]; omega) ?_
  rw [← v.take_append_drop k, ← List.append_assoc] at hg
  exact hg.left

theorem good_three {a b c : α} (h1 : a ≠ b) (h2 : b ≠ c) : Good [a, b, c] := by
  rw [good_iff]
  rintro s p ⟨hp, hl, h⟩
  simp only [List.length_cons, List.length_nil] at hl
  obtain rfl : p = 1 := by omega
  have h3 := h 0 (by omega)
  rcases (by omega : s = 0 ∨ s = 1) with rfl | rfl
  · exact h1 (by simpa using h3)
  · exact h2 (by simpa using h3)

theorem countFrom_zero (choices : List α → Finset α) {u : List α} (hu : Good u) :
    countFrom choices u 0 = 1 := by
  unfold countFrom continuations
  rw [filter_singleton, List.append_nil, ite_eq_left hu, card_singleton]

theorem countFrom_child {choices : List α → Finset α} {u : List α} {c : α} (hc : c ∈ choices u)
    (k : ℕ) : countFrom choices (u ++ [c]) k ≤ countFrom choices u (k + 1) := by
  rw [countFrom_succ]
  exact single_le_sum (f := fun c => countFrom choices (u ++ [c]) k) (fun _ _ => Nat.zero_le _) hc

/-- The main inequality for `q ≤ 2`. -/
theorem adaptive_few (q : ℕ) (hq : q ≤ 2) (n : ℕ) (choices : List α → Finset α)
    (h : ∀ u : List α, u.length < n → (choices u).card = q) :
    F ([] : List (Fin q)) n ≤ countFrom choices [] n := by
  have first (k : ℕ) (hn : n = k + 1) (hk : ∀ c, 1 ≤ countFrom choices [c] k) :
      q ≤ countFrom choices [] n := by
    rw [hn, countFrom_succ, ← h [] (by simp [hn]), card_eq_sum_ones]
    exact sum_le_sum fun c _ => hk c
  have one (c : α) : 1 ≤ countFrom choices [c] 0 := (countFrom_zero _ (good_single c)).ge
  have other (h2 : q = 2) (u : List α) (hu : u.length < n) (b : α) : ∃ c ∈ choices u, b ≠ c := by
    obtain ⟨c, hc, hne⟩ := exists_mem_ne (by rw [h u hu, h2]; norm_num) b
    exact ⟨c, hc, hne.symm⟩
  have zero {m : ℕ} (hz : F ([] : List (Fin q)) m = 0) (hm : m ≤ n) :
      F ([] : List (Fin q)) n ≤ countFrom choices [] n := (F_eq_zero hz hm).trans_le (Nat.zero_le _)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hg : ∀ {β : Type}, Good ([] : List β) := by
      intro β x u y hu e
      simp_all
    rw [countFrom_zero _ hg, F_zero, ite_eq_left hg]
  rcases (by omega : q = 0 ∨ q = 1 ∨ q = 2) with rfl | rfl | rfl
  · exact zero (F_eq (by decide +kernel)) hn
  · rcases (by omega : n = 1 ∨ 2 ≤ n) with rfl | hn
    · exact (F_eq (by decide +kernel)).trans_le (first 0 rfl one)
    · exact zero (F_eq (by decide +kernel)) hn
  · rcases (by omega : n = 1 ∨ n = 2 ∨ n = 3 ∨ 4 ≤ n) with rfl | rfl | rfl | hn
    · exact (F_eq (by decide +kernel)).trans_le (first 0 rfl one)
    · refine (F_eq (by decide +kernel)).trans_le (first 1 rfl fun a => ?_)
      obtain ⟨b, hb, hab⟩ := other rfl [a] (by simp) a
      refine le_trans ?_ (countFrom_child hb 0)
      exact (countFrom_zero _ (Good.left (y := [a]) (good_three hab hab.symm))).ge
    · refine (F_eq (by decide +kernel)).trans_le (first 2 rfl fun a => ?_)
      obtain ⟨b, hb, hab⟩ := other rfl [a] (by simp) a
      obtain ⟨c, hc, hbc⟩ := other rfl [a, b] (by simp) b
      refine le_trans ?_ ((countFrom_child (u := [a, b]) hc 0).trans (countFrom_child hb 1))
      exact (countFrom_zero _ (good_three hab hbc)).ge
    · exact zero (F_eq (by decide +kernel)) hn

end LargeLists
