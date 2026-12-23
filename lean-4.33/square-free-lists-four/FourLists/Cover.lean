module

public import FourLists.CheckGap
public import FourLists.Pairs

/-!
# Every type is listed

`cover`: if `coverOk` returns `true`, a square-free word with three different letters is a listed
word up to names, or none of its letters can follow it.
-/

public section

namespace LargeLists.Check

open LargeLists
open scoped Classical

theorem Seen.card {S seen : List (Fin 4)} (h : Seen S seen) : seen.length = S.toFinset.card := by
  rw [← List.toFinset_card_of_nodup h.nodup]
  congr 1
  ext a; simp [h.mem]

theorem names_inj {r T : List ℕ} (h : ∀ x ∈ r, x ∈ T) : ∀ x ∈ r, ∀ y ∈ r, idx x T = idx y T → x =
    y := by
  intro x hx y hy hxy
  have h1 := idx_get x T (h x hx)
  have h2 := idx_get y T (h y hy)
  rw [hxy, h2] at h1
  exact (Option.some.inj h1).symm

theorem key_eq (S : List (Fin 4)) : key S.length (enc S) =
    (names (S.map Fin.val) []).map Nat.succ := by
  unfold key
  rw [lets_enc _ _ le_rfl, List.take_of_length_le (by rw [code_length])]
  unfold code
  rw [List.reverse_reverse]

/-- The key is the word up to names; 0 keeps its name. -/
theorem key_word {S : List (Fin 4)} (h0 : (0 : Fin 4) ∉ S) (h4 : ∀ a ∈ key S.length (enc S), a < 4)
    :
    ∃ e : Fin 4 → Fin 4, e 0 = 0 ∧ (∀ a ∈ 0 :: S, ∀ b ∈ 0 :: S, e a = e b → a = b) ∧
      (S.map e).map Fin.val = key S.length (enc S) := by
  rw [key_eq] at h4 ⊢
  obtain ⟨T, _, _, h1, h2⟩ := names_spec (S.map Fin.val) [] List.nodup_nil
  rw [h1, List.map_map, List.map_map] at h4 ⊢
  let e : Fin 4 → Fin 4 := fun a => if a = 0 then 0 else Fin.ofNat 4 (idx a.val T + 1)
  have hv : ∀ a ∈ S, (e a).val = idx a.val T + 1 := by
    intro a ha
    have : a ≠ 0 := by rintro rfl; exact h0 ha
    simp only [e, if_neg this]
    exact Nat.mod_eq_of_lt (h4 _ (List.mem_map_of_mem ha))
  have he0 : e 0 = 0 := by simp [e]
  refine ⟨e, he0, ?_, ?_⟩
  · intro a ha b hb hab
    have hab := congrArg Fin.val hab
    rcases List.mem_cons.mp ha with rfl | ha <;> rcases List.mem_cons.mp hb with rfl | hb
    · rfl
    · rw [he0, hv b hb] at hab; simp at hab
    · rw [he0, hv a ha] at hab; simp at hab
    · rw [hv a ha, hv b hb] at hab
      exact Fin.ext (names_inj h2 _ (List.mem_map_of_mem ha) _ (List.mem_map_of_mem hb) (by omega))
  · rw [List.map_map]
    apply List.map_congr_left
    intro a ha
    exact hv a ha

theorem isLive_false {S : List (Fin 4)} (h : isLive S.length (enc S) = false) {y : Fin 4}
    (hy : y ≠ 0) :
    ¬ Good (S ++ [y]) := by
  have h1 : ∀ a ∈ [1, 2, 3], sqIn (Nat.add (Nat.mul 4 (enc S)) a) (Nat.succ S.length) steps =
    true := by
    intro a ha
    unfold isLive at h
    have := List.any_eq_false.mp h a ha
    simpa using this
  refine sqIn_sound (enc_snoc S y).symm (by simp) (h1 y.val ?_)
  have := y.isLt
  have : y.val ≠ 0 := fun h => hy (Fin.ext h)
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  omega

theorem coverOk_spec {ks : List (List ℕ)} : ∀ (k n : ℕ) (ws : Words), HasWords n ws →
    coverOk ks k n ws = true →
    ∀ S : List (Fin 4), n ≤ S.length → S.length < n + k → Good S → 0 ∉ S → S.toFinset.card = 3 →
      ∃ seen, Seen S seen ∧ ((∀ y, y ≠ 0 → ¬ Good (S.map (nm seen) ++ [y])) ∨
        key S.length (enc (S.map (nm seen))) ∈ ks)
  | 0, n, _, _, _, S, h1, h2, _, _, _ => by omega
  | k+1, n, ws, hw, h, S, h1, h2, hg, h0, hc => by
    unfold coverOk at h
    simp only [Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le h1 with h3 | h3
    · obtain ⟨seen, a1, a2⟩ := hw S h3.symm hg h0
      have h4 := List.all_eq_true.mp h.1 _ a2
      have hl : (S.map (nm seen)).length = n := by rw [List.length_map, h3]
      simp only [a1.card, hc, Bool.or_eq_true, Bool.not_eq_true'] at h4
      refine ⟨seen, a1, ?_⟩
      rcases h4 with (h4 | h4) | h4
      · cases h4
      · left
        intro y hy
        rw [← hl] at h4
        exact isLive_false h4 hy
      · right
        rw [← h3]
        exact List.contains_iff_mem.mp h4
    · exact coverOk_spec k (n+1) (longer n ws) (hasWords_succ hw) h.2 S h3 (by omega) hg h0 hc

/-- A word with three different letters and at most nine letters, that some letter `y` of it can
follow, is listed. -/
theorem cover {ks : List (List ℕ)} (h : coverOk ks 9 1 [(1, 2)] = true)
    (h4 : ∀ k ∈ ks, ∀ a ∈ k, a < 4)
    {S : List (Fin 4)} (hl : S.length ≤ 9) (hg : Good S) (h0 : 0 ∉ S) (hc : S.toFinset.card = 3)
    {y : Fin 4} (hy : y ∈ S) (hSy : Good (S ++ [y])) :
    ∃ e : Fin 4 → Fin 4, e 0 = 0 ∧ (∀ a ∈ 0 :: S, ∀ b ∈ 0 :: S, e a = e b → a = b) ∧
      (S.map e).map Fin.val ∈ ks := by
  obtain ⟨seen, h1, h2⟩ := coverOk_spec 9 1 _ hasWords_one h S (List.length_pos_of_mem hy)
    (by omega) hg h0 hc
  have hinj := nm_inj h1
  have hn0 : nm seen 0 = 0 := by unfold nm; rw [if_pos rfl]
  have hne : ∀ a ∈ S, nm seen a ≠ 0 := by
    intro a ha hz
    exact h0 (hinj a (List.mem_cons_of_mem _ ha) 0 List.mem_cons_self (hz.trans hn0.symm) ▸ ha)
  rcases h2 with h2 | h2
  · exfalso
    apply h2 (nm seen y) (hne y hy)
    have e : S.map (nm seen) ++ [nm seen y] = (S ++ [y]).map (nm seen) := by simp
    rw [e]
    have : ∀ a ∈ S ++ [y], a ∈ 0 :: S := by
      intro a ha
      rcases List.mem_append.mp ha with ha | ha
      · exact List.mem_cons_of_mem _ ha
      · rw [List.mem_singleton.mp ha]; exact List.mem_cons_of_mem _ hy
    exact (good_map fun a ha b hb => hinj a (this a ha) b (this b hb)).mpr hSy
  · have hl : S.length = (S.map (nm seen)).length := by rw [List.length_map]
    rw [hl] at h2
    obtain ⟨e, e1, e2, e3⟩ := key_word (S := S.map (nm seen)) (by
      intro hz
      obtain ⟨a, ha, hz⟩ := List.mem_map.mp hz
      exact hne a ha hz) (h4 _ h2)
    have hm : ∀ a ∈ 0 :: S, nm seen a ∈ 0 :: S.map (nm seen) := by
      intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · rw [hn0]; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_map_of_mem ha)
    refine ⟨fun a => e (nm seen a), by simp only [hn0, e1], fun a ha b hb hab => ?_, ?_⟩
    · exact hinj a ha b hb (e2 _ (hm a ha) _ (hm b hb) hab)
    · rw [← e3, List.map_map, List.map_map] at h2
      rw [List.map_map]
      exact h2

end LargeLists.Check
