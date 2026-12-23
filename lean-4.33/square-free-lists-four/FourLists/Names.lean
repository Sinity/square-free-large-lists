module

public import FourLists.Cands
public import FourLists.CheckUpper

/-!
# Lookup up to names

The row found by `look` belongs to a table word that is, up to names, an end of the word looked up.
-/

@[expose] public section

namespace LargeLists.Check

open LargeLists

/-- The word for a list of digits, last letter first. -/
def wd (r : List ℕ) : List (Fin 4) := r.reverse.map (Fin.ofNat 4)

theorem wd_code (w : List (Fin 4)) : wd (code w) = w := by
  unfold wd code
  rw [List.reverse_reverse, List.map_map]
  conv_rhs => rw [← List.map_id w]
  apply List.map_congr_left
  intro a _
  exact Fin.ofNat_val_eq_self a

theorem lets_enc : ∀ (k : ℕ) (w : List (Fin 4)), k ≤ w.length → lets k (enc w) = (code w).take k
  | 0, _, _ => rfl
  | k+1, w, h => by
    obtain ⟨w', a, rfl⟩ : ∃ w' a, w = w' ++ [a] := by
      have hw : w ≠ [] := by rintro rfl; simp at h
      exact ⟨w.dropLast, w.getLast hw, (List.dropLast_append_getLast hw).symm⟩
    have e : enc (w' ++ [a]) = enc w' * 4 + a.val := by rw [enc_append]; simp [enc, code]
    unfold lets
    rw [force_eq, force_eq]
    change enc (w' ++ [a]) % 4 :: lets k (enc (w' ++ [a]) / 4) = _
    have ha := a.isLt
    rw [e, show (enc w' * 4 + a.val) % 4 =
      a.val by omega, show (enc w' * 4 + a.val) / 4 = enc w' by omega,
      lets_enc k w' (by simpa using h), code_append]
    simp [code]

theorem stable_eq {row : ℕ} (h : stable row = true) {j : ℕ} (h1 : 10 ≤ j) (h2 : j ≤ 21) :
    fld row j = fld row 10 := by
  have := List.all_eq_true.mp h (j-10) (List.mem_range.mpr (by omega))
  rw [show 10 + (j-10) = j by omega] at this
  exact Nat.eq_of_beq_eq_true this

theorem Trie.ok_child {T : Trie} (h : T.ok = true) (x : ℕ) : (T.child x).ok = true := by
  cases T with
  | nil => rfl
  | node row a b c d =>
    simp only [Trie.ok, Bool.and_eq_true] at h
    match x with
    | 0 => exact h.1.1.1.2
    | 1 => exact h.1.1.2
    | 2 => exact h.1.2
    | 3 => exact h.2
    | _+4 => rfl

theorem look_ok : ∀ (r : List ℕ) (T : Trie) (seen : List ℕ) (best : ℕ), T.ok = true → best ≠ 0 →
    look r T seen best ≠ 0 ∧ (stable best = true → stable (look r T seen best) = true)
  | [], .nil, _, _, _, h => ⟨h, id⟩
  | [], .node row a b c d, _, _, h, _ => by
    simp only [Trie.ok, Bool.and_eq_true, Bool.not_eq_true'] at h
    exact ⟨fun h0 => (by have := h.1.1.1.1.1; unfold look at h0; rw [h0] at this; cases this),
      fun _ => h.1.1.1.1.2⟩
  | _ :: _, .nil, _, _, _, h => ⟨h, id⟩
  | x :: r, .node row a b c d, seen, _, h, _ => by
    unfold look
    have h1 := h
    simp only [Trie.ok, Bool.and_eq_true, Bool.not_eq_true'] at h1
    obtain ⟨h2, h3⟩ := look_ok r _ (add x seen) row (Trie.ok_child h (idx x seen))
      (fun h0 => by have := h1.1.1.1.1.1; rw [h0] at this; cases this)
    exact ⟨h2, fun _ => h3 h1.1.1.1.1.2⟩

/-! ## Names -/

/-- The row of a table word given backwards, 0 if there is none. -/
def Trie.find : List ℕ → Trie → ℕ
  | [], .nil => 0
  | [], .node row _ _ _ _ => row
  | x :: r, T => Trie.find r (T.child x)

theorem find_nil : ∀ r, Trie.find r .nil = 0
  | [] => rfl
  | _ :: r => find_nil r

theorem add_spec (x : ℕ) : ∀ s : List ℕ, s.Nodup → (add x s).Nodup ∧ s <+: add x s ∧
    (add x s)[idx x s]? = some x ∧ ∀ y ∈ add x s, y = x ∨ y ∈ s
  | [], _ => by simp [add, idx]
  | a :: s, h => by
    unfold add idx
    split
    · rename_i hab
      have := Nat.eq_of_beq_eq_true hab
      subst this
      exact ⟨h, List.prefix_rfl, by simp, fun y hy => Or.inr hy⟩
    · rename_i hab
      have hne : a ≠ x := by
        rintro rfl
        rw [show Nat.beq a a = true from Nat.beq_refl a] at hab; cases hab
      obtain ⟨h1, h2⟩ := List.nodup_cons.mp h
      obtain ⟨b1, b2, b3, b4⟩ := add_spec x s h2
      refine ⟨List.nodup_cons.mpr ⟨fun hc => ?_, b1⟩,
        (List.prefix_cons_inj a).mpr b2, by simpa using b3, ?_⟩
      · rcases b4 a hc with h | h
        · exact hne h
        · exact h1 h
      · intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · right; exact List.mem_cons_self
        · rcases b4 y hy with h | h
          · left; exact h
          · right; exact List.mem_cons_of_mem _ h

/-- The row found is 0, or it is the row of a word `t` whose letters `i` stand for `S[i]`. -/
theorem look_spec : ∀ (r : List ℕ) (T : Trie) (seen : List ℕ) (best : ℕ), seen.Nodup →
    look r T seen best = best ∨ ∃ (t S : List ℕ), S.Nodup ∧ seen <+: S ∧ look r T seen best =
      Trie.find t T ∧
      (∀ i ∈ t, i < S.length) ∧ t.map (fun i => S.getD i 0) <+: r
  | [], .nil, _, _, _ => Or.inl rfl
  | [], .node row _ _ _ _, seen, _, h => Or.inr ⟨[], seen, h, List.prefix_rfl,
    rfl, by simp, by simp⟩
  | _ :: _, .nil, _, _, _ => Or.inl rfl
  | x :: r, .node row a b c d, seen, best, h => by
    obtain ⟨h1, h2, h3, _⟩ := add_spec x seen h
    right
    unfold look
    rcases look_spec r (Trie.child (.node row a b c d) (idx x seen)) (add x seen) row h1 with
      h4 | ⟨t, S, b1, b2, b3, b4, b5⟩
    · exact ⟨[], seen, h, List.prefix_rfl, h4, by simp, by simp⟩
    · refine ⟨idx x seen :: t, S, b1, h2.trans b2, b3, ?_, ?_⟩
      · intro i hi
        rcases List.mem_cons.mp hi with rfl | hi
        · have := (List.getElem?_eq_some_iff.mp h3).1
          exact this.trans_le b2.length_le
        · exact b4 i hi
      · have : S.getD (idx x seen) 0 = x := by
          obtain ⟨t', rfl⟩ := b2
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_left
            (List.getElem?_eq_some_iff.mp h3).1, h3]
          rfl
        rw [List.map_cons, this]
        exact (List.prefix_cons_inj x).mpr b5

theorem find_lt : ∀ (t : List ℕ) (T : Trie), Trie.find t T ≠ 0 → ∀ i ∈ t, i < 4
  | [], _, _, _, hi => by simp at hi
  | x :: t, T, h, i, hi => by
    have hx : x < 4 := by
      by_contra hc
      apply h
      match T, x, hc with
      | .nil, _, _ => exact find_nil t
      | .node _ _ _ _ _, n+4, _ => exact find_nil t
      | .node _ _ _ _ _, 0, hc => omega
      | .node _ _ _ _ _, 1, hc => omega
      | .node _ _ _ _ _, 2, hc => omega
      | .node _ _ _ _ _, 3, hc => omega
    rcases List.mem_cons.mp hi with rfl | hi
    · exact hx
    · exact find_lt t _ h i hi

theorem find_stable : ∀ (r : List ℕ) (T : Trie), T.ok = true → Trie.find r T ≠ 0 →
    stable (Trie.find r T) = true
  | [], .nil, _, h => absurd rfl h
  | [], .node row a b c d, h, _ => by
    simp only [Trie.ok, Bool.and_eq_true] at h
    exact h.1.1.1.1.2
  | x :: r, T, h, h0 => find_stable r (T.child x) (Trie.ok_child h x) h0

/-- **Lookup.** The row found is `best`, or it belongs to a table word that is an end of `s` up to
names. -/
theorem look_sub {T : Trie} {best : ℕ} {s : List (Fin 4)} (h : look (code s) T [] best ≠ 0) :
    look (code s) T [] best = best ∨
      ∃ t : List (Fin 4), Trie.find (code t) T = look (code s) T [] best ∧ Sub t s := by
  rcases look_spec (code s) T [] best List.nodup_nil with h1 | ⟨t, S, h1, _, h3, h4, h5⟩
  · exact Or.inl h1
  right
  have h6 := find_lt t T (h3 ▸ h)
  have hct : code (wd t) = t := by
    unfold code wd
    rw [List.map_map, ← List.map_reverse, List.reverse_reverse]
    conv_rhs => rw [← List.map_id t]
    apply List.map_congr_left
    intro a ha
    exact Nat.mod_eq_of_lt (h6 a ha)
  have hS : ∀ i ∈ t, S.getD i 0 < 4 := by
    intro i hi
    have := h5.subset (List.mem_map_of_mem hi)
    unfold code at this
    rw [List.mem_reverse, List.mem_map] at this
    obtain ⟨a, _, ha⟩ := this
    rw [← ha]; exact a.isLt
  have hmem : ∀ a ∈ wd t, a.val ∈ t := by
    intro a ha
    unfold wd at ha
    rw [List.mem_map] at ha
    obtain ⟨i, hi, rfl⟩ := ha
    rw [List.mem_reverse] at hi
    rw [show (Fin.ofNat 4 i).val = i from Nat.mod_eq_of_lt (h6 i hi)]
    exact hi
  refine ⟨wd t, by rw [hct, h3], fun i => Fin.ofNat 4 (S.getD i.val 0), ?_, ?_⟩
  · intro a ha b hb hab
    have ha' := hmem a ha
    have hb' := hmem b hb
    have := congrArg Fin.val hab
    rw [show (Fin.ofNat 4 (S.getD a.val 0)).val = _ from Nat.mod_eq_of_lt (hS _ ha'),
      show (Fin.ofNat 4 (S.getD b.val 0)).val = _ from Nat.mod_eq_of_lt (hS _ hb')] at this
    have la := h4 _ ha'
    have lb := h4 _ hb'
    rw [List.getD_eq_getElem _ _ la, List.getD_eq_getElem _ _ lb] at this
    exact Fin.ext ((List.Nodup.getElem_inj_iff h1).mp this)
  · obtain ⟨y, hy⟩ := h5
    refine ⟨wd y, ?_⟩
    have e : wd (t.map (fun i => S.getD i 0) ++ y) = s := by rw [hy, wd_code]
    rw [← e]
    unfold wd
    rw [List.reverse_append, List.map_append]
    congr 1
    rw [← List.map_reverse, List.map_map, List.map_map]
    apply List.map_congr_left
    intro i hi
    rw [List.mem_reverse] at hi
    simp only [Function.comp]
    rw [show (Fin.ofNat 4 i).val = i from Nat.mod_eq_of_lt (h6 i hi)]

theorem look_find {T : Trie} {best : ℕ} {s : List (Fin 4)} (h : T.ok = true) (hb : best ≠ 0) :
    look (code s) T [] best = best ∨
      ∃ t : List (Fin 4), Trie.find (code t) T = look (code s) T [] best ∧ Sub t s :=
  look_sub (look_ok (code s) T [] best h hb).1

theorem good_of_sub {t s : List (Fin 4)} (h : Sub t s) (hs : Good s) : Good t := by
  obtain ⟨e, he, x, rfl⟩ := h
  exact (good_map he).mp hs.right

theorem sub_suffix {t s s' : List (Fin 4)} (h : Sub t s') (hs : s' <:+ s) : Sub t s := by
  obtain ⟨e, he, h⟩ := h
  exact ⟨e, he, h.trans hs⟩

end LargeLists.Check
