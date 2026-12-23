module

public import FourLists.Counts

/-! # The nodes of a trie as a list -/

public section

namespace LargeLists.Check

open LargeLists

theorem mem_flat_rest : ∀ (T : Trie) (x n : ℕ) (r : List (ℕ × ℕ × ℕ)), ∀ y ∈ r, y ∈ T.flat x n r
  | .nil, _, _, _, _, h => h
  | .node v a b c d, x, n, r, y, h => by
    have h1 := mem_flat_rest a x (n+1) _ y (mem_flat_rest b (Nat.add x (shl 1 n)) (n+1) _ y
      (mem_flat_rest c (Nat.add x (shl 2 n)) (n+1) _ y
        (mem_flat_rest d (Nat.add x (shl 3 n)) (n+1) r y h)))
    unfold Trie.flat
    simp only
    split
    · exact h1
    · exact List.mem_cons_of_mem _ h1

theorem mem_flat : ∀ (t : List ℕ) (T : Trie) (x n : ℕ) (r : List (ℕ × ℕ × ℕ)), Trie.find t T ≠ 0 →
    (x + 4^n * Nat.ofDigits 4 t, n + t.length, Trie.find t T) ∈ T.flat x n r
  | t, .nil, _, _, _, h => absurd (find_nil t) h
  | [], .node v a b c d, x, n, r, h => by
    have h : v ≠ 0 := h
    have h1 : Nat.beq v 0 = false := by
      rw [← Bool.not_eq_true]; exact fun hc => h (Nat.eq_of_beq_eq_true hc)
    unfold Trie.flat
    simp only [h1]
    simp [Trie.find]
  | y :: t, .node v a b c d, x, n, r, h => by
    have hy := find_lt _ _ h y (by simp)
    have key : ∀ (S : Trie) (z : ℕ) (r : List (ℕ × ℕ × ℕ)), z = x + y * 4^n → Trie.find t S ≠ 0 →
        (x + 4^n * Nat.ofDigits 4 (y :: t), n + (y :: t).length, Trie.find t S) ∈ S.flat z
          (Nat.succ n) r := by
      intro S z r hz hS
      have := mem_flat t S z (n+1) r hS
      rw [hz] at this
      rw [Nat.ofDigits_cons, List.length_cons]
      convert this using 2
      · rw [pow_succ]; ring
      · congr 1; ring
    have hs : ∀ i, Nat.add x (shl i n) = x + i * 4^n := fun i => by rw [shl_eq]; rfl
    unfold Trie.flat
    simp only
    have main : (x + 4^n * Nat.ofDigits 4 (y :: t), n + (y :: t).length,
      Trie.find (y :: t) (.node v a b c d)) ∈
        a.flat x (Nat.succ n) (b.flat (Nat.add x (shl 1 n)) (Nat.succ n)
          (c.flat (Nat.add x (shl 2 n)) (Nat.succ n)
            (d.flat (Nat.add x (shl 3 n)) (Nat.succ n) r))) := by
      interval_cases y
      · exact key a _ _ (by simp) h
      · exact mem_flat_rest _ _ _ _ _ (key b _ _ (hs 1) h)
      · exact mem_flat_rest _ _ _ _ _ (mem_flat_rest _ _ _ _ _ (key c _ _ (hs 2) h))
      · exact mem_flat_rest _ _ _ _ _ (mem_flat_rest _ _ _ _ _
          (mem_flat_rest _ _ _ _ _ (key d _ _ (hs 3) h)))
    split
    · exact main
    · exact List.mem_cons_of_mem _ main

theorem link_spec {D : ℕ} : ∀ (l : List (ℕ × ℕ × ℕ)) (m : List (ℕ × ℕ × ℕ × ℕ)), linkOk D l m =
    true →
    ∀ y ∈ l, ∃ M, (y.1, y.2.1, y.2.2, M) ∈ m ∧ entryOk D y.1 y.2.1 y.2.2 M = true
  | [], _, _, _, hy => by simp at hy
  | (x, n, v) :: l, [], h, _, _ => by simp [linkOk] at h
  | (x, n, v) :: l, (y, k, u, M) :: m, h, z, hz => by
    unfold linkOk at h
    simp only at h
    split at h
    · rename_i h1
      simp only [Bool.and_eq_true] at h1
      obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h1
      rcases List.mem_cons.mp hz with rfl | hz
      · refine ⟨M, ?_, h4⟩
        rw [Nat.eq_of_beq_eq_true h1, Nat.eq_of_beq_eq_true h2, Nat.eq_of_beq_eq_true h3]
        exact List.mem_cons_self
      · obtain ⟨M', a1, a2⟩ := link_spec l m h z hz
        exact ⟨M', List.mem_cons_of_mem _ a1, a2⟩
    · cases h

/-- A word with a nonzero lower entry is in the list of checked entries. -/
theorem entry_of_link {D : ℕ} {L : Trie} {m : List (ℕ × ℕ × ℕ × ℕ)}
    (h : linkOk D (L.flat 0 0 []) m = true)
    {w : List (Fin 4)} (hw : Trie.find (code w) L ≠ 0) :
    ∃ M, (enc w, w.length, Trie.find (code w) L, M) ∈ m ∧
      entryOk D (enc w) w.length (Trie.find (code w) L) M = true := by
  have h1 := mem_flat (code w) L 0 0 [] hw
  rw [pow_zero, one_mul, Nat.zero_add, Nat.zero_add, code_length] at h1
  exact link_spec _ _ h _ h1

end LargeLists.Check
