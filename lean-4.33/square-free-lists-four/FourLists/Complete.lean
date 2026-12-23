module

public import FourLists.Kills

/-!
# All kills have one of two forms

Let `h` be square-free with last letter `l` and length `n`. A kill `p` is `c s c`, where `s` is an
end of `h` with at least two letters and `l c` is square-free, or it is read off from `h` itself:
an end of `h` with `a` letters has period `P < a`, and `p` continues it to a square. So a list
generated from these two forms contains every kill.
-/

public section

namespace LargeLists

variable {β : Type}

theorem kill_form {x p : List β} {l : β} (hk : Kill (x ++ [l]) l p) :
    (∃ (c : List β) (a : ℕ), 2 ≤ a ∧ a ≤ (x ++ [l]).length ∧ Good ([l] ++ c) ∧
      p = c ++ (x ++ [l]).drop ((x ++ [l]).length - a) ++ c) ∨
    (∃ P a : ℕ, 1 ≤ P ∧ P < a ∧ a ≤ (x ++ [l]).length ∧ a < 2*P ∧
      ((x ++ [l]).drop ((x ++ [l]).length - a)).take (a-P) =
        (x ++ [l]).drop ((x ++ [l]).length - (a-P)) ∧
      p = ((x ++ [l]).drop ((x ++ [l]).length - P)).take (2*P-a)) := by
  obtain ⟨h, hh⟩ : ∃ h, h = x ++ [l] := ⟨_, rfl⟩
  rw [← hh] at hk ⊢
  obtain ⟨k1, k2, k3, k4⟩ := hk
  have hn : h.length = x.length + 1 := by simp [hh]
  have hp := List.length_pos_iff.mpr k1
  obtain ⟨st, P, hsq⟩ := not_good k3
  have c3 := hsq.2.1
  rw [List.length_append] at c3
  have c1 : st + 2*P = h.length + p.length := by
    by_contra hc
    apply not_good_take hsq (L := h.length + (p.length-1)) (by omega)
    rwa [List.take_length_add_append, ← List.dropLast_eq_take]
  have c2 : st + 1 < h.length := by
    by_contra hc
    apply not_good_drop hsq (t := x.length) (by omega)
    rwa [hh, List.append_assoc, List.drop_left]
  have hP := hsq.1
  by_cases c4 : h.length ≤ st + P
  · left
    obtain ⟨d1, d2, d3⟩ := cen_of_sq hsq (by omega) c4
    set a := h.length - st with ha
    set m := P - a with hm
    refine ⟨p.take m, a, by omega, by omega, ?_, ?_⟩
    · rw [← List.take_append_drop m p, ← List.append_assoc] at k2
      exact k2.left
    · have l1 : (p.take m).length = m := by rw [List.length_take]; omega
      have l2 : (h.drop (h.length - a)).length = a := by rw [List.length_drop]; omega
      apply List.ext_getElem?
      intro i
      rcases Nat.lt_or_ge i m with e | e
      · rw [List.append_assoc, List.getElem?_append_left (by omega), List.getElem?_take_of_lt e]
      · rcases Nat.lt_or_ge i (m+a) with f | f
        · rw [List.append_assoc, List.getElem?_append_right (by omega),
            List.getElem?_append_left (by omega), l1, List.getElem?_drop, ← d3 (i-m) (by omega)]
          congr 1; omega
        · have l3 : (p.take m ++ h.drop (h.length - a)).length = m + a := by
            rw [List.length_append, l1, l2]
          obtain ⟨j, rfl⟩ : ∃ j, i = m + a + j := ⟨i - (m+a), by omega⟩
          rw [List.getElem?_append_right (by rw [l3]; omega), l3, Nat.add_sub_cancel_left]
          rcases Nat.lt_or_ge j m with g | g
          · rw [List.getElem?_take_of_lt g]
            exact (d2 j g).symm
          · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
  · right
    have s := hsq.2.2
    refine ⟨P, h.length - st, hP, by omega, by omega, by omega, ?_, ?_⟩
    · apply List.ext_getElem?
      intro i
      rw [List.getElem?_drop]
      rcases Nat.lt_or_ge i (h.length - st - P) with e | e
      · rw [List.getElem?_take_of_lt e, List.getElem?_drop]
        have := s i (by omega)
        rw [List.getElem?_append_left (by omega), List.getElem?_append_left (by omega)] at this
        rw [show h.length - (h.length - st) + i = st + i by omega, this]; congr 1; omega
      · rw [List.getElem?_eq_none (by rw [List.length_take]; omega),
          List.getElem?_eq_none (by omega)]
    · apply List.ext_getElem?
      intro i
      rcases Nat.lt_or_ge i p.length with e | e
      · have := s (h.length - P + i - st) (by omega)
        rw [show st + (h.length - P + i - st) = h.length - P + i by omega,
          show st + P + (h.length - P + i - st) = h.length + i by omega,
          List.getElem?_append_left (by omega), List.getElem?_append_right (by omega),
          Nat.add_sub_cancel_left] at this
        rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop, this]
      · rw [List.getElem?_eq_none (by omega),
          List.getElem?_eq_none (by rw [List.length_take]; omega)]

end LargeLists
