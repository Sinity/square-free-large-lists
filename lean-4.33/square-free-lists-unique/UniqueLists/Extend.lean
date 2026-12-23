module

public import LargeLists

/-!
# A word ending in a new letter can always be continued

If `c` does not occur in the square-free word `u` and at least four letters are allowed at every later
step, then the number of square-free continuations of `u c` at least doubles with every letter. A square
in a continuation cannot have the new letter `c` in its second half, so a bad last letter is determined by
a shorter continuation and the period.
-/

@[expose] public section

namespace UniqueLists

open Finset LargeLists
open scoped Classical

variable {α : Type} {choices : List α → Finset α} {u : List α} {c : α}

/-- The square-free continuations of `u c` of length `k`. -/
noncomputable def ext (choices : List α → Finset α) (u : List α) (c : α) (k : ℕ) : Finset (List α) :=
  (continuations choices (u ++ [c]) k).filter fun v => Good (u ++ [c] ++ v)

theorem mem_ext {k : ℕ} {v : List α} : v ∈ ext choices u c k ↔
    (v.length = k ∧ Path choices (u ++ [c]) v) ∧ Good (u ++ [c] ++ v) := by
  rw [ext, mem_filter, mem_continuations]

theorem path_take {p v : List α} (h : Path choices p v) (i : ℕ) : Path choices p (v.take i) := by
  intro v₁ a v₂ e
  refine h v₁ a (v₂ ++ v.drop i) ?_
  conv_lhs => rw [← List.take_append_drop i v, e]
  simp

theorem path_append {p v : List α} {a : α} (h : Path choices p v) (ha : a ∈ choices (p ++ v)) :
    Path choices p (v ++ [a]) := by
  intro v₁ b v₂ e
  rcases List.eq_nil_or_concat v₂ with rfl | ⟨t, d, rfl⟩
  · obtain ⟨rfl, h2⟩ := List.append_inj' e rfl
    obtain rfl : a = b := by simpa using h2
    exact ha
  · have e' : v ++ [a] = (v₁ ++ b :: t) ++ [d] := by simpa using e
    exact h v₁ b t (List.append_inj' e' rfl).1

/-- A square completed by the last letter `a` starts its second half after `c`. -/
theorem bad_period (hc : c ∉ u) {v : List α} {a : α} (hg : Good (u ++ [c] ++ v))
    (hb : ¬Good (u ++ [c] ++ v ++ [a])) : ∃ i ≤ v.length,
      Sq (u ++ [c] ++ v ++ [a]) (u.length + 1 + i - (v.length + 1 - i)) (v.length + 1 - i) ∧
      v.length + 1 - i ≤ u.length + 1 + i := by
  obtain ⟨s, p, hp, hl, he⟩ := not_good hb
  have hlen : (u ++ [c] ++ v ++ [a]).length = u.length + 1 + v.length + 1 := by
    simp only [List.length_append, List.length_singleton]
  have hlen' : (u ++ [c] ++ v).length = u.length + 1 + v.length := by
    simp only [List.length_append, List.length_singleton]
  rw [hlen] at hl
  have hend : s + 2 * p = u.length + 1 + v.length + 1 := by
    by_contra hne
    refine (good_iff _).mp hg s p ⟨hp, by omega, fun i hi => ?_⟩
    have := he i hi
    rwa [List.getElem?_append_left (l₁ := u ++ [c] ++ v) (by omega),
      List.getElem?_append_left (l₁ := u ++ [c] ++ v) (by omega)] at this
  have hs : u.length + 1 ≤ s + p := by
    by_contra hne
    have h1 := he (u.length - (s + p)) (by omega)
    rw [show s + p + (u.length - (s + p)) = u.length by omega] at h1
    have h2 : (u ++ [c] ++ v ++ [a])[u.length]? = some c := by simp
    have h3 : (u ++ [c] ++ v ++ [a])[s + (u.length - (s + p))]? =
        u[s + (u.length - (s + p))]? := by
      rw [List.append_assoc, List.append_assoc, List.getElem?_append_left (by omega)]
    rw [h2, h3] at h1
    exact hc (List.mem_of_getElem? h1)
  refine ⟨s + p - (u.length + 1), by omega, ?_, by omega⟩
  rw [show v.length + 1 - (s + p - (u.length + 1)) = p by omega,
    show u.length + 1 + (s + p - (u.length + 1)) - p = s by omega]
  exact ⟨hp, by rw [hlen]; exact hl, he⟩

/-- A word is determined by its beginning and the period of a square at its end. -/
theorem square_determined {w w' : List α} (hl : w.length = w'.length) {s p : ℕ}
    (h : Sq w s p) (h' : Sq w' s p) (hs : s + 2 * p = w.length)
    (ht : w.take (s + p) = w'.take (s + p)) : w = w' := by
  have key : ∀ i < s + p, w[i]? = w'[i]? := fun i hi => by
    have := congrArg (fun l => l[i]?) ht
    simpa [List.getElem?_take, hi] using this
  apply List.ext_getElem?
  intro i
  rcases Nat.lt_or_ge i (s + p) with hi | hi
  · exact key i hi
  · rcases Nat.lt_or_ge i (s + 2 * p) with hi' | hi'
    · have e1 := h.2.2 (i - (s + p)) (by omega)
      have e2 := h'.2.2 (i - (s + p)) (by omega)
      rw [show s + p + (i - (s + p)) = i by omega] at e1 e2
      rw [← e1, ← e2]
      exact key _ (by omega)
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

theorem ext_step (hc : c ∉ u) (k : ℕ)
    (h4 : ∀ v : List α, v.length = k → 4 ≤ (choices (u ++ [c] ++ v)).card) :
    4 * (ext choices u c k).card ≤
      (ext choices u c (k + 1)).card + ∑ i ∈ range (k + 1), (ext choices u c i).card := by
  let T : Finset (Σ _ : List α, α) := (ext choices u c k).sigma fun v => choices (u ++ [c] ++ v)
  have hT : 4 * (ext choices u c k).card ≤ T.card := by
    rw [card_sigma, mul_comm, ← smul_eq_mul]
    exact card_nsmul_le_sum _ _ _ fun v hv => h4 v (mem_ext.mp hv).1.1
  let w : (Σ _ : List α, α) → List α := fun z => u ++ [c] ++ z.1 ++ [z.2]
  have hw : ∀ z z', w z = w z' → z = z' := by
    rintro ⟨v, a⟩ ⟨v', a'⟩ e
    obtain ⟨e1, e2⟩ := List.append_inj' e rfl
    obtain rfl : v = v' := List.append_cancel_left e1
    obtain rfl : a = a' := by simpa using e2
    rfl
  let B : ℕ → Finset (Σ _ : List α, α) := fun i =>
    T.filter fun z => Sq (w z) (u.length + 1 + i - (k + 1 - i)) (k + 1 - i) ∧
      k + 1 - i ≤ u.length + 1 + i
  have hsub : T ⊆ (T.filter fun z => Good (w z)) ∪ (range (k + 1)).biUnion B := by
    rintro z hz
    rw [mem_union]
    by_cases hg : Good (w z)
    · exact Or.inl (mem_filter.mpr ⟨hz, hg⟩)
    · right
      obtain ⟨⟨h1, h2⟩, h3⟩ := mem_ext.mp (mem_sigma.mp hz).1
      obtain ⟨i, hi, hsq⟩ := bad_period hc h3 hg
      rw [h1] at hi hsq
      exact mem_biUnion.mpr ⟨i, mem_range.mpr (by omega), mem_filter.mpr ⟨hz, hsq⟩⟩
  have hgood : (T.filter fun z => Good (w z)).card ≤ (ext choices u c (k + 1)).card := by
    refine card_le_card_of_injOn (fun z => z.1 ++ [z.2]) ?_ ?_
    · intro z hz
      obtain ⟨hz, hg⟩ := mem_filter.mp (mem_coe.mp hz)
      obtain ⟨hz1, hz2⟩ := mem_sigma.mp hz
      obtain ⟨⟨h1, h2⟩, h3⟩ := mem_ext.mp hz1
      refine mem_coe.mpr (mem_ext.mpr ⟨⟨by simp [h1], path_append h2 hz2⟩, ?_⟩)
      simpa [w] using hg
    · intro z _ z' _ e
      refine hw _ _ ?_
      have e' : z.1 ++ [z.2] = z'.1 ++ [z'.2] := e
      simp only [w, List.append_assoc]
      rw [e']
  have hbad : ∀ i ∈ range (k + 1), (B i).card ≤ (ext choices u c i).card := by
    intro i hi
    have hi := mem_range.mp hi
    refine card_le_card_of_injOn (fun z => z.1.take i) ?_ ?_
    · intro z hz
      obtain ⟨hz, -⟩ := mem_filter.mp (mem_coe.mp hz)
      obtain ⟨⟨h1, h2⟩, h3⟩ := mem_ext.mp (mem_sigma.mp hz).1
      refine mem_coe.mpr (mem_ext.mpr ⟨⟨by simp; omega, path_take h2 i⟩, ?_⟩)
      rw [← List.take_append_drop i z.1, ← List.append_assoc] at h3
      exact h3.left
    · intro z hz z' hz' e
      obtain ⟨hz, hs, hle⟩ := mem_filter.mp (mem_coe.mp hz)
      obtain ⟨hz', hs', -⟩ := mem_filter.mp (mem_coe.mp hz')
      have l1 := (mem_ext.mp (mem_sigma.mp hz).1).1.1
      have l2 := (mem_ext.mp (mem_sigma.mp hz').1).1.1
      refine hw _ _ (square_determined (by simp [w, l1, l2]) hs hs' (by simp [w, l1]; omega) ?_)
      have e' : z.1.take i = z'.1.take i := e
      have ht : ∀ y : (Σ _ : List α, α), y.1.length = k →
          (w y).take (u.length + 1 + i - (k + 1 - i) + (k + 1 - i)) = u ++ [c] ++ y.1.take i := by
        intro y _
        rw [show u.length + 1 + i - (k + 1 - i) + (k + 1 - i) = (u ++ [c]).length + i by
          simp; omega]
        simp only [w]
        rw [List.append_assoc (u ++ [c]), List.take_length_add_append,
          List.take_append_of_le_length (by omega)]
      rw [ht z l1, ht z' l2, e']
  calc 4 * (ext choices u c k).card ≤ T.card := hT
    _ ≤ _ := card_le_card hsub
    _ ≤ _ := card_union_le _ _
    _ ≤ _ := Nat.add_le_add hgood (card_biUnion_le.trans (sum_le_sum hbad))

/-- **Continuation.** -/
theorem exists_ext (hu : Good u) (hc : c ∉ u) (n : ℕ)
    (h4 : ∀ v : List α, v.length < n → 4 ≤ (choices (u ++ [c] ++ v)).card) :
    ∃ v : List α, v.length = n ∧ Path choices (u ++ [c]) v ∧ Good (u ++ [c] ++ v) := by
  have key : ∀ k ≤ n, 0 < (ext choices u c k).card ∧
      ∑ i ∈ range (k + 1), (ext choices u c i).card ≤ 2 * (ext choices u c k).card := by
    intro k
    induction k with
    | zero =>
      intro _
      have h0 : [] ∈ ext choices u c 0 := by
        refine mem_ext.mpr ⟨⟨rfl, fun v₁ a v₂ e => by simp at e⟩, ?_⟩
        rw [List.append_nil]
        exact good_insert hu (by simpa using (good_single c).left (w := [])) hc (by simp)
      have := card_pos.mpr ⟨_, h0⟩
      simp only [zero_add, sum_range_one]
      omega
    | succ k ih =>
      intro hk
      obtain ⟨h1, h2⟩ := ih (by omega)
      have h3 := ext_step hc k fun v hv => h4 v (by omega)
      rw [sum_range_succ]
      omega
  obtain ⟨v, hv⟩ := card_pos.mp (key n le_rfl).1
  obtain ⟨⟨h1, h2⟩, h3⟩ := mem_ext.mp hv
  exact ⟨v, h1, h2, h3⟩

theorem good_reverse {w : List α} (h : Good w) : Good w.reverse := by
  intro x v y hv e
  refine h y.reverse v.reverse x.reverse (by simpa using hv) ?_
  have := congrArg List.reverse e
  simpa using this

/-- A square-free word of every positive length over four letters with a given last letter. -/
theorem exists_last {A : Finset α} (hA : 4 ≤ A.card) (y : α) (k : ℕ) :
    ∃ u : List α, u.length = k ∧ (∀ a ∈ u, a ∈ A) ∧ Good (u ++ [y]) := by
  obtain ⟨v, h1, h2, h3⟩ := exists_ext (choices := fun _ => A) (u := []) (c := y)
    (by simpa using (good_single y).left (w := [])) (by simp) k fun _ _ => hA
  refine ⟨v.reverse, by simpa using h1, fun a ha => ?_, ?_⟩
  · obtain ⟨s, t, e⟩ := List.append_of_mem (List.mem_reverse.mp ha)
    exact h2 s a t e
  · have := good_reverse h3
    simpa using this

end UniqueLists
