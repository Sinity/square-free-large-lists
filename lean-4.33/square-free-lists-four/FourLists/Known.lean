module

public import FourLists.Exchange
public import FourLists.Table

/-!
# Words of which only the end is known, without a new letter

`F_known` compares `F (V ++ [l])` with `F (x ++ V ++ [l])`. The squares that begin in `x` and have
`l` in the first half cost the same as in `F_long`. If `l` lies in the second half, the period
determines the next letters; `Q` lists the possible periods with a number of letters that are
determined. Words that begin with an element of `T` may be given up at once.
-/

@[expose] public section

namespace LargeLists

open Finset
open scoped Classical

variable {β : Type} [Fintype β] [Inhabited β]

/-- The first `e` letters after `h` repeat what stands `P` places before. -/
def Repeats (h v : List β) (P e : ℕ) : Prop :=
  P ≤ h.length ∧ 1 ≤ P ∧ e ≤ v.length ∧ ∀ i < e, (h ++ v)[h.length + i]? =
    (h ++ v)[h.length + i - P]?

omit [Fintype β] [Inhabited β] in
theorem repeats_unique {h v v' : List β} {P e : ℕ} (a : Repeats h v P e) (b : Repeats h v' P e) :
    ∀ i < e, v[i]? = v'[i]? := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi
    have h1 := a.2.2.2 i hi
    have h2 := b.2.2.2 i hi
    have hP := a.1
    have hP1 := a.2.1
    rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left] at h1 h2
    rw [h1, h2]
    rcases Nat.lt_or_ge (h.length + i - P) h.length with c | c
    · rw [List.getElem?_append_left c, List.getElem?_append_left c]
    · rw [List.getElem?_append_right c, List.getElem?_append_right c]
      exact ih _ (by omega) (by omega)

theorem repeats_count {h : List β} {l : β} {k P e : ℕ} (S : Finset (List β))
    (hS : ∀ v ∈ S, v.length = k ∧ Good ([l] ++ v) ∧ Repeats h v P e) : S.card ≤ W β (k - e) := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨v₀, hv₀⟩
  · simp
  obtain ⟨b1, b2, b3⟩ := hS v₀ hv₀
  -- the letter before the free part
  obtain ⟨y, t, hy⟩ : ∃ y t, [l] ++ v₀.take e = t ++ [y] :=
    ⟨([l] ++ v₀.take e).getLast (by simp), _, (List.dropLast_append_getLast _).symm⟩
  have htake : ∀ v ∈ S, v.take e = v₀.take e := by
    intro v hv
    obtain ⟨_, _, c3⟩ := hS v hv
    apply List.ext_getElem?
    intro i
    rcases Nat.lt_or_ge i e with c | c
    · rw [List.getElem?_take_of_lt c, List.getElem?_take_of_lt c]
      exact repeats_unique c3 b3 i c
    · rw [List.getElem?_eq_none (by rw [List.length_take]; omega),
        List.getElem?_eq_none (by rw [List.length_take]; omega)]
  rw [← F_single y (k-e)]
  apply card_le_card_of_injOn (List.drop e)
  · intro v hv
    obtain ⟨c1, c2, _⟩ := hS v hv
    refine mem_coe.mpr (mem_filter.mpr ⟨by rw [mem_wordsOf, List.length_drop, c1], ?_⟩)
    rw [← List.take_append_drop e v, htake v hv, ← List.append_assoc, hy, List.append_assoc] at c2
    exact c2.right
  · intro v hv v' hv' h
    have h : v.drop e = v'.drop e := h
    rw [← List.take_append_drop e v, ← List.take_append_drop e v', htake v hv, htake v' hv', h]

theorem F_known {x V : List β} {l : β} (k : ℕ) (Q : Finset (ℕ × ℕ)) (T : Finset (List β))
    (hQ : ∀ v : List β, v.length = k → Good (V ++ [l] ++ v) → ∀ st p, Sq (x ++ V ++ [l] ++ v) st p →
      st < x.length →
      st + p < (x ++ V ++ [l]).length →
        (∃ e, (p, e) ∈ Q ∧ (x ++ V ++ [l]).length + e ≤ st + 2*p) ∨ ∃ c ∈ T, c <+: v) :
    F (V ++ [l]) k ≤ F (x ++ V ++ [l]) k +
      ∑ y ∈ pairs (V.length+2) ((x ++ V).length+1) 0 k, W β (k - (y.1 + y.2)) +
      ∑ y ∈ Q.filter (fun y => y.2 ≤ k), W β (k - y.2) + ∑ c ∈ T, Fp [l] c k := by
  set S := x ++ V with hSdef
  have hSl : S.length = x.length + V.length := by simp [hSdef]
  have hl : (S ++ [l]).length = S.length + 1 := by simp
  set X := (wordsOf β k).filter fun v => Good (V ++ [l] ++ v) with hX
  set Y := (wordsOf β k).filter fun v => Good (S ++ [l] ++ v) with hY
  let D : ℕ × ℕ → Finset (List β) := fun y => (X \ Y).filter fun v => Cen (S ++ [l]) v y.1 y.2
  let R : ℕ × ℕ → Finset (List β) := fun y => (X \ Y).filter fun v => Repeats (S ++ [l]) v y.1 y.2
  let U : List β → Finset (List β) := fun c => (wordsOf β k).filter fun v => Good ([l] ++ v) ∧ c <+:
    v
  have good : ∀ v ∈ X \ Y, v.length = k ∧ Good ([l] ++ v) := by
    intro v hv
    obtain ⟨a3, a4⟩ := mem_filter.mp (mem_sdiff.mp hv).1
    rw [List.append_assoc] at a4
    exact ⟨mem_wordsOf.mp a3, a4.right⟩
  have hsub : X \ Y ⊆ (pairs (V.length+2) (S.length+1) 0 k).biUnion D ∪
      (Q.filter fun y => y.2 ≤ k).biUnion R ∪ T.biUnion U := by
    intro v hv
    obtain ⟨h1, h2⟩ := mem_sdiff.mp hv
    obtain ⟨h3, h4⟩ := mem_filter.mp h1
    have h5 : ¬ Good (S ++ [l] ++ v) := fun h => h2 (mem_filter.mpr ⟨h3, h⟩)
    rw [mem_wordsOf] at h3
    obtain ⟨st, p, hsq⟩ := not_good h5
    have c1 : st < x.length := by
      by_contra hc
      apply not_good_drop hsq (t := x.length) (by omega)
      rwa [hSdef, List.append_assoc, List.append_assoc, List.drop_left, ← List.append_assoc]
    have c3 := hsq.2.1
    rw [List.length_append, hl] at c3
    have hp := hsq.1
    rcases Nat.lt_or_ge (st + p) (S ++ [l]).length with c2 | c2
    · rcases hQ v h3 h4 st p hsq c1 c2 with ⟨e, d1, d2⟩ | ⟨c, d1, d2⟩
      swap
      · exact mem_union_right _ (mem_biUnion.mpr ⟨c, d1,
          mem_filter.mpr ⟨by rw [mem_wordsOf]; exact h3, (good v hv).2, d2⟩⟩)
      refine mem_union_left _ (mem_union_right _
        (mem_biUnion.mpr ⟨(p, e), mem_filter.mpr ⟨d1, by simp only; omega⟩,
        mem_filter.mpr ⟨hv, by omega, hp, by omega, fun i hi => ?_⟩⟩))
      have h6 := hsq.2.2 ((S ++ [l]).length + i - p - st) (by omega)
      rw [show st + ((S ++ [l]).length + i - p - st) = (S ++ [l]).length + i - p by omega,
        show st + p + ((S ++ [l]).length + i - p - st) = (S ++ [l]).length + i by omega] at h6
      exact h6.symm
    · refine mem_union_left _ (mem_union_left _
        (mem_biUnion.mpr ⟨(p - ((S ++ [l]).length - st), (S ++ [l]).length - st), ?_,
        mem_filter.mpr ⟨hv, cen_of_sq hsq (by omega) (by omega)⟩⟩))
      simp only [pairs, mem_filter, mem_product, mem_range, mem_Icc]
      omega
  have hloss : (X \ Y).card ≤ ∑ y ∈ pairs (V.length+2) (S.length+1) 0 k, W β (k - (y.1 + y.2)) +
      ∑ y ∈ Q.filter (fun y => y.2 ≤ k), W β (k - y.2) + ∑ c ∈ T, Fp [l] c k := by
    refine (card_le_card hsub).trans ((card_union_le _ _).trans
      (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add
      (card_biUnion_le.trans (sum_le_sum fun y hy => ?_))
        (card_biUnion_le.trans (sum_le_sum fun y _ => ?_))))
      (card_biUnion_le.trans (sum_le_sum fun c _ => (card_prefix [l] c k).le))))
    · simp only [pairs, mem_filter, mem_product, mem_range, mem_Icc] at hy
      apply cen_count (x := S) (l := l) _ (by omega)
      intro v hv
      obtain ⟨a1, a2⟩ := mem_filter.mp hv
      exact ⟨(good v a1).1, (good v a1).2, a2⟩
    · apply repeats_count (h := S ++ [l]) (l := l) (P := y.1)
      intro v hv
      obtain ⟨a1, a2⟩ := mem_filter.mp hv
      exact ⟨(good v a1).1, (good v a1).2, a2⟩
  have h1 : X.card ≤ Y.card + (X \ Y).card := by
    have := card_le_card (show X ⊆ Y ∪ (X \ Y) by
      intro v hv
      by_cases h : v ∈ Y
      · exact mem_union_left _ h
      · exact mem_union_right _ (mem_sdiff.mpr ⟨hv, h⟩))
    exact this.trans (card_union_le _ _)
  have h2 := h1.trans (Nat.add_le_add_left hloss _)
  rw [← add_assoc, ← add_assoc] at h2
  exact h2

omit [Inhabited β] in
/-- **Gap for the letter that is not new.** `h` ends in `s`. If `h c` has a square for each `c` in
`C`, and no word of `C` begins another, then the continuations of `s c` are lost after `h`. -/
theorem gap_words (x s : List β) (k : ℕ) (C : Finset (List β)) (h1 : ∀ c ∈ C, ¬ Good (x ++ s ++ c))
    (h2 : ∀ c ∈ C, ∀ c' ∈ C, c <+: c' → c = c') :
    F (x ++ s) k + ∑ c ∈ C, Fp s c k ≤ F s k := by
  have a := hit_ge s k (fun v => Good (x ++ s ++ v)) C (by
    rintro c hc v ⟨t, rfl⟩ h
    rw [← List.append_assoc] at h
    exact h1 c hc h.left) h2
  have b : F s k = F (x ++ s) k + ((wordsOf β k).filter fun v => Good (s ++ v) ∧
    ¬ Good (x ++ s ++ v)).card := by
    unfold F
    rw [← card_filter_add_card_filter_not (s := (wordsOf β k).filter fun v => Good (s ++ v))
      (fun v => Good (x ++ s ++ v)), filter_filter, filter_filter]
    congr 2
    ext v
    simp only [mem_filter]
    constructor
    · rintro ⟨h, _, h3⟩; exact ⟨h, h3⟩
    · rintro ⟨h, h3⟩
      refine ⟨h, ?_, h3⟩
      rw [List.append_assoc] at h3; exact h3.right
  rw [b]
  refine Nat.add_le_add_left (a.trans (le_of_eq ?_)) _
  congr

end LargeLists
