module

public import UniqueLists.Extend

/-!
# Fixed lists: equality only for equal lists

`unique`: let `q ≥ 4` and assume the inequality for adaptive lists of `q` letters (`Adaptive q n α`). If
lists `L 0, …, L (n-1)` of `q` letters allow exactly as many square-free words as one constant list, they
are all equal. `unique_five` is the case `q ≥ 5`, where the inequality is `LargeLists.adaptive`.
-/

@[expose] public section

namespace UniqueLists

open Finset LargeLists
open scoped Classical

variable {α : Type}

/-- The inequality for adaptive lists of `q` letters and words of length `n`. -/
def Adaptive (q n : ℕ) (α : Type) : Prop :=
  ∀ choices : List α → Finset α, (∀ u : List α, u.length < n → (choices u).card = q) →
    wordCount q n ≤ countFrom choices [] n

/-- Lists fixed in advance, as choices depending on the prefix. -/
noncomputable def fixed {n : ℕ} (L : Fin n → Finset α) (u : List α) : Finset α :=
  if h : u.length < n then L ⟨u.length, h⟩ else ∅

theorem path_fixed {n : ℕ} (L : Fin n → Finset α) (w : Fin n → α) :
    Path (fixed L) [] (List.ofFn w) ↔ ∀ i, w i ∈ L i := by
  constructor
  · intro h i
    have := h ((List.ofFn w).take i) (w i) ((List.ofFn w).drop (i + 1)) (by
      conv_lhs => rw [← List.take_append_drop i (List.ofFn w)]
      congr 1
      rw [List.drop_eq_getElem_cons (by simp)]
      simp)
    simpa [fixed] using this
  · intro h v₁ a v₂ e
    have hl := congrArg List.length e
    simp only [List.length_ofFn, List.length_append, List.length_cons] at hl
    have h1 : v₁.length < n := by omega
    have h2 : (List.ofFn w)[v₁.length]? = some a := by rw [e]; simp
    rw [List.getElem?_eq_getElem (by simpa using h1)] at h2
    have h3 : w ⟨v₁.length, h1⟩ = a := by simpa using h2
    rw [List.nil_append, fixed, dif_pos h1, ← h3]
    exact h _

theorem listCount_eq {n : ℕ} (L : Fin n → Finset α) : listCount L = countFrom (fixed L) [] n := by
  unfold listCount countFrom
  apply card_bij (fun w _ => List.ofFn fun i => (w i).val)
  · intro w hw
    refine mem_filter.mpr ⟨mem_continuations.mpr ⟨by simp, ?_⟩, ?_⟩
    · exact (path_fixed L _).mpr fun i => (w i).property
    · simpa using (squareFree_iff _).mp (mem_filter.mp hw).2
  · intro w _ w' _ e
    funext i
    exact Subtype.ext (congrFun (List.ofFn_injective e) i)
  · intro v hv
    obtain ⟨h1, h2⟩ := mem_filter.mp hv
    obtain ⟨rfl, h4⟩ := mem_continuations.mp h1
    have h5 : ∀ i : Fin v.length, v.get i ∈ L i :=
      (path_fixed L v.get).mp (by rwa [List.ofFn_get])
    refine ⟨fun i => ⟨v.get i, h5 i⟩, mem_filter.mpr ⟨mem_univ _, (squareFree_iff _).mpr ?_⟩,
      List.ofFn_get v⟩
    simp only
    rw [List.ofFn_get]
    simpa using h2

/-- Different lists: strictly more words. -/
theorem strict {q n : ℕ} (hq : 4 ≤ q) (H : Adaptive q n α) (L : Fin n → Finset α)
    (hL : ∀ i, (L i).card = q) {i j : Fin n} (hij : L i ≠ L j) : wordCount q n < listCount L := by
  have hn : 0 < n := i.pos
  let A := L ⟨0, hn⟩
  -- the first list different from the first one
  have hex : ∃ m, ∃ h : m < n, L ⟨m, h⟩ ≠ A := by
    by_contra hc
    push Not at hc
    exact hij ((hc i i.isLt).trans (hc j j.isLt).symm)
  obtain ⟨hm, hmA⟩ := Nat.find_spec hex
  have hbefore : ∀ k (h : k < n), k < Nat.find hex → L ⟨k, h⟩ = A := fun k h hk => by
    by_contra hc
    exact Nat.find_min hex hk ⟨h, hc⟩
  generalize Nat.find hex = m at hm hmA hbefore
  have hm0 : 0 < m := Nat.pos_of_ne_zero fun h => by
    subst h
    exact hmA rfl
  obtain ⟨y, hyA, hyM⟩ : ∃ y ∈ A, y ∉ L ⟨m, hm⟩ := by
    by_contra hc
    push Not at hc
    exact hmA (eq_of_subset_of_card_le hc (by rw [hL, hL])).symm
  obtain ⟨c, hcM, hcA⟩ : ∃ c ∈ L ⟨m, hm⟩, c ∉ A := by
    by_contra hc
    push Not at hc
    exact hmA (eq_of_subset_of_card_le hc (by rw [hL, hL]))
  -- a word over the first list ending in `y`
  obtain ⟨t, ht, htA, hgood⟩ := exists_last (A := A) (by rw [hL]; exact hq) y (m - 1)
  let u := t ++ [y]
  have hul : u.length = m := by simp [u, ht]; omega
  have huA : ∀ a ∈ u, a ∈ A := by
    intro a ha
    rcases List.mem_append.mp ha with h | h
    · exact htA a h
    · rwa [List.mem_singleton.mp h]
  -- offer `y` instead of `c` after `u`
  let ch' : List α → Finset α := fun v =>
    if v = u then insert y ((L ⟨m, hm⟩).erase c) else fixed L v
  have hch' : ∀ v : List α, v.length < n → (ch' v).card = q := by
    intro v hv
    by_cases h : v = u
    · simp only [ch', if_pos h]
      rw [card_insert_of_notMem (fun h => hyM (mem_of_mem_erase h)), card_erase_of_mem hcM, hL]
      omega
    · simp only [ch', if_neg h, fixed, dif_pos hv, hL]
  refine (H ch' hch').trans_lt ?_
  rw [listCount_eq]
  unfold countFrom
  -- a good word starting with `u c`
  obtain ⟨v, hv1, hv2, hv3⟩ := exists_ext (choices := fixed L) (u := u) (c := c) hgood
    (fun h => hcA (huA c h)) (n - (m + 1)) fun v hv => by
      have hl : (u ++ [c] ++ v).length < n := by simp [hul]; omega
      rw [fixed, dif_pos hl, hL]
      exact hq
  have hpath : Path (fixed L) [] (u ++ [c] ++ v) := by
    intro v₁ a v₂ e
    rw [List.nil_append]
    rcases List.append_eq_append_iff.mp e with ⟨r, h1, h2⟩ | ⟨r, h1, h2⟩
    · rw [h1]
      exact hv2 r a v₂ h2
    · -- the letter `a` is in `u c`
      cases r with
      | nil =>
        rw [List.append_nil] at h1
        have := hv2 [] a v₂ (by simpa using h2.symm)
        rw [List.append_nil] at this
        rwa [← h1]
      | cons b r =>
        obtain ⟨rfl, -⟩ : a = b ∧ _ := by simpa using h2
        rcases List.eq_nil_or_concat r with rfl | ⟨r, d, rfl⟩
        · obtain ⟨h3, h4⟩ := List.append_inj' h1 rfl
          obtain rfl : c = a := by simpa using h4
          rw [← h3, fixed, dif_pos (by omega)]
          simpa only [hul] using hcM
        · have h1' : u ++ [c] = (v₁ ++ a :: r) ++ [d] := by simpa using h1
          have h3 : u = v₁ ++ a :: r := (List.append_inj' h1' rfl).1
          have h4 : v₁.length < m := by rw [← hul, h3]; simp
          rw [fixed, dif_pos (by omega), hbefore _ _ h4]
          exact huA a (by rw [h3]; simp)
  refine card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.mpr ⟨u ++ [c] ++ v, ?_, ?_⟩)
  · intro w hw
    obtain ⟨h1, h2⟩ := mem_filter.mp hw
    obtain ⟨h3, h4⟩ := mem_continuations.mp h1
    refine mem_filter.mpr ⟨mem_continuations.mpr ⟨h3, fun v₁ a v₂ e => ?_⟩, h2⟩
    have h5 := h4 v₁ a v₂ e
    rw [List.nil_append] at h5 ⊢
    by_cases h : v₁ = u
    · simp only [ch', if_pos h] at h5
      rcases mem_insert.mp h5 with rfl | h6
      · refine absurd ?_ (h2 t [a] v₂ (by simp))
        rw [List.nil_append, e, h]
        simp [u]
      · have := mem_of_mem_erase h6
        rw [h, fixed, dif_pos (by omega)]
        simpa only [hul] using this
    · simpa only [ch', if_neg h] using h5
  · refine mem_filter.mpr ⟨mem_continuations.mpr ⟨by simp [hul, hv1]; omega, hpath⟩, ?_⟩
    simpa using hv3
  · intro hw
    have h1 := (mem_continuations.mp (mem_filter.mp hw).1).2 u c v (by simp)
    simp only [List.nil_append, ch', if_true] at h1
    rcases mem_insert.mp h1 with rfl | h
    · exact hcA hyA
    · exact (mem_erase.mp h).1 rfl

theorem equal_lists {q n : ℕ} (L : Fin n → Finset α) (hL : ∀ i, (L i).card = q)
    (h : ∀ i j, L i = L j) : listCount L = wordCount q n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · unfold listCount wordCount
    rw [filter_true_of_mem fun w _ s l hl h => by omega,
      filter_true_of_mem fun w _ s l hl h => by omega]
    simp
  · rw [listCount_eq, ← constant q n (L ⟨0, hn⟩) (hL _)]
    unfold countFrom
    congr 1
    ext v
    rw [mem_filter, mem_filter, mem_continuations, mem_continuations]
    refine and_congr_left fun _ => and_congr_right fun hv => ?_
    unfold LargeLists.Path
    refine forall_congr' fun v₁ => forall_congr' fun a => forall_congr' fun v₂ =>
      forall_congr' fun e => ?_
    have hl : v₁.length < n := by rw [← hv, e]; simp
    rw [List.nil_append, fixed, dif_pos hl, h ⟨v₁.length, hl⟩ ⟨0, hn⟩]

/-- **Equality only for equal lists**, given the inequality for adaptive lists. -/
theorem unique {q n : ℕ} (hq : 4 ≤ q) (H : Adaptive q n α) (L : Fin n → Finset α)
    (hL : ∀ i, (L i).card = q) : listCount L = wordCount q n ↔ ∀ i j, L i = L j := by
  refine ⟨fun h i j => ?_, equal_lists L hL⟩
  by_contra hij
  exact (strict hq H L hL hij).ne' h

/-- **Lists of `q ≥ 5` letters.** -/
theorem unique_five {q n : ℕ} (hq : 5 ≤ q) (L : Fin n → Finset α) (hL : ∀ i, (L i).card = q) :
    listCount L = wordCount q n ↔ ∀ i j, L i = L j :=
  unique (by omega) (fun choices h => adaptive q hq n choices h) L hL

end UniqueLists
