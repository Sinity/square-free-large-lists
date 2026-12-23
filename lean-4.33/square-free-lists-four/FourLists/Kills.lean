module

public import LargeLists.Growth

/-!
# The kill identity

After a square-free word `h` with last letter `l`, a word `v` that is square-free after `l` alone
is lost exactly if it starts with a *kill*: a minimal `p` with `l p` square-free and `h p` not.
`F_kills_le` and `F_kills_ge` are the two directions, for an arbitrary finite list of words. The
second needs every kill of at most `M` letters and bounds the longer ones by `lost`.
Nothing depends on the size of the alphabet.
-/

@[expose] public section

namespace LargeLists

open Finset
open scoped Classical

variable {β : Type}

theorem not_good_drop {w : List β} {s p t : ℕ} (h : Sq w s p) (ht : t ≤ s) : ¬ Good (w.drop t) := by
  intro hg
  apply (good_iff _).mp hg (s-t) p
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, by rw [List.length_drop]; omega, fun i hi => ?_⟩
  rw [List.getElem?_drop, List.getElem?_drop, show t + (s-t+i) = s+i by omega,
    show t + (s-t+p+i) = s+p+i by omega]
  exact h3 i hi

theorem not_good_take {w : List β} {s p L : ℕ} (h : Sq w s p) (hL : s + 2*p ≤ L) :
    ¬ Good (w.take L) := by
  intro hg
  apply (good_iff _).mp hg s p
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, by rw [List.length_take]; omega, fun i hi => ?_⟩
  rw [List.getElem?_take_of_lt (by omega), List.getElem?_take_of_lt (by omega)]
  exact h3 i hi

variable [Fintype β]

/-! ## Counting by first prefixes -/

/-- Number of words of length `k` that start with `p` and are square-free after `h`. -/
noncomputable def Fp (h p : List β) (k : ℕ) : ℕ := if p.length ≤
    k then F (h ++ p) (k - p.length) else 0

theorem card_prefix (h p : List β) (k : ℕ) :
    ((wordsOf β k).filter fun v => Good (h ++ v) ∧ p <+: v).card = Fp h p k := by
  unfold Fp
  split
  · rename_i hk
    unfold F
    symm
    apply card_bij (fun v _ => p ++ v)
    · intro v hv
      obtain ⟨h1, h2⟩ := mem_filter.mp hv
      rw [mem_wordsOf] at h1
      exact mem_filter.mpr ⟨by rw [mem_wordsOf, List.length_append]; omega,
        by rwa [← List.append_assoc], List.prefix_append _ _⟩
    · intro a _ b _ hab; exact List.append_cancel_left hab
    · intro v hv
      obtain ⟨h1, h2, t, rfl⟩ := mem_filter.mp hv
      rw [mem_wordsOf, List.length_append] at h1
      exact ⟨t, mem_filter.mpr ⟨by rw [mem_wordsOf]; omega, by rwa [List.append_assoc]⟩, rfl⟩
  · rename_i hk
    rw [card_eq_zero, filter_eq_empty_iff]
    rintro v hv ⟨_, h2⟩
    have := h2.length_le
    rw [mem_wordsOf] at hv
    omega

theorem hit_le (h : List β) (k : ℕ) (Q T : List β → Prop) (K : Finset (List β))
    (cover : ∀ v, v.length = k → Good (h ++ v) → ¬ Q v → (∃ p ∈ K, p <+: v) ∨ T v) :
    ((wordsOf β k).filter fun v => Good (h ++ v) ∧ ¬ Q v).card ≤
      ∑ p ∈ K, Fp h p k + ((wordsOf β k).filter fun v => Good (h ++ v) ∧ T v).card := by
  have hs : ((wordsOf β k).filter fun v => Good (h ++ v) ∧ ¬ Q v) ⊆
      (K.biUnion fun p => (wordsOf β k).filter fun v => Good (h ++ v) ∧ p <+: v) ∪
        (wordsOf β k).filter fun v => Good (h ++ v) ∧ T v := by
    intro v hv
    obtain ⟨h1, h2, h3⟩ := mem_filter.mp hv
    rcases cover v (mem_wordsOf.mp h1) h2 h3 with ⟨p, hp, h4⟩ | h4
    · exact mem_union_left _ (mem_biUnion.mpr ⟨p, hp, mem_filter.mpr ⟨h1, h2, h4⟩⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨h1, h2, h4⟩)
  refine (card_le_card hs).trans ((card_union_le _ _).trans (Nat.add_le_add_right ?_ _))
  exact card_biUnion_le.trans (sum_le_sum fun p _ => (card_prefix h p k).le)

theorem hit_ge (h : List β) (k : ℕ) (Q : List β → Prop) (K : Finset (List β))
    (hK : ∀ p ∈ K, ∀ v, p <+: v → ¬ Q v) (hfree : ∀ p ∈ K, ∀ p' ∈ K, p <+: p' → p = p') :
    ∑ p ∈ K, Fp h p k ≤ ((wordsOf β k).filter fun v => Good (h ++ v) ∧ ¬ Q v).card := by
  have e : ∑ p ∈ K, Fp h p k =
      (K.biUnion fun p => (wordsOf β k).filter fun v => Good (h ++ v) ∧ p <+: v).card := by
    rw [card_biUnion]
    · exact sum_congr rfl fun p _ => (card_prefix h p k).symm
    · intro p hp p' hp' hne
      apply disjoint_left.mpr
      intro v h1 h2
      have h1 := (mem_filter.mp h1).2.2
      have h2 := (mem_filter.mp h2).2.2
      rcases List.prefix_or_prefix_of_prefix h1 h2 with h3 | h3
      · exact hne (hfree p hp p' hp' h3)
      · exact hne (hfree p' hp' p hp h3).symm
  rw [e]
  apply card_le_card
  intro v hv
  obtain ⟨p, hp, h1⟩ := mem_biUnion.mp hv
  obtain ⟨h1, h2, h3⟩ := mem_filter.mp h1
  exact mem_filter.mpr ⟨h1, h2, hK p hp v h3⟩

variable [Inhabited β]

/-! ## Squares with the last letter of `h` in the first half -/

/-- `u` starts with `c s c`, where `s` is the end of `h` with `a` letters and `c` has `m`. -/
def Cen (h u : List β) (m a : ℕ) : Prop :=
  2*m + a ≤ u.length ∧ (∀ i < m, u[i]? = u[m+a+i]?) ∧ ∀ i < a, u[m+i]? = h[h.length-a+i]?

omit [Fintype β] [Inhabited β] in
theorem cen_of_sq {h u : List β} {st p : ℕ} (hs : Sq (h ++ u) st p) (h1 : st < h.length)
    (h2 : h.length ≤ st + p) : Cen h u (p - (h.length - st)) (h.length - st) := by
  obtain ⟨a1, a2, a3⟩ := hs
  rw [List.length_append] at a2
  refine ⟨by omega, fun i hi => ?_, fun i hi => ?_⟩
  · have := a3 (h.length - st + i) (by omega)
    rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega)] at this
    rw [show st + (h.length - st + i) - h.length = i by omega] at this
    rw [this]; congr 1; omega
  · have := a3 i (by omega)
    rw [List.getElem?_append_left (by omega), List.getElem?_append_right (by omega)] at this
    rw [show h.length - (h.length - st) + i = st + i by omega, this]; congr 1; omega

theorem cen_count {x : List β} {l : β} {k m a : ℕ} (S : Finset (List β)) (ha : 1 ≤ a)
    (hS : ∀ u ∈ S, u.length = k ∧ Good ([l] ++ u) ∧ Cen (x ++ [l]) u m a) :
    S.card ≤ W β (k - (m+a)) := by
  rw [← F_single l (k-(m+a))]
  apply card_le_card_of_injOn (List.drop (m+a))
  · intro u hu
    obtain ⟨h1, h2, h3, _, h5⟩ := hS u hu
    refine mem_coe.mpr (mem_filter.mpr ⟨by rw [mem_wordsOf, List.length_drop, h1], ?_⟩)
    have e : u.drop (m+a-1) = [l] ++ u.drop (m+a) := by
      have h6 := h5 (a-1) (by omega)
      rw [show (x ++ [l]).length - a + (a-1) = x.length by
        have : a ≤ (x ++ [l]).length := by
          by_contra hc
          have h7 := h5 ((x ++ [l]).length) (by omega)
          rw [List.getElem?_eq_none (l := x ++ [l]) (by omega),
            List.getElem?_eq_getElem (by omega)] at h7
          cases h7
        simp at this ⊢; omega, List.getElem?_append_right le_rfl] at h6
      simp only [Nat.sub_self, List.getElem?_cons_zero] at h6
      rw [show m + (a-1) = m+a-1 by omega] at h6
      obtain ⟨h7, h8⟩ := List.getElem?_eq_some_iff.mp h6
      rw [List.drop_eq_getElem_cons h7, h8, show m+a-1+1 = m+a by omega]; rfl
    rw [← e]
    have h6 := h2.right
    rw [← List.take_append_drop (m+a-1) u] at h6
    exact h6.right
  · intro u hu v hv huv
    obtain ⟨h1, _, h3, h4, h5⟩ := hS u hu
    obtain ⟨h1', _, h3', h4', h5'⟩ := hS v hv
    have key : ∀ i, u[m+a+i]? = v[m+a+i]? := fun i => by
      have := congrArg (fun l => l[i]?) huv
      simpa [List.getElem?_drop] using this
    apply List.ext_getElem?
    intro i
    rcases Nat.lt_or_ge i m with c | c
    · rw [h4 i c, h4' i c, key]
    · rcases Nat.lt_or_ge i (m+a) with d | d
      · have e1 := h5 (i-m) (by omega)
        have e2 := h5' (i-m) (by omega)
        rw [show m + (i-m) = i by omega] at e1 e2
        rw [e1, e2]
      · have := key (i-(m+a))
        rwa [show m+a+(i-(m+a)) = i by omega] at this

/-- Pairs `(m, a)` with `a₀ ≤ a ≤ n` and `M < 2m+a ≤ k`. -/
def pairs (a₀ n M k : ℕ) : Finset (ℕ × ℕ) :=
  (range (k+1) ×ˢ Icc a₀ n).filter fun x => M < 2*x.1 + x.2 ∧ 2*x.1 + x.2 ≤ k

/-- Bound for the words lost only through kills with more than `M` letters. -/
noncomputable def lost (β : Type) [Fintype β] [Inhabited β] (n M k : ℕ) : ℕ :=
  ∑ x ∈ pairs 2 n M k, W β (k - (x.1 + x.2)) + if M < k then (n-1) * W β (k-(M+1)) else 0

theorem lost_bound {x : List β} {l : β} {k M : ℕ} :
    ((wordsOf β k).filter fun v => Good ([l] ++ v) ∧
      (Good (x ++ [l] ++ v.take M) ∧ ¬ Good (x ++ [l] ++ v))).card ≤
        lost β (x ++ [l]).length M k := by
  set h := x ++ [l] with hh
  have hn : h.length = x.length + 1 := by simp [hh]
  set S := (wordsOf β k).filter fun v => Good ([l] ++ v) ∧
    (Good (h ++ v.take M) ∧ ¬ Good (h ++ v)) with hS
  let D : ℕ × ℕ → Finset (List β) := fun y => S.filter fun v => Cen h v y.1 y.2
  let E : ℕ → Finset (List β) := fun P => S.filter fun v => Forced h v P 0 (M+1)
  have hmem : ∀ v ∈ S, v.length = k ∧ Good ([l] ++ v) := fun v hv => by
    obtain ⟨h1, h2, _⟩ := mem_filter.mp hv
    exact ⟨mem_wordsOf.mp h1, h2⟩
  have hsub : S ⊆ (pairs 2 h.length M k).biUnion D ∪ if M < k then (Icc 1 (h.length-1)).biUnion
    E else ∅ := by
    intro v hv
    obtain ⟨h1, h2, h3, h4⟩ := mem_filter.mp hv
    rw [mem_wordsOf] at h1
    obtain ⟨st, p, hsq⟩ := not_good h4
    have c1 : h.length + M < st + 2*p := by
      by_contra hc
      apply not_good_take hsq (L := h.length + M) (by omega)
      rwa [List.take_length_add_append]
    have c2 : st + 1 < h.length := by
      by_contra hc
      apply not_good_drop hsq (t := x.length) (by omega)
      rwa [hh, List.append_assoc, List.drop_left]
    have c3 := hsq.2.1
    rw [List.length_append] at c3
    by_cases c4 : h.length ≤ st + p
    · apply mem_union_left
      refine mem_biUnion.mpr ⟨(p - (h.length - st), h.length - st), ?_,
        mem_filter.mpr ⟨hv, cen_of_sq hsq (by omega) c4⟩⟩
      simp only [pairs, mem_filter, mem_product, mem_range, mem_Icc]
      omega
    · apply mem_union_right
      rw [if_pos (by omega)]
      refine mem_biUnion.mpr ⟨p, mem_Icc.mpr ⟨hsq.1, by omega⟩, mem_filter.mpr ⟨hv, ?_⟩⟩
      intro i _ hi
      have := hsq.2.2 (h.length + i - (st+p)) (by omega)
      have e1 : (h ++ v)[h.length + i]? = v[i]? := by
        rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
      rw [show st + p + (h.length + i - (st+p)) = h.length + i by omega, e1] at this
      rw [← this]; congr 1; omega
  refine (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add ?_ ?_))
  · refine card_biUnion_le.trans (sum_le_sum fun y hy => ?_)
    simp only [pairs, mem_filter, mem_product, mem_range, mem_Icc] at hy
    exact cen_count (x := x) (l := l) (D y) (by omega) fun u hu => by
      obtain ⟨h1, h2⟩ := mem_filter.mp hu
      exact ⟨(hmem u h1).1, (hmem u h1).2, h2⟩
  · split
    · rename_i hMk
      refine card_biUnion_le.trans ((sum_le_card_nsmul _ _ (W β (k-(M+1))) fun P hP => ?_).trans ?_)
      · have := count_forced h l (E P) (P := P) (m := 0) (L := M+1) (k := k) (fun v hv => by
          obtain ⟨h1, h2⟩ := mem_filter.mp hv
          exact ⟨(hmem v h1).1, by simpa using (hmem v h1).2, h2⟩) (by simp [hh])
          (mem_Icc.mp hP).1 (Nat.zero_le _)
        have w0 : W β 0 = 1 := by unfold W; rw [F_zero, if_pos (good_single _)]
        rwa [w0, one_mul] at this
      · simp
    · simp

/-! ## The identity, as two inequalities -/

/-- `p` is a minimal word that is square-free after `l` but not after `h`. -/
def Kill (h : List β) (l : β) (p : List β) : Prop :=
  p ≠ [] ∧ Good ([l] ++ p) ∧ ¬ Good (h ++ p) ∧ Good (h ++ p.dropLast)

theorem W_split (x : List β) (l : β) (k : ℕ) :
    W β k = F (x ++ [l]) k +
      ((wordsOf β k).filter fun v => Good ([l] ++ v) ∧ ¬ Good (x ++ [l] ++ v)).card := by
  rw [← F_single l k]
  unfold F
  rw [← card_filter_add_card_filter_not (s := (wordsOf β k).filter fun v => Good ([l] ++ v))
    (fun v => Good (x ++ [l] ++ v)), filter_filter, filter_filter]
  congr 2
  ext v
  simp only [mem_filter, and_congr_right_iff, and_iff_right_iff_imp]
  intro _ h
  rw [List.append_assoc] at h
  exact h.right

/-- Any set of words that destroy square-freeness, none a prefix of another, gives an upper bound.
-/
theorem F_kills_le (x : List β) (l : β) (k : ℕ) (K : Finset (List β))
    (hK : ∀ p ∈ K, ¬ Good (x ++ [l] ++ p)) (hfree : ∀ p ∈ K, ∀ p' ∈ K, p <+: p' → p = p') :
    F (x ++ [l]) k + ∑ p ∈ K, Fp [l] p k ≤ W β k := by
  rw [W_split x l k]
  apply Nat.add_le_add_left
  apply hit_ge [l] k (fun v => Good (x ++ [l] ++ v)) K _ hfree
  rintro p hp v ⟨t, rfl⟩ h
  rw [← List.append_assoc] at h
  exact hK p hp h.left

omit [Fintype β] [Inhabited β] in
/-- A word that is lost has a shortest lost prefix. -/
theorem exists_first {Q : List β → Prop} {v : List β} (h0 : Q []) (hv : ¬ Q v) :
    ∃ e, 1 ≤ e ∧ e ≤ v.length ∧ ¬ Q (v.take e) ∧ ∀ e' < e, Q (v.take e') := by
  have hex : ∃ e, ¬ Q (v.take e) := ⟨v.length, by rwa [List.take_length]⟩
  refine ⟨Nat.find hex, ?_, ?_, Nat.find_spec hex, fun e' h => ?_⟩
  · rw [Nat.one_le_iff_ne_zero]
    intro h
    have := Nat.find_spec hex
    rw [h] at this
    exact this (by simpa using h0)
  · exact Nat.find_min' hex (by rwa [List.take_length])
  · have := Nat.find_min hex h
    push Not at this
    exact this

omit [Fintype β] [Inhabited β] in
theorem dropLast_take {v : List β} {e : ℕ} (h1 : 1 ≤ e) (h2 : e ≤ v.length) :
    (v.take e).dropLast = v.take (e-1) := by
  rw [List.dropLast_eq_take, List.length_take, List.take_take]
  congr 1; omega

/-- A set that contains every kill of at most `M` letters gives a lower bound. Words that are not
kills may stay in the set. -/
theorem F_kills_ge (x : List β) (l : β) (k M : ℕ) (hg : Good (x ++ [l])) (K : Finset (List β))
    (hK : ∀ p, Kill (x ++ [l]) l p → p.length ≤ M → p.length ≤ k → p ∈ K) :
    W β k ≤ F (x ++ [l]) k + ∑ p ∈ K, Fp [l] p k + lost β (x ++ [l]).length M k := by
  rw [W_split x l k, add_assoc]
  apply Nat.add_le_add_left
  refine (hit_le [l] k (fun v => Good (x ++ [l] ++ v))
    (fun v => Good (x ++ [l] ++ v.take M) ∧ ¬ Good (x ++ [l] ++ v)) K ?_).trans
    (Nat.add_le_add_left (le_trans (le_of_eq (by congr)) (lost_bound (x := x) (l := l))) _)
  intro v hv h1 h2
  obtain ⟨e, e1, e2, e3, e4⟩ := exists_first (Q := fun v => Good (x ++ [l] ++ v))
    (by simpa using hg) h2
  by_cases he : e ≤ M
  · left
    refine ⟨v.take e, hK _ ⟨?_, ?_, e3, ?_⟩ (by rw [List.length_take]; omega)
      (by rw [List.length_take]; omega), List.take_prefix _ _⟩
    · intro h
      have := congrArg List.length h
      rw [List.length_take, List.length_nil] at this
      omega
    · rw [← List.take_append_drop e v, ← List.append_assoc] at h1
      exact h1.left
    · rw [dropLast_take e1 e2]; exact e4 _ (by omega)
  · right
    exact ⟨e4 M (by omega), h2⟩

end LargeLists
