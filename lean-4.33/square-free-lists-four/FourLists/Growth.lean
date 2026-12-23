module

public import FourLists.Table

/-!
# Growth of `W`, read from a table

Write a letter `b ≠ a` in front of a word that starts with `a`. The new word is lost exactly if it
begins with a square, and that square is unique. So `W (i+1) = (q-1) W i` minus the number of
continuations of the patterns: words `a …` of length `2P-1` with period `P`, for `P ≥ 2`.
-/

@[expose] public section

namespace LargeLists

open Finset
open scoped Classical

variable {β : Type}

/-- Two different squares at the start leave a square after the first letter. -/
theorem two_starts {w : List β} {P P' : ℕ} (h : Sq w 0 P) (h' : Sq w 0 P') (hlt : P < P') :
    ¬ Good (w.drop 1) := by
  obtain ⟨a1, a2, a3⟩ := h
  obtain ⟨b1, b2, b3⟩ := h'
  simp only [Nat.zero_add] at a2 a3 b2 b3
  rcases Nat.lt_or_ge P' (2*P) with c | c
  · refine not_good_drop (s := P) (p := P'-P) ⟨by omega, by omega, fun i hi => ?_⟩ a1
    rw [show P + (P'-P) + i = P' + i by omega, ← a3 i (by omega), ← b3 i (by omega)]
  · refine not_good_drop (s := P') (p := P) ⟨a1, by omega, fun i hi => ?_⟩ b1
    rw [← b3 i (by omega), show P' + P + i = P' + (P+i) by omega, ← b3 (P+i) (by omega), a3 i hi]

/-- A pattern of period `P`: what is left of a square with period `P` without its first letter. -/
def Pat (a : β) (P : ℕ) (π : List β) : Prop :=
  2 ≤ P ∧ π.length = 2*P-1 ∧ π[0]? = some a ∧ Good π ∧ ∀ i, i + 1 < P → π[i]? = π[P+i]?

theorem Pat.sq {a : β} {P : ℕ} {π v : List β} {b : β} (h : Pat a P π) (hv : π <+: v)
    (hb : π[P-1]? = some b) : Sq (b :: v) 0 P := by
  obtain ⟨h1, h2, _, _, h5⟩ := h
  have hl := hv.length_le
  have hget : ∀ i, i < 2*P-1 → v[i]? = π[i]? := fun i hi => by
    obtain ⟨t, rfl⟩ := hv
    exact List.getElem?_append_left (by omega)
  refine ⟨by omega, by rw [List.length_cons]; omega, fun i hi => ?_⟩
  simp only [Nat.zero_add]
  cases i with
  | zero =>
    rw [List.getElem?_cons_zero, Nat.add_zero, show P = (P-1)+1 by omega, List.getElem?_cons_succ,
      hget _ (by omega), hb]
  | succ i =>
    rw [List.getElem?_cons_succ, show P + (i+1) = (P+i)+1 by omega, List.getElem?_cons_succ,
      hget _ (by omega), hget _ (by omega)]
    exact h5 i hi

theorem pat_of_sq {a b : β} {P : ℕ} {v : List β} (hab : b ≠ a) (hv : Good (a :: v))
    (h : Sq (b :: a :: v) 0 P) :
    Pat a P ((a :: v).take (2*P-1)) ∧ ((a :: v).take (2*P-1))[P-1]? = some b := by
  obtain ⟨h1, h2, h3⟩ := h
  simp only [Nat.zero_add] at h2 h3
  have hP : 2 ≤ P := by
    by_contra hc
    have := h3 0 (by omega)
    rw [show P + 0 = 0 + 1 by omega, List.getElem?_cons_succ] at this
    simp only [List.getElem?_cons_zero, Option.some.injEq] at this
    exact hab this
  simp only [List.length_cons] at h2
  refine ⟨⟨hP, by simp; omega, ?_, ?_, fun i hi => ?_⟩, ?_⟩
  · rw [List.getElem?_take_of_lt (by omega)]; rfl
  · rw [← List.take_append_drop (2*P-1) (a :: v)] at hv
    exact hv.left
  · rw [List.getElem?_take_of_lt (by omega), List.getElem?_take_of_lt (by omega)]
    have := h3 (i+1) hi
    rwa [List.getElem?_cons_succ, show P + (i+1) =
      (P+i)+1 by omega, List.getElem?_cons_succ] at this
  · rw [List.getElem?_take_of_lt (by omega)]
    have := h3 0 (by omega)
    rw [Nat.add_zero, List.getElem?_cons_zero] at this
    rw [this]
    conv_rhs => rw [show P = (P-1)+1 by omega]
    rw [List.getElem?_cons_succ]

variable [Fintype β] [Inhabited β]

/-- Extensions `b a v` to the left, `b ≠ a`, that destroy square-freeness. -/
noncomputable def Bad (a : β) (i : ℕ) : Finset (β × List β) :=
  (univ.erase a ×ˢ wordsOf β i).filter fun x => Good (a :: x.2) ∧ ¬ Good (x.1 :: a :: x.2)

theorem W_grow (a : β) (i : ℕ) : W β (i+1) + (Bad a i).card = (Fintype.card β - 1) * W β i := by
  have h1 : F [a, a] i = 0 := by
    apply F_bad; intro h; exact h [] [a] [] (by simp) (by simp)
  have h2 : W β (i+1) = ∑ b ∈ univ.erase a, F [b, a] i := by
    rw [← F_single a (i+1), F_succ, ← sum_erase_add _ _ (mem_univ a)]
    simp only [List.singleton_append]
    rw [h1, add_zero]
    apply sum_congr rfl
    intro b _
    rw [← F_perm (Equiv.swap a b) [a, b] i]
    simp
  have h3 : ∀ b, W β i = F [b, a] i +
      ((wordsOf β i).filter fun v => Good (a :: v) ∧ ¬ Good (b :: a :: v)).card := fun b => by
    simpa using W_split [b] a i
  have h4 : (Bad a i).card = ∑ b ∈ univ.erase a,
      ((wordsOf β i).filter fun v => Good (a :: v) ∧ ¬ Good (b :: a :: v)).card := by
    unfold Bad
    rw [card_filter, sum_product]
    exact sum_congr rfl fun b _ => (card_filter _ _).symm
  rw [h2, h4, ← sum_add_distrib, sum_congr rfl fun b _ => (h3 b).symm, sum_const,
    card_erase_of_mem (mem_univ _), card_univ, smul_eq_mul]

/-- Continuations of a pattern inside `Bad`. -/
noncomputable def BadP (a : β) (i : ℕ) (π : List β) : Finset (β × List β) :=
  (Bad a i).filter fun x => π <+: a :: x.2 ∧ π[π.length/2]? = some x.1

omit [Inhabited β] in
theorem BadP_card {a : β} {i P : ℕ} {π : List β} (h : Pat a P π) (hi : π.length ≤ i+1) :
    (BadP a i π).card = F π (i+1-π.length) := by
  have hl := h.2.1
  have hP := h.1
  have hhalf : π.length/2 = P-1 := by omega
  obtain ⟨π', rfl⟩ : ∃ π', π = a :: π' := by
    cases π with
    | nil => simp at hl; omega
    | cons c π' => have := h.2.2.1; simp at this; exact ⟨π', by rw [this]⟩
  obtain ⟨b, hb⟩ : ∃ b, (a :: π')[P-1]? = some b :=
    ⟨_, List.getElem?_eq_getElem (by omega)⟩
  simp only [List.length_cons] at hi hl
  have hba : b ≠ a := by
    rintro rfl
    apply (good_iff _).mp h.2.2.2.1 0 (P-1)
    by_cases h2 : P = 2
    · subst h2
      refine ⟨by omega, by simp; omega, fun j hj => ?_⟩
      obtain rfl : j = 0 := by omega
      simpa using hb.symm
    · exfalso
      -- a square of period `P` whose copies start with `b b`
      have h5 := h.2.2.2.2 0 (by omega)
      apply (good_iff _).mp h.2.2.2.1 (P-1) 1
      refine ⟨by omega, by simp; omega, fun j hj => ?_⟩
      obtain rfl : j = 0 := by omega
      rw [Nat.add_zero, hb, show P-1+1+0 = P+0 by omega, ← h5]; rfl
  symm
  unfold F
  apply card_bij (fun v _ => (b, π' ++ v))
  · intro v hv
    obtain ⟨h1, h2⟩ := mem_filter.mp hv
    rw [mem_wordsOf] at h1
    simp only [List.length_cons] at h1
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨mem_erase.mpr ⟨hba, mem_univ _⟩, ?_⟩,
      ?_, ?_⟩, ?_, ?_⟩
    · rw [mem_wordsOf, List.length_append]; omega
    · simpa using h2
    · exact fun hg => (good_iff _).mp hg 0 P (h.sq (v := a :: (π' ++ v)) ⟨v, by simp⟩ hb)
    · exact ⟨v, by simp⟩
    · simp only; rw [hhalf]; exact hb
  · intro v _ v' _ h
    exact List.append_cancel_left (Prod.mk.inj h).2
  · rintro ⟨b', v⟩ hv
    obtain ⟨h1, ⟨t, ht⟩, h3⟩ := mem_filter.mp hv
    obtain ⟨h4, h5, _⟩ := mem_filter.mp h1
    have h6 := mem_wordsOf.mp (mem_product.mp h4).2
    simp only at ht h3 h5 h6
    rw [hhalf, hb] at h3
    obtain rfl := Option.some.inj h3
    have h7 : π' ++ t = v := by simpa using ht
    subst h7
    rw [List.length_append] at h6
    refine ⟨t, mem_filter.mpr ⟨by rw [mem_wordsOf, List.length_cons]; omega, by simpa using h5⟩,
      rfl⟩

omit [Inhabited β] in
theorem BadP_disjoint {a : β} {i P P' : ℕ} {π π' : List β} (h : Pat a P π) (h' : Pat a P' π')
    (hne : π ≠ π') : Disjoint (BadP a i π) (BadP a i π') := by
  apply disjoint_left.mpr
  rintro ⟨b, v⟩ h1 h2
  obtain ⟨a1, a2, a3⟩ := mem_filter.mp h1
  obtain ⟨_, b2, b3⟩ := mem_filter.mp h2
  have hg := (mem_filter.mp a1).2.1
  simp only at a2 a3 b2 b3 hg
  have l1 := h.2.1; have l2 := h'.2.1; have l3 := h.1; have l4 := h'.1
  rw [show π.length/2 = P-1 by omega] at a3
  rw [show π'.length/2 = P'-1 by omega] at b3
  have s1 := h.sq a2 a3
  have s2 := h'.sq b2 b3
  rcases Nat.lt_trichotomy P P' with c | c | c
  · exact two_starts s1 s2 c (by simpa using hg)
  · subst c
    apply hne
    rcases List.prefix_or_prefix_of_prefix a2 b2 with d | d
    · exact d.eq_of_length (by omega)
    · exact (d.eq_of_length (by omega)).symm
  · exact two_starts s2 s1 c (by simpa using hg)

/-- Any set of patterns bounds the growth from above. -/
theorem grow_le (a : β) (i : ℕ) (Q : Finset (List β))
    (hQ : ∀ π ∈ Q, π.length ≤ i+1 ∧ ∃ P, Pat a P π) :
    W β (i+1) + ∑ π ∈ Q, F π (i+1-π.length) ≤ (Fintype.card β - 1) * W β i := by
  rw [← W_grow a i]
  apply Nat.add_le_add_left
  rw [← sum_congr rfl fun π hπ => by
    obtain ⟨h1, P, h2⟩ := hQ π hπ; exact BadP_card h2 h1, ← card_biUnion]
  · apply card_le_card
    intro x hx
    obtain ⟨π, _, h⟩ := mem_biUnion.mp hx
    exact (mem_filter.mp h).1
  · intro π hπ π' hπ' hne
    obtain ⟨_, P, h2⟩ := hQ π hπ
    obtain ⟨_, P', h2'⟩ := hQ π' hπ'
    exact BadP_disjoint h2 h2' hne

/-- A set with all patterns of period at most `N` bounds the growth from below. -/
theorem grow_ge (a : β) (i N : ℕ) (_hN : 1 ≤ N) (Q : Finset (List β))
    (hQ : ∀ π ∈ Q, π.length ≤ i+1 ∧ ∃ P, Pat a P π)
    (hall : ∀ P π, Pat a P π → P ≤ N → π.length ≤ i+1 → π ∈ Q) :
    (Fintype.card β - 1) * W β i ≤ W β (i+1) + ∑ π ∈ Q, F π (i+1-π.length) +
      ∑ P ∈ (range (i+1)).filter (fun P => N < P), W β (i+1-P) := by
  rw [← W_grow a i, add_assoc]
  apply Nat.add_le_add_left
  let E : ℕ → Finset (β × List β) := fun P => (Bad a i).filter fun x => Sq (x.1 :: a :: x.2) 0 P
  have hsub : Bad a i ⊆ Q.biUnion (BadP a i) ∪ ((range (i+1)).filter (fun P => N < P)).biUnion
    E := by
    rintro ⟨b, v⟩ hx
    obtain ⟨h1, h2, h3⟩ := mem_filter.mp hx
    obtain ⟨h4, h5⟩ := mem_product.mp h1
    have hba := ne_of_mem_erase h4
    rw [mem_wordsOf] at h5
    simp only at h2 h3 h5 hba
    obtain ⟨st, P, hs⟩ := not_good h3
    obtain rfl : st = 0 := by
      by_contra hc
      apply not_good_drop hs (t := 1) (by omega)
      simpa using h2
    obtain ⟨h6, h7⟩ := pat_of_sq hba h2 hs
    have h8 := hs.2.1
    simp only [List.length_cons] at h8
    by_cases hP : P ≤ N
    · apply mem_union_left
      refine mem_biUnion.mpr ⟨_, hall P _ h6 hP (by rw [h6.2.1]; omega),
        mem_filter.mpr ⟨hx, List.take_prefix _ _, ?_⟩⟩
      have := h6.1
      rw [show ((a :: v).take (2*P-1)).length/2 = P-1 by rw [h6.2.1]; omega]
      exact h7
    · apply mem_union_right
      have := h6.1
      exact mem_biUnion.mpr ⟨P, mem_filter.mpr ⟨mem_range.mpr (by omega), by omega⟩,
        mem_filter.mpr ⟨hx, hs⟩⟩
  refine (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add ?_ ?_))
  · refine card_biUnion_le.trans (sum_le_sum fun π hπ => ?_)
    obtain ⟨h1, P, h2⟩ := hQ π hπ
    exact (BadP_card h2 h1).le
  · refine card_biUnion_le.trans (sum_le_sum fun P hP => ?_)
    obtain ⟨h1, h2⟩ := mem_filter.mp hP
    rw [mem_range] at h1
    -- keep the second copy and what follows
    have h0 : ∀ x ∈ E P, x.2.length = i ∧ x.1 ≠ a ∧ Good (a :: x.2) ∧ Sq (x.1 :: a :: x.2) 0 P := by
      intro x hx
      obtain ⟨h3, h4⟩ := mem_filter.mp hx
      obtain ⟨h5, h6, _⟩ := mem_filter.mp h3
      obtain ⟨h7, h8⟩ := mem_product.mp h5
      exact ⟨mem_wordsOf.mp h8, ne_of_mem_erase h7, h6, h4⟩
    have hPge : ∀ x ∈ E P, 2 ≤ P := fun x hx => by
      obtain ⟨_, h4, h5, h6⟩ := h0 x hx
      exact (pat_of_sq h4 h5 h6).1.1
    rw [show i+1-P = (i-P)+1 by omega, ← F_single a (i-P+1)]
    -- the second copy starts with `b a`; exchanging the two gives a word after `a b`
    apply card_le_card_of_injOn (fun x => x.1 :: (x.2.drop P).map (Equiv.swap a x.1))
    · intro x hx
      obtain ⟨h3, h4, h5, h6⟩ := h0 x hx
      have h7 := hPge x hx
      have h8 : (x.1 :: a :: x.2).drop P = x.1 :: a :: x.2.drop P := by
        obtain ⟨c1, c2, c3⟩ := h6
        simp only [List.length_cons, Nat.zero_add] at c2 c3
        have d1 := c3 0 (by omega)
        have d2 := c3 1 (by omega)
        have l1 : P < (x.1 :: a :: x.2).length := by simp; omega
        have l2 : P + 1 < (x.1 :: a :: x.2).length := by simp; omega
        rw [Nat.add_zero, List.getElem?_eq_getElem l1] at d1
        rw [List.getElem?_eq_getElem l2] at d2
        simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at d1 d2
        rw [List.drop_eq_getElem_cons l1, List.drop_eq_getElem_cons l2, ← d1]
        congr 1
        rw [show P + 1 + 1 = P + 2 by omega]
        congr 1
        exact d2.symm
      refine mem_coe.mpr (mem_filter.mpr ⟨by rw [mem_wordsOf]; simp; omega, ?_⟩)
      have h9 : Good ((x.1 :: a :: x.2).drop P) := by
        have : (x.1 :: a :: x.2).drop P = (a :: x.2).drop (P-1) := by
          conv_lhs => rw [show P = (P-1)+1 by omega, List.drop_succ_cons]
        rw [this]
        rw [← List.take_append_drop (P-1) (a :: x.2)] at h5
        exact h5.right
      rw [h8] at h9
      have h10 := (good_map (e := Equiv.swap a x.1)
        (fun c _ d _ h => (Equiv.swap a x.1).injective h)).mpr h9
      simpa using h10
    · rintro ⟨b, v⟩ hx ⟨b', v'⟩ hy he
      obtain ⟨e1, e2⟩ := List.cons.inj he
      simp only at e1 e2
      subst e1
      have e3 : v.drop P = v'.drop P := List.map_injective_iff.mpr (Equiv.swap a b).injective e2
      obtain ⟨h3, _, _, h6⟩ := h0 _ hx
      obtain ⟨h3', _, _, h6'⟩ := h0 _ hy
      have h7 := hPge _ hx
      simp only at h3 h3' h6 h6'
      have key : ∀ j : ℕ, v[P+j]? = v'[P+j]? := fun j => by
        have := congrArg (fun l : List β => l[j]?) e3
        simpa [List.getElem?_drop] using this
      congr 1
      apply List.ext_getElem?
      intro j
      -- positions of `b a v` are shifted by two
      have g : ∀ j : ℕ, (b :: a :: v)[j]? = (b :: a :: v')[j]? := by
        intro j
        induction j using Nat.strong_induction_on with
        | _ j ih =>
          rcases Nat.lt_or_ge j 2 with c | c
          · interval_cases j <;> rfl
          rcases Nat.lt_or_ge j (P+2) with d | d
          · rcases Nat.lt_or_ge j P with e | e
            · -- first copy, equal to the second
              have r1 := h6.2.2 j e
              have r2 := h6'.2.2 j e
              simp only [Nat.zero_add] at r1 r2
              rw [r1, r2, show P + j = (P + (j-2)) + 1 + 1 by omega]
              simp only [List.getElem?_cons_succ]
              exact key _
            · have r1 := h6.2.2 (j-P) (by omega)
              have r2 := h6'.2.2 (j-P) (by omega)
              simp only [Nat.zero_add] at r1 r2
              rw [show P + (j-P) = j by omega] at r1 r2
              rw [← r1, ← r2]
              exact ih _ (by omega)
          · have := key (j-2-P)
            rw [show P + (j-2-P) = j-2 by omega] at this
            rw [show j = (j-2)+1+1 by omega]
            simpa only [List.getElem?_cons_succ] using this
      have := g (j+2)
      simpa only [List.getElem?_cons_succ] using this

/-! ## The step for the ratio, and the table theorem -/

/-- The bounds for `W i / W (i+1)` follow from entries at lengths up to `i`. `Q` contains exactly
patterns, among them all with period at most `N`. -/
def GrowStep (x₀ : ℝ) (ρlo ρhi : ℕ → ℝ) (lo hi : List β → ℕ → ℝ) (i : ℕ) : Prop :=
  ∃ (a : β) (N : ℕ) (Q : Finset (List β)) (c d : List β → ℝ), 1 ≤ N ∧
    (∀ π ∈ Q, π.length ≤ i+1 ∧ ∃ P, Pat a P π) ∧
    (∀ P π, Pat a P π → P ≤ N → π.length ≤ i+1 → π ∈ Q) ∧
    (∀ π ∈ Q, TermLo ρlo lo i (π.length-1) π (c π) ∧ TermHi ρhi hi i (π.length-1) π (d π)) ∧
    1 ≤ ρhi (i+1) * ((Fintype.card β - 1) - ∑ π ∈ Q, d π - x₀^N/(1-x₀)) ∧
    ρlo (i+1) * ((Fintype.card β - 1) - ∑ π ∈ Q, c π) ≤ 1

theorem grow_step {x₀ : ℝ} (hx0 : 0 < x₀) (hx1 : x₀ < 1) {ρlo ρhi : ℕ → ℝ} {lo hi : List β → ℕ → ℝ}
    {i : ℕ}
    (h : GrowStep x₀ ρlo ρhi lo hi i) (h0 : ∀ k, 0 ≤ ρlo k) (h0' : ∀ k, 0 ≤ ρhi k)
      (h1 : ∀ k, ρhi k ≤ x₀)
    (hr : ∀ j, 1 ≤ j → j ≤ i → RatioLo β ρlo j ∧ RatioHi β ρhi j)
    (hv : ∀ j ≤ i, LoValid β lo j ∧ HiValid β hi j) :
    RatioLo β ρlo (i+1) ∧ RatioHi β ρhi (i+1) := by
  obtain ⟨a, N, Q, c, d, hN, h2, h3, h4, h5, h6⟩ := h
  have hq : 1 ≤ Fintype.card β := Fintype.card_pos_iff.mpr ⟨a⟩
  have hq1 : (Fintype.card β : ℝ) - 1 = ((Fintype.card β - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub hq, Nat.cast_one]
  have hw : (0:ℝ) ≤ W β i := by positivity
  have hlen : ∀ π ∈ Q, π.length - 1 ≤ i ∧ i + 1 - π.length = i - (π.length-1) := fun π hπ => by
    obtain ⟨b1, P, b2⟩ := h2 π hπ
    have := b2.1; have := b2.2.1
    omega
  have u1 : (W β (i+1) : ℝ) + ∑ π ∈ Q, (F π (i+1-π.length) : ℝ) ≤ (Fintype.card β - 1) * W β i := by
    have := grow_le a i Q h2
    rw [hq1]
    exact_mod_cast this
  have u2 : ((Fintype.card β : ℝ) - 1) * W β i ≤ W β (i+1) + ∑ π ∈ Q, (F π (i+1-π.length) : ℝ) +
      ∑ P ∈ (range (i+1)).filter (fun P => N < P), (W β (i+1-P) : ℝ) := by
    have := grow_ge a i N hN Q h2 h3
    rw [hq1]
    exact_mod_cast this
  have u3 : (∑ π ∈ Q, c π) * W β i ≤ ∑ π ∈ Q, (F π (i+1-π.length) : ℝ) := by
    rw [sum_mul]
    apply sum_le_sum
    intro π hπ
    obtain ⟨b1, b2⟩ := hlen π hπ
    rw [b2]
    exact (h4 π hπ).1.le b1 (hv _ (by omega)).1 (pr_le h0 (fun j c1 c2 => (hr j c1 c2).1) b1)
  have u4 : ∑ π ∈ Q, (F π (i+1-π.length) : ℝ) ≤ (∑ π ∈ Q, d π) * W β i := by
    rw [sum_mul]
    apply sum_le_sum
    intro π hπ
    obtain ⟨b1, b2⟩ := hlen π hπ
    rw [b2]
    exact (h4 π hπ).2.ge b1 (hv _ (by omega)).2 (le_pr h0' (fun j c1 c2 => (hr j c1 c2).2) b1)
  have u5 : ∑ P ∈ (range (i+1)).filter (fun P => N < P), (W β (i+1-P) : ℝ) ≤ x₀^N/(1-x₀) *
    W β i := by
    calc _ ≤ ∑ P ∈ (range (i+1)).filter (fun P => N < P), x₀^(P-1) * (W β i : ℝ) := by
          apply sum_le_sum
          intro P hP
          obtain ⟨b1, b2⟩ := mem_filter.mp hP
          rw [mem_range] at b1
          rw [show i+1-P = i-(P-1) by omega]
          refine (le_pr h0' (fun j c1 c2 => (hr j c1 c2).2) (by omega)).trans
            (mul_le_mul_of_nonneg_right ?_ hw)
          unfold pr
          calc _ ≤ ∏ _j ∈ range (P-1), x₀ := prod_le_prod (fun _ _ => h0' _) fun _ _ => h1 _
            _ = _ := by simp
      _ = (∑ m ∈ ((range (i+1)).filter (fun P => N < P)).image (fun P => P-1), x₀^m) * W β i := by
          rw [← sum_mul, sum_image]
          intro P hP P' hP' h
          have := (mem_filter.mp (mem_coe.mp hP)).2
          have := (mem_filter.mp (mem_coe.mp hP')).2
          simp only at h; omega
      _ ≤ _ := by
          apply mul_le_mul_of_nonneg_right _ hw
          apply geom_from hx0 hx1
          intro m hm
          obtain ⟨P, hP, rfl⟩ := mem_image.mp hm
          have := (mem_filter.mp hP).2
          omega
  unfold RatioLo RatioHi
  rw [Nat.add_sub_cancel]
  constructor
  · calc ρlo (i+1) * W β (i+1) ≤ ρlo (i+1) * (((Fintype.card β - 1) - ∑ π ∈ Q, c π) * W β i) := by
          apply mul_le_mul_of_nonneg_left _ (h0 _)
          rw [sub_mul]; linarith
      _ = (ρlo (i+1) * ((Fintype.card β - 1) - ∑ π ∈ Q, c π)) * W β i := by ring
      _ ≤ _ := mul_le_of_le_one_left hw h6
  · calc (W β i : ℝ) ≤ (ρhi (i+1) * ((Fintype.card β - 1) - ∑ π ∈ Q, d π - x₀^N/(1-x₀))) * W β i :=
          le_mul_of_one_le_left hw h5
      _ = ρhi (i+1) * (((Fintype.card β - 1) - ∑ π ∈ Q, d π - x₀^N/(1-x₀)) * W β i) := by ring
      _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left _ (h0' _)
          rw [sub_mul, sub_mul]; linarith

/-- **Soundness of a table.** `ρlo k` and `ρhi k` are claimed bounds for `W (k-1) / W k`, and `lo w
k`, `hi w k` for `F w k / W k`. Every ratio is known or passes its growth step, and every entry is
known (for example from an exact count, or trivially) or passes its step. Then all claims hold at
every length. -/
theorem table_sound {x₀ : ℝ} (hx0 : 0 < x₀) (hx1 : x₀ < 1) {ρlo ρhi : ℕ → ℝ}
    {lo hi : List β → ℕ → ℝ}
    (h0 : ∀ k, 0 ≤ ρlo k) (h0' : ∀ k, 0 ≤ ρhi k) (h1 : ∀ k, ρhi k ≤ x₀)
    (hrat : ∀ i, (RatioLo β ρlo (i+1) ∧ RatioHi β ρhi (i+1)) ∨ GrowStep x₀ ρlo ρhi lo hi i)
    (hhi : ∀ j w, w ≠ [] → Good w → (F w j : ℝ) ≤ hi w j * W β j ∨ HiStep ρlo lo hi j w)
    (hlo : ∀ j w, w ≠ [] → Good w → lo w j * W β j ≤ F w j ∨ LoStep x₀ ρhi lo hi j w) (k : ℕ) :
    (1 ≤ k → RatioLo β ρlo k ∧ RatioHi β ρhi k) ∧ LoValid β lo k ∧ HiValid β hi k := by
  have key : ∀ k, ∀ j, 1 ≤ j → j ≤ k → RatioLo β ρlo j ∧ RatioHi β ρhi j := by
    intro k
    induction k with
    | zero => intro j h2 h3; omega
    | succ i ih =>
      intro j h2 h3
      rcases Nat.lt_or_ge j (i+1) with c | c
      · exact ih j h2 (by omega)
      · obtain rfl : j = i+1 := by omega
        rcases hrat i with h | h
        · exact h
        · exact grow_step hx0 hx1 h h0 h0' h1 ih
            (entries_sound hx0 hx1 h0 h0' h1 i ih (fun j _ => hhi j) (fun j _ => hlo j))
  exact ⟨fun h => key k k h le_rfl,
    entries_sound hx0 hx1 h0 h0' h1 k (key k) (fun j _ => hhi j) (fun j _ => hlo j) k le_rfl⟩

end LargeLists
