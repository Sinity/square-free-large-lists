module

public import LargeLists.Main

/-!
# Payment of invalid words by fees, for any alphabet size and any payment rule

`countFrom_of_fees`: if nonnegative fees on the edges satisfy inequality (1) at every edge and
together cover the potential of all invalid words, constant lists are optimal.
`countFrom_of_weights`: the same when each invalid word distributes its charge, with arbitrary
nonnegative weights, over a finite set of its proper prefixes.

Nothing is assumed about the size `q` of the alphabet, except that it is not empty.
An edge `u → u c` is named by the word `u ++ [c]`.
-/

@[expose] public section

namespace LargeLists

open Finset
open scoped Classical

variable {α : Type} {β : Type} [Fintype β] [Inhabited β]

/-- `e` gives different names to the letters of `s`. -/
def Names (e : α → β) (s : List α) : Prop := ∀ a ∈ s, ∀ b ∈ s, e a = e b → a = b

/-- Inequality (1) at a fresh edge after `u`, with `j` letters still to come. Here
`S = suf (q-1) u`, and `o` is the letter that leaves the current alphabet. Every letter `y` is
allowed, in particular `y = o`. -/
def FeeIneq (β : Type) [Fintype β] [Inhabited β] (u : List α) (j : ℕ) (fee : ℝ) : Prop :=
  ∀ G o, suf (Fintype.card β) u = G ++ o :: suf (Fintype.card β - 1) u →
    o ∉ suf (Fintype.card β - 1) u →
    (suf (Fintype.card β - 1) u).toFinset.card = Fintype.card β - 1 →
    ∀ e : α → β, Names e (suf (Fintype.card β) u) → ∀ y : β,
      (F ((suf (Fintype.card β) u).map e ++ [y]) j : ℝ) + fee ≤
        F ((suf (Fintype.card β - 1) u).map e ++ [e o]) j

/-- The exchange without fee, while fewer than `q` letters have occurred: repeating a letter
leaves at most as many continuations as writing a new one. -/
def Exchange (β : Type) [Fintype β] [Inhabited β] (u : List α) (j : ℕ) : Prop :=
  (suf (Fintype.card β) u).toFinset.card < Fintype.card β →
    ∀ e : α → β, Names e (suf (Fintype.card β) u) →
      ∀ y ∈ (suf (Fintype.card β) u).map e, ∀ o, o ∉ (suf (Fintype.card β) u).map e →
        F ((suf (Fintype.card β) u).map e ++ [y]) j ≤ F ((suf (Fintype.card β) u).map e ++ [o]) j

/-- The potential inequality at a vertex `u` with children `u c`, `c ∈ C`. -/
theorem vertex_of_ineq (hq : 1 ≤ Fintype.card β) {u : List α} (C : Finset α)
    (hC : C.card = Fintype.card β) (j : ℕ) (fee : α → ℝ)
    (h0 : ∀ c ∈ C, ¬ Fresh (Fintype.card β) u c → fee c ≤ 0)
    (h1 : ∀ c ∈ C, Fresh (Fintype.card β) u c → FeeIneq β u j (fee c))
    (h3' : Exchange β u j) :
    (Pot β (j+1) u : ℝ) ≤ ∑ c ∈ C, ((Pot β j (u ++ [c]) : ℝ) - fee c) := by
  set q := Fintype.card β with hqdef
  set S := suf q u with hS
  obtain ⟨e, he⟩ := exists_naming (β := β) S (suf_card _ _)
  rw [Pot_eq hS.symm he, F_succ, Nat.cast_sum]
  obtain ⟨g, hg⟩ := Finset.exists_equiv_extend_of_card_eq (α := ↥C) (t := (univ : Finset β))
    (by rw [Fintype.card_coe, hC, card_univ]) (s := univ.filter fun c : ↥C => c.val ∈ S)
    (f := fun c => e c.val) (subset_univ _) (by
      intro a ha b hb hab
      have ha' := (mem_filter.mp (mem_coe.mp ha)).2
      have hb' := (mem_filter.mp (mem_coe.mp hb)).2
      exact Subtype.ext (he _ ha' _ hb' hab))
  let φ : ↥C ≃ β := g.trans (Equiv.subtypeUnivEquiv (fun x => mem_univ x))
  have hφ : ∀ c : ↥C, c.val ∈ S → φ c = e c.val := fun c hc =>
    hg c (mem_filter.mpr ⟨mem_univ _, hc⟩)
  rw [← Equiv.sum_comp φ, ← sum_coe_sort C]
  apply sum_le_sum
  rintro ⟨c, hcC⟩ _
  by_cases hcS : c ∈ S
  · rw [hφ _ hcS]
    have h2 := h0 c hcC (fun h => h.2 hcS)
    have h3 : suf q (u ++ [c]) = S ++ [c] := suf_snoc_mem hcS
    have h4 : Pot β j (u ++ [c]) = F (S.map e ++ [e c]) j := by
      rw [Pot_eq h3 (e := e)]
      · simp
      · have : ∀ a ∈ S ++ [c], a ∈ S := by
          intro a ha
          rcases List.mem_append.mp ha with h | h
          · exact h
          · rw [List.mem_singleton.mp h]; exact hcS
        exact fun a ha b hb => he a (this a ha) b (this b hb)
    rw [h4]; simp only; linarith
  generalize φ ⟨c, hcC⟩ = b
  simp only
  by_cases hcard : S.toFinset.card = q
  · -- a fresh letter
    have hf : Fresh q u c := ⟨hcard, hcS⟩
    obtain ⟨G, o, k1, k2, k3, k4, k5⟩ := hf.split (by omega)
    have hsub : ∀ a ∈ o :: suf (q-1) u, a ∈ S := fun a ha => by
      rw [hS, k1]; exact List.mem_append_right _ ha
    have h3 := suf_snoc_fresh (by omega) hf
    have h4 : Pot β j (u ++ [c]) = F ((suf (q-1) u).map e ++ [e o]) j := by
      rw [Pot_eq h3 (naming_update k4 (e := e) (b := e o)
        (fun a ha b hb => he a (hsub a (by simp [ha])) b (hsub b (by simp [hb]))) ?_),
          map_update k4]
      intro h
      obtain ⟨a, ha, hae⟩ := List.mem_map.mp h
      have := he a (hsub a (by simp [ha])) o (hsub o (by simp)) hae
      exact k2 (this ▸ ha)
    rw [h4]
    have := h1 c hcC hf G o k1 k2 k3 e he b
    linarith
  · -- fewer than `q` letters so far
    have h2 := h0 c hcC (fun h => hcard h.1)
    have hcu : u.toFinset.card ≤ q := by
      by_contra hn
      obtain ⟨_, _, _, _, h⟩ := suf_split (m := q) (u := u) (by omega)
      exact hcard h
    have hSu : S = u := suf_self hcu
    have hlt : S.toFinset.card < q := lt_of_le_of_ne (suf_card _ _) hcard
    have h3 : suf q (u ++ [c]) = S ++ [c] := by
      rw [hSu]; apply suf_self
      rw [← hSu, card_snoc hcS]; omega
    have key : (F (S.map e ++ [b]) j : ℝ) ≤ Pot β j (u ++ [c]) := by
      by_cases hb : b ∈ S.map e
      · obtain ⟨b₀, hb₀⟩ : ∃ b₀, b₀ ∉ S.map e := by
          by_contra hn
          push Not at hn
          have h5 : (univ : Finset β) ⊆ S.toFinset.image e := by
            intro x _
            obtain ⟨a, ha, rfl⟩ := List.mem_map.mp (hn x)
            exact mem_image_of_mem _ (List.mem_toFinset.mpr ha)
          have := (card_le_card h5).trans card_image_le
          rw [card_univ] at this
          omega
        rw [Pot_eq h3 (naming_update hcS he hb₀), map_update hcS]
        exact_mod_cast h3' hlt e he b hb b₀ hb₀
      · rw [Pot_eq h3 (naming_update hcS he hb), map_update hcS]
    linarith

/-! ## Summation over the tree -/

variable {choices : List α → Finset α} {n : ℕ}

/-- **Fees.** Suppose that every list has `q` letters, that the fees are nonnegative and
together cover the potential of the invalid words, and that at every valid vertex `u`
* no fee is taken on an edge that is not fresh,
* inequality (1) holds on every fresh edge,
* the exchange without fee holds while fewer than `q` letters have occurred.
Then the lists allow at least as many square-free words as constant lists. -/
theorem countFrom_of_fees (hq : 1 ≤ Fintype.card β)
    (hc : ∀ u : List α, u.length < n → (choices u).card = Fintype.card β)
    (fee : List α → ℝ) (hfee0 : ∀ v, 0 ≤ fee v)
    (hbal : ∑ w ∈ Err β choices n, (Pot β (n - w.length) w : ℝ) ≤
      ∑ d ∈ range n, ∑ v ∈ valid choices (d+1), fee v)
    (h0 : ∀ u, Path choices [] u → Good u → u.length < n → ∀ c ∈ choices u,
      ¬ Fresh (Fintype.card β) u c → fee (u ++ [c]) ≤ 0)
    (h1' : ∀ u, Path choices [] u → Good u → u.length < n → ∀ c ∈ choices u,
      Fresh (Fintype.card β) u c → FeeIneq β u (n - (u.length+1)) (fee (u ++ [c])))
    (h2' : ∀ u, Path choices [] u → Good u → u.length < n → Exchange β u (n - (u.length+1))) :
    F ([] : List β) n ≤ countFrom choices [] n := by
  have hgn : ∀ γ : Type, Good ([] : List γ) := fun γ => by
    rw [good_iff]; rintro s p ⟨h, h', -⟩; simp at h'; omega
  set Ω := Err β choices n with hΩ
  -- one level
  let Φ : ℕ → ℝ := fun d => ∑ w ∈ valid choices d, (Pot β (n-d) w : ℝ)
  have hstep : ∀ d < n, Φ d ≤ Φ (d+1) + ∑ w ∈ Ω.filter (fun w => w.length = d+1),
    (Pot β (n - w.length) w : ℝ) -
      ∑ v ∈ valid choices (d+1), fee v := by
    intro d hdn
    have s1 : Φ d ≤ ∑ v ∈ valid choices d, ∑ c ∈ choices v,
        ((Pot β (n-(d+1)) (v ++ [c]) : ℝ) - fee (v ++ [c])) := by
      apply sum_le_sum
      intro v hv
      obtain ⟨h1, h2⟩ := mem_filter.mp hv
      have h3 := (mem_nodes.mp h1).1
      have h5 := (mem_nodes.mp h1).2
      have h4 := vertex_of_ineq hq (choices v) (hc v (by omega)) (n-(d+1)) (fun c => fee (v ++ [c]))
        (fun c hcv hf => h0 v h5 h2 (by omega) c hcv hf)
        (fun c hcv hf => by
          have := h1' v h5 h2 (by omega) c hcv hf
          rwa [h3] at this)
        (by
          have := h2' v h5 h2 (by omega)
          rwa [h3] at this)
      rwa [show n - (d+1) + 1 = n - d by omega] at h4
    rw [sum_children d (fun w => (Pot β (n-(d+1)) w : ℝ) - fee w)] at s1
    rw [← sum_filter_add_sum_filter_not _ Good] at s1
    have s2 : ((nodes choices (d+1)).filter (fun w => Good w.dropLast)).filter Good =
        valid choices (d+1) := by
      ext w
      simp only [valid, mem_filter]
      constructor
      · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩
        refine ⟨⟨h1, ?_⟩, h2⟩
        have hne : w ≠ [] := by rintro rfl; have := (mem_nodes.mp h1).1; simp at this
        rw [← List.dropLast_append_getLast hne] at h2
        exact h2.left
    rw [s2, sum_sub_distrib] at s1
    have s3 : ∑ w ∈ ((nodes choices (d+1)).filter (fun w => Good w.dropLast)).filter (fun w =>
      ¬ Good w),
        ((Pot β (n-(d+1)) w : ℝ) - fee w) ≤ ∑ w ∈ Ω.filter (fun w => w.length = d+1),
          (Pot β (n - w.length) w : ℝ) := by
      calc _ ≤ ∑ w ∈ ((nodes choices (d+1)).filter (fun w => Good w.dropLast)).filter (fun w =>
               ¬ Good w),
            (if w ∈ Ω then (Pot β (n - w.length) w : ℝ) else 0) := by
            apply sum_le_sum
            intro w hw
            obtain ⟨h1, h2⟩ := mem_filter.mp hw
            obtain ⟨h3, h4⟩ := mem_filter.mp h1
            obtain ⟨h5, h6⟩ := mem_nodes.mp h3
            have h7 := hfee0 w
            split
            · rw [h5]; linarith
            · rename_i h8
              have : Pot β (n-(d+1)) w = 0 := by
                apply Pot_bad
                intro h9
                exact h8 (mem_Err.mpr ⟨by omega, h6, h4, h2, h9⟩)
              rw [this]; simpa using h7
        _ = ∑ w ∈ (((nodes choices (d+1)).filter (fun w => Good w.dropLast)).filter (fun w =>
          ¬ Good w)).filter
              (fun w => w ∈ Ω), (Pot β (n - w.length) w : ℝ) := by rw [sum_filter (fun w => w ∈ Ω)]
        _ ≤ _ := by
            apply sum_le_sum_of_subset_of_nonneg
            · intro w hw
              obtain ⟨h1, h2⟩ := mem_filter.mp hw
              have h3 := (mem_filter.mp (mem_filter.mp h1).1).1
              exact mem_filter.mpr ⟨h2, (mem_nodes.mp h3).1⟩
            · intro w _ _; exact Nat.cast_nonneg _
    simp only [Φ]
    linarith
  have hsum : ∀ m ≤ n, Φ 0 ≤ Φ m + ∑ d ∈ range m, ∑ w ∈ Ω.filter (fun w => w.length = d+1),
    (Pot β (n - w.length) w : ℝ) -
      ∑ d ∈ range m, ∑ v ∈ valid choices (d+1), fee v := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      have h1 := ih (by omega)
      have h2 := hstep m (by omega)
      rw [sum_range_succ, sum_range_succ]
      linarith
  have hbal' : ∑ d ∈ range n, ∑ w ∈ Ω.filter (fun w => w.length = d+1),
    (Pot β (n - w.length) w : ℝ) ≤
      ∑ w ∈ Ω, (Pot β (n - w.length) w : ℝ) := by
    rw [← sum_biUnion]
    · apply sum_le_sum_of_subset_of_nonneg
      · intro w hw
        obtain ⟨d, _, h⟩ := mem_biUnion.mp hw
        exact (mem_filter.mp h).1
      · intro w _ _; exact Nat.cast_nonneg _
    · intro a _ b _ hab
      apply disjoint_left.mpr
      intro w h1 h2
      have h1 := (mem_filter.mp h1).2
      have h2 := (mem_filter.mp h2).2
      omega
  have hfin := hsum n le_rfl
  have h00 : Φ 0 = F ([] : List β) n := by
    have : valid choices 0 = {[]} := by
      unfold valid nodes continuations
      rw [filter_singleton, if_pos (hgn α)]
    simp only [Φ]
    rw [this, sum_singleton, Nat.sub_zero, Pot_eq (s := []) (by simp [suf]) (e :=
      naming β ([] : List α)) (by simp)]
    simp
  have hnn : Φ n ≤ countFrom choices [] n := by
    simp only [Φ, Nat.sub_self]
    calc _ ≤ ∑ w ∈ valid choices n, (1:ℝ) := by
          apply sum_le_sum; intro w _
          have : Pot β 0 w ≤ 1 := by
            unfold Pot; rw [F_zero]; split <;> simp
          exact_mod_cast this
      _ = _ := by
          rw [sum_const, nsmul_eq_mul, mul_one]
          simp only [countFrom, valid, nodes, List.nil_append]
  have : (F ([] : List β) n : ℝ) ≤ countFrom choices [] n := by linarith
  exact_mod_cast this

/-- The fee of the edge `v` when the word `w` asks the edges in `P w` to pay `charge w` with the
weights `wt w`. -/
noncomputable def feeOf (β : Type) [Fintype β] [Inhabited β] (choices : List α → Finset α) (n : ℕ)
    (P : List α → Finset (List α)) (wt : List α → List α → ℝ) (charge : List α → ℝ)
    (v : List α) : ℝ :=
  ∑ w ∈ (Err β choices n).filter (fun w => v ∈ P w), wt w v * charge w

/-- **Weights.** Every invalid word `w` has a finite set `P w` of payers. They are nonempty proper
prefixes of `w`, and their weights are nonnegative and add up to at least one. `charge w` may be
any upper bound for the potential of `w`. If the resulting fees satisfy the conditions of
`countFrom_of_fees`, constant lists are optimal. -/
theorem countFrom_of_weights (hq : 1 ≤ Fintype.card β)
    (hc : ∀ u : List α, u.length < n → (choices u).card = Fintype.card β)
    (P : List α → Finset (List α)) (wt : List α → List α → ℝ) (charge : List α → ℝ)
    (hch : ∀ w ∈ Err β choices n, (Pot β (n - w.length) w : ℝ) ≤ charge w)
    (hP : ∀ w ∈ Err β choices n, ∀ v ∈ P w, v ≠ [] ∧ ∃ r, r ≠ [] ∧ w = v ++ r)
    (hwt : ∀ w ∈ Err β choices n, ∀ v ∈ P w, 0 ≤ wt w v)
    (hone : ∀ w ∈ Err β choices n, 1 ≤ ∑ v ∈ P w, wt w v)
    (h0 : ∀ u, Path choices [] u → Good u → u.length < n → ∀ c ∈ choices u,
      ¬ Fresh (Fintype.card β) u c → feeOf β choices n P wt charge (u ++ [c]) ≤ 0)
    (h1 : ∀ u, Path choices [] u → Good u → u.length < n → ∀ c ∈ choices u,
      Fresh (Fintype.card β) u c →
        FeeIneq β u (n - (u.length+1)) (feeOf β choices n P wt charge (u ++ [c])))
    (h2 : ∀ u, Path choices [] u → Good u → u.length < n → Exchange β u (n - (u.length+1))) :
    F ([] : List β) n ≤ countFrom choices [] n := by
  have hch0 : ∀ w ∈ Err β choices n, 0 ≤ charge w := fun w hw =>
    (Nat.cast_nonneg _).trans (hch w hw)
  refine countFrom_of_fees hq hc (feeOf β choices n P wt charge) ?_ ?_ h0 h1 h2
  · intro v
    apply sum_nonneg
    intro w hw
    obtain ⟨h3, h4⟩ := mem_filter.mp hw
    exact mul_nonneg (hwt w h3 v h4) (hch0 w h3)
  · set V := (range n).biUnion (fun d => valid choices (d+1)) with hV
    have hPV : ∀ w ∈ Err β choices n, ∀ v ∈ P w, v ∈ V := by
      intro w hw v hv
      obtain ⟨h3, r, h4, h5⟩ := hP w hw v hv
      obtain ⟨h6, h7, h8, _⟩ := mem_Err.mp hw
      have l1 := congrArg List.length h5
      have l2 := List.length_pos_iff.mpr h3
      have l3 := List.length_pos_iff.mpr h4
      rw [List.length_append] at l1
      exact mem_biUnion.mpr ⟨v.length - 1, mem_range.mpr (by omega), mem_filter.mpr
        ⟨mem_nodes.mpr ⟨by omega, h7.prefix h5⟩, good_of_parent h8 h5 h4⟩⟩
    have e1 : ∑ d ∈ range n, ∑ v ∈ valid choices (d+1), feeOf β choices n P wt charge v =
        ∑ v ∈ V, feeOf β choices n P wt charge v := by
      rw [hV, sum_biUnion]
      intro a _ b _ hab
      apply disjoint_left.mpr
      intro w h1 h2
      have h1 := (mem_nodes.mp (mem_filter.mp h1).1).1
      have h2 := (mem_nodes.mp (mem_filter.mp h2).1).1
      omega
    rw [e1]
    unfold feeOf
    simp only [sum_filter]
    rw [sum_comm]
    apply sum_le_sum
    intro w hw
    rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr (hPV w hw), ← sum_mul]
    calc (Pot β (n - w.length) w : ℝ) ≤ 1 * charge w := by rw [one_mul]; exact hch w hw
      _ ≤ _ := mul_le_mul_of_nonneg_right (hone w hw) (hch0 w hw)

end LargeLists
