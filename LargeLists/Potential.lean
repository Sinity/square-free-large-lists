module

public import LargeLists.Charge

@[expose] public section

/-!
# The potential, and its decrease at one vertex

`Pot k w` counts the square-free continuations by `k` letters of the last `q` distinct letters of
`w`, over an alphabet of size `q`.
-/

namespace LargeLists

open Finset
open scoped Classical

variable {α : Type} (β : Type) [Fintype β] [Inhabited β]

noncomputable def naming (w : List α) : α → β :=
  (exists_naming (β := β) (suf (Fintype.card β) w) (suf_card _ _)).choose

noncomputable def Pot (k : ℕ) (w : List α) : ℕ :=
  F ((suf (Fintype.card β) w).map (naming β w)) k

variable {β}

theorem Pot_eq {w s : List α} (hs : suf (Fintype.card β) w = s) {e : α → β}
    (he : ∀ a ∈ s, ∀ b ∈ s, e a = e b → a = b) (k : ℕ) : Pot β k w = F (s.map e) k := by
  subst hs
  exact F_rename (exists_naming (β := β) (suf (Fintype.card β) w) (suf_card _ _)).choose_spec he k

theorem Pot_bad {w : List α} (h : ¬ Good (suf (Fintype.card β) w)) (k : ℕ) : Pot β k w = 0 := by
  apply F_bad
  rwa [good_map (e := naming β w)
    (exists_naming (β := β) (suf (Fintype.card β) w) (suf_card _ _)).choose_spec]

theorem Pot_le_W (hq : 1 ≤ Fintype.card β) {w : List α} (hw : w ≠ []) (k : ℕ) :
    Pot β k w ≤ W β k := by
  apply F_le_W
  obtain ⟨t, c, rfl⟩ : ∃ t c, w = t ++ [c] := ⟨_, _, (List.dropLast_append_getLast hw).symm⟩
  have := (suf_max (m := Fintype.card β) (s := [c]) (u := t ++ [c]) (List.suffix_append _ _)
    (by simpa using hq)).length_le
  intro h
  rw [List.map_eq_nil_iff] at h
  rw [h] at this
  simp at this

omit [Fintype β] [Inhabited β] in
theorem map_update {l : List α} {c : α} (hc : c ∉ l) (e : α → β) (b : β) :
    (l ++ [c]).map (Function.update e c b) = l.map e ++ [b] := by
  rw [List.map_append]
  congr 1
  · apply List.map_congr_left
    intro a ha
    exact Function.update_of_ne (by rintro rfl; exact hc ha) _ _
  · simp

omit [Fintype β] [Inhabited β] in
theorem naming_update {l : List α} {c : α} (hc : c ∉ l) {e : α → β} {b : β}
    (he : ∀ a ∈ l, ∀ a' ∈ l, e a = e a' → a = a') (hb : b ∉ l.map e) :
    ∀ a ∈ l ++ [c], ∀ a' ∈ l ++ [c],
      Function.update e c b a = Function.update e c b a' → a = a' := by
  have h1 : ∀ a ∈ l, Function.update e c b a = e a := fun a ha =>
    Function.update_of_ne (by rintro rfl; exact hc ha) _ _
  have h2 : ∀ a ∈ l, e a ≠ b := fun a ha h => hb (h ▸ List.mem_map_of_mem ha)
  intro a ha a' ha' h
  rw [List.mem_append, List.mem_singleton] at ha ha'
  rcases ha with ha | rfl <;> rcases ha' with ha' | rfl
  · rw [h1 a ha, h1 a' ha'] at h; exact he a ha a' ha' h
  · rw [h1 a ha, Function.update_self] at h; exact absurd h (h2 a ha)
  · rw [h1 a' ha', Function.update_self] at h; exact absurd h.symm (h2 a' ha')
  · rfl

/-- The potential inequality at a valid vertex `u` with children `u c`, `c ∈ C`. -/
theorem vertex (hq : 5 ≤ Fintype.card β) {u : List α} (hu : Good u) (C : Finset α)
    (hC : C.card = Fintype.card β) (j : ℕ) (fee : α → ℝ)
    (h0 : ∀ c, ¬ Fresh (Fintype.card β) u c → fee c ≤ 0)
    (h1 : ∀ c, Fresh (Fintype.card β) u c → FeeOk β u j (fee c)) :
    (Pot β (j+1) u : ℝ) ≤ ∑ c ∈ C, ((Pot β j (u ++ [c]) : ℝ) - fee c) := by
  set q := Fintype.card β with hqdef
  set S := suf q u with hS
  obtain ⟨e, he⟩ := exists_naming (β := β) S (suf_card _ _)
  have hSg : Good S := by
    obtain ⟨t, ht⟩ := suf_suffix q u
    rw [← ht] at hu; exact hu.right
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
    have h2 := h0 c (fun h => h.2 hcS)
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
        (fun a ha b hb => he a (hsub a (by simp [ha])) b (hsub b (by simp [hb]))) ?_), map_update k4]
      intro h
      obtain ⟨a, ha, hae⟩ := List.mem_map.mp h
      have := he a (hsub a (by simp [ha])) o (hsub o (by simp)) hae
      exact k2 (this ▸ ha)
    rw [h4]
    have := fee_ok hq hu j (fee c) k1 k2 k3 e he (h1 c hf) b
    linarith
  · -- fewer than `q` letters so far
    have h2 := h0 c (fun h => hcard h.1)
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
        exact (gap_ne hq ((good_map he).mpr hSg) hb₀ hb j).1
      · rw [Pot_eq h3 (naming_update hcS he hb), map_update hcS]
    linarith

end LargeLists
