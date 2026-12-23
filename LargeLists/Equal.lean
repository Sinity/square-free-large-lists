module

public import LargeLists.Main

@[expose] public section

/-!
# Adaptive lists that attain the bound

If after every word all its letters are offered again, the number of square-free words is
that of the constant lists, whatever the new letters are.
-/

namespace LargeLists

open Finset
open scoped Classical

variable {α β : Type} [Fintype β]

theorem countFrom_succ (choices : List α → Finset α) (u : List α) (k : ℕ) :
    countFrom choices u (k + 1) = ∑ c ∈ choices u, countFrom choices (u ++ [c]) k := by
  unfold countFrom
  rw [continuations, filter_biUnion, card_biUnion]
  · refine sum_congr rfl fun c _ => ?_
    rw [filter_image, card_image_of_injective _ (List.cons_injective)]
    simp
  · intro c _ c' _ hne
    rw [Function.onFun, disjoint_left]
    intro v hv hv'
    obtain ⟨_, _, rfl⟩ := mem_image.mp (mem_filter.mp hv).1
    obtain ⟨_, _, h⟩ := mem_image.mp (mem_filter.mp hv').1
    exact hne (List.cons.inj h).1.symm

/-- Equality below a word `h` with at most `q` letters, named by `e` in the constant alphabet. -/
theorem countFrom_eq {choices : List α → Finset α} (k : ℕ) {h : List α} {e : α → β}
    (he : ∀ a ∈ h, ∀ b ∈ h, e a = e b → a = b)
    (hc : ∀ v, v.length < k → Path choices h v → Good (h ++ v) →
      (choices (h ++ v)).card = Fintype.card β ∧ ∀ a ∈ h ++ v, a ∈ choices (h ++ v)) :
    countFrom choices h k = F (h.map e) k := by
  induction k generalizing h e with
  | zero =>
    rw [F_zero, if_congr (good_map he) rfl rfl]
    unfold countFrom continuations
    rw [filter_singleton, List.append_nil]
    split <;> simp
  | succ k ih =>
    by_cases hg : Good h
    · obtain ⟨hC, hsub⟩ := by
        simpa using hc [] (by simp) (by intro p c r hp; simp at hp) (by simpa using hg)
      obtain ⟨g, hge⟩ := Finset.exists_equiv_extend_of_card_eq (α := ↥(choices h))
        (t := (univ : Finset β)) (by rw [Fintype.card_coe, hC, card_univ])
        (s := univ.filter fun c => c.val ∈ h) (f := fun c => e c.val) (subset_univ _) (by
          intro a ha b hb hab
          exact Subtype.ext (he _ (mem_filter.mp (mem_coe.mp ha)).2 _
            (mem_filter.mp (mem_coe.mp hb)).2 hab))
      let φ : ↥(choices h) ≃ β := g.trans (Equiv.subtypeUnivEquiv fun x => mem_univ x)
      have hφ (c : ↥(choices h)) (hch : c.val ∈ h) : φ c = e c.val :=
        hge c (mem_filter.mpr ⟨mem_univ _, hch⟩)
      rw [countFrom_succ, F_succ, ← Equiv.sum_comp φ, ← sum_coe_sort (choices h)]
      refine sum_congr rfl fun c _ => ?_
      obtain ⟨e', h1, h2⟩ : ∃ e' : α → β, (h ++ [c.val]).map e' = h.map e ++ [φ c] ∧
          ∀ a ∈ h ++ [c.val], ∀ b ∈ h ++ [c.val], e' a = e' b → a = b := by
        by_cases hch : c.val ∈ h
        · refine ⟨e, by simp [hφ c hch], ?_⟩
          have : ∀ a ∈ h ++ [c.val], a ∈ h := by
            intro a ha
            rcases List.mem_append.mp ha with h | h
            · exact h
            · rwa [List.mem_singleton.mp h]
          exact fun a ha b hb => he a (this a ha) b (this b hb)
        · refine ⟨Function.update e c.val (φ c), map_update hch e _, naming_update hch he ?_⟩
          intro hm
          obtain ⟨a, ha, hae⟩ := List.mem_map.mp hm
          rw [← hφ ⟨a, hsub a ha⟩ ha] at hae
          exact hch (congrArg Subtype.val (φ.injective hae) ▸ ha)
      rw [← h1]
      refine ih h2 fun v hv hp hgv => ?_
      have := hc (c.val :: v) (by simpa using hv) ?_ (by simpa using hgv)
      · simpa using this
      · intro p a r hpr
        cases p with
        | nil =>
          obtain ⟨rfl, -⟩ := List.cons.inj hpr
          simp
        | cons b p =>
          obtain ⟨rfl, hpr'⟩ := List.cons.inj hpr
          simpa using hp p a r hpr'
    · rw [F_bad (by rwa [good_map he])]
      unfold countFrom
      rw [card_eq_zero, filter_eq_empty_iff]
      exact fun v _ hv => hg hv.left

end LargeLists
