module

public import FourLists.Kills

/-!
# Repeating a letter against writing a new one

`S` is square-free, `y` occurs in `S` and `o` does not. `window`: with `j` letters to come, only the
last `j - 1` letters of `S` matter after `S o`. `exchange_window` reduces the exchange without fee
to these letters, and `exchange_kills` compares the two counts through their kills. Nothing depends
on the size of the alphabet.
-/

public section

namespace LargeLists

open Finset
open scoped Classical

variable {β : Type}

/-- A square that contains a letter `o` which does not occur before has it in its first half. -/
theorem new_first_half {S u : List β} {o : β} (hS : Good S) (ho : o ∉ S) {st p : ℕ}
    (hs : Sq (S ++ [o] ++ u) st p) (h : st ≤ S.length) : S.length + 1 ≤ st + p := by
  by_contra hc
  obtain ⟨h1, h2, h3⟩ := hs
  have ho1 : (S ++ [o] ++ u)[S.length]? = some o := by simp
  rcases Nat.lt_or_ge S.length (st + 2*p) with c | c
  · have := h3 (S.length - (st+p)) (by omega)
    rw [show st + p + (S.length - (st+p)) = S.length by omega, ho1, List.append_assoc,
      List.getElem?_append_left (by omega)] at this
    exact ho (List.mem_of_getElem? this)
  · apply not_good_take ⟨h1, h2, h3⟩ c
    rw [List.append_assoc, List.take_left]
    exact hS

theorem good_snoc_new {S : List β} {o : β} (hS : Good S) (ho : o ∉ S) : Good (S ++ [o]) := by
  by_contra hn
  obtain ⟨st, p, hs⟩ := not_good hn
  have h1 := hs.1
  have h2 := hs.2.1
  rw [List.length_append, List.length_singleton] at h2
  have := new_first_half (u := []) hS ho (by simpa using hs) (by omega)
  omega

variable [Fintype β] [Inhabited β]

omit [Inhabited β] in
theorem window {x V : List β} {o : β} (hS : Good (x ++ V)) (ho : o ∉ x ++ V) {j : ℕ}
    (hj : j ≤ V.length + 1) : F (x ++ V ++ [o]) j = F (V ++ [o]) j := by
  apply le_antisymm
  · rw [List.append_assoc]; exact F_append _ _ _
  apply card_le_card
  intro v hv
  obtain ⟨h1, h2⟩ := mem_filter.mp hv
  refine mem_filter.mpr ⟨h1, ?_⟩
  rw [mem_wordsOf] at h1
  by_contra hn
  obtain ⟨st, p, hs⟩ := not_good hn
  have c1 : st < x.length := by
    by_contra hc
    apply not_good_drop hs (t := x.length) (by omega)
    rwa [List.append_assoc, List.append_assoc, List.drop_left, ← List.append_assoc]
  have c2 := new_first_half hS ho hs (by rw [List.length_append]; omega)
  have c3 := hs.2.1
  simp only [List.length_append, List.length_singleton] at c2 c3
  omega

omit [Inhabited β] in
/-- The exchange without fee needs to be checked only for the last letters of `S`. -/
theorem exchange_window {x V : List β} {o y : β} (hS : Good (x ++ V)) (ho : o ∉ x ++ V) {j : ℕ}
    (hj : j ≤ V.length + 1) (h : y ∈ V → F (V ++ [y]) j ≤ F (V ++ [o]) j) :
    F (x ++ V ++ [y]) j ≤ F (x ++ V ++ [o]) j := by
  rw [window hS ho hj]
  refine (show F (x ++ V ++ [y]) j ≤ F (V ++ [y]) j by
    rw [List.append_assoc]; exact F_append _ _ _).trans ?_
  by_cases hy : y ∈ V
  · exact h hy
  · have hoV : o ∉ V := fun h => ho (List.mem_append_right _ h)
    have e : (V ++ [o]).map (Equiv.swap y o) = V ++ [y] := by
      rw [List.map_append]
      congr 1
      · conv_rhs => rw [← List.map_id V]
        apply List.map_congr_left
        intro a ha
        exact Equiv.swap_apply_of_ne_of_ne (by rintro rfl; exact hy ha)
          (by rintro rfl; exact hoV ha)
      · simp
    rw [← e, F_perm]

/-- **Comparison through kills.** `σ` exchanges `y` and `o`. `K₁` holds words that are lost after
`S y` only (none a prefix of another). `K₂` must contain every minimal word of at most `M` letters
that is lost after `S o` only. -/
theorem exchange_kills {B R : List β} {o y : β} (hS : Good (B ++ y :: R)) (ho : o ∉ B ++ y :: R)
    (hy : y ∉ R) (k M : ℕ) (K₁ K₂ : Finset (List β))
    (h1 : ∀ p ∈ K₁, ¬ Good (B ++ y :: R ++ [y] ++ p.map (Equiv.swap y o)))
    (hfree : ∀ p ∈ K₁, ∀ p' ∈ K₁, p <+: p' → p = p')
    (h2 : ∀ p, p ≠ [] → Good (B ++ y :: R ++ [y] ++ p) →
      ¬ Good (B ++ y :: R ++ [o] ++ p.map (Equiv.swap y o)) →
      Good (B ++ y :: R ++ [o] ++ p.dropLast.map (Equiv.swap y o)) →
      p.length ≤ M → p.length ≤ k → p ∈ K₂) :
    F (B ++ y :: R ++ [y]) k + ∑ p ∈ K₁, Fp (B ++ y :: R ++ [o]) p k ≤
      F (B ++ y :: R ++ [o]) k + ∑ p ∈ K₂, Fp (B ++ y :: R ++ [y]) p k +
        ∑ x ∈ pairs (R.length+2) ((B ++ y :: R).length+1) M k, W β (k - (x.1 + x.2)) := by
  set S := B ++ y :: R with hSdef
  set σ := Equiv.swap y o with hσ
  have hlen : S.length = B.length + 1 + R.length := by simp [hSdef]; omega
  have hσσ : ∀ v : List β, (v.map σ).map σ = v := fun v => by
    rw [List.map_map]; conv_rhs => rw [← List.map_id v]
    apply List.map_congr_left; intro a _; simp [hσ]
  have hσinj : Function.Injective (List.map σ) := List.map_injective_iff.mpr σ.injective
  have hgm : ∀ v : List β, Good (v.map σ) ↔ Good v := fun v =>
    good_map (fun a _ b _ h => σ.injective h)
  set X := (wordsOf β k).filter fun v => Good (S ++ [y] ++ v) with hX
  set Y := (wordsOf β k).filter fun v => Good (S ++ [o] ++ v.map σ) with hY
  have cX : F (S ++ [y]) k = X.card := rfl
  -- renaming the continuation
  have ren : ∀ P : List β → Prop, ((wordsOf β k).filter fun v => P (v.map σ)).card =
      ((wordsOf β k).filter P).card := by
    intro P
    apply card_bij (fun v _ => v.map σ)
    · intro v hv
      obtain ⟨a, b⟩ := mem_filter.mp hv
      exact mem_filter.mpr ⟨by rw [mem_wordsOf] at a ⊢; simpa using a, b⟩
    · intro a _ b _ h; exact hσinj h
    · intro v hv
      obtain ⟨a, b⟩ := mem_filter.mp hv
      exact ⟨v.map σ, mem_filter.mpr ⟨by rw [mem_wordsOf] at a ⊢; simpa using a, by rwa [hσσ]⟩,
        hσσ v⟩
  have cY : F (S ++ [o]) k = Y.card := (ren fun v => Good (S ++ [o] ++ v)).symm
  have hXY : X.card + (Y \ X).card = Y.card + (X \ Y).card := by
    rw [add_comm X.card, card_sdiff_add_card, add_comm Y.card, card_sdiff_add_card, union_comm]
  have b1 : ∑ p ∈ K₁, Fp (S ++ [o]) p k ≤ (Y \ X).card := by
    refine (hit_ge (S ++ [o]) k (fun v => Good (S ++ [y] ++ v.map σ)) K₁ ?_ hfree).trans
      (le_of_eq ?_)
    · rintro p hp v ⟨t, rfl⟩ h
      rw [List.map_append, ← List.append_assoc] at h
      exact h1 p hp h.left
    · refine Eq.trans ?_ ((ren fun v => Good (S ++ [o] ++ v) ∧
        ¬ Good (S ++ [y] ++ v.map σ)).symm.trans ?_)
      · congr
      congr 1
      ext v
      simp only [hX, hY, mem_filter, mem_sdiff, hσσ]
      tauto
  have b2 : (X \ Y).card ≤ ∑ p ∈ K₂, Fp (S ++ [y]) p k +
      ∑ x ∈ pairs (R.length+2) (S.length+1) M k, W β (k - (x.1 + x.2)) := by
    have e : X \ Y = (wordsOf β k).filter fun v => Good (S ++ [y] ++ v) ∧
      ¬ Good (S ++ [o] ++ v.map σ) := by
      ext v; simp only [hX, hY, mem_filter, mem_sdiff]; tauto
    rw [e]
    refine (hit_le (S ++ [y]) k (fun v => Good (S ++ [o] ++ v.map σ))
      (fun v => Good (S ++ [o] ++ (v.take M).map σ) ∧ ¬ Good (S ++ [o] ++ v.map σ)) K₂ ?_).trans
      (Nat.add_le_add_left ?_ _)
    · intro v hv h3 h4
      have hSo : Good (S ++ [o]) := good_snoc_new hS ho
      obtain ⟨e, e1, e2, e3, e4⟩ := exists_first (Q := fun v => Good (S ++ [o] ++ v.map σ))
        (by simpa using hSo) h4
      by_cases he : e ≤ M
      · left
        refine ⟨v.take e, h2 _ ?_ ?_ e3 ?_ (by rw [List.length_take]; omega)
          (by rw [List.length_take]; omega), List.take_prefix _ _⟩
        · intro h
          have := congrArg List.length h
          rw [List.length_take, List.length_nil] at this
          omega
        · rw [← List.take_append_drop e v, ← List.append_assoc] at h3
          exact h3.left
        · rw [dropLast_take e1 e2]; exact e4 _ (by omega)
      · right; exact ⟨e4 M (by omega), h4⟩
    · -- the long ones
      set T := (wordsOf β k).filter fun v => Good (S ++ [y] ++ v) ∧
        (Good (S ++ [o] ++ (v.take M).map σ) ∧ ¬ Good (S ++ [o] ++ v.map σ)) with hT
      let D : ℕ × ℕ → Finset (List β) := fun x => T.filter fun v => Cen (S ++ [o]) (v.map σ) x.1 x.2
      have goal : T.card ≤ ∑ x ∈ pairs (R.length+2) (S.length+1) M k, W β (k - (x.1 + x.2)) := by
        have hsub : T ⊆ (pairs (R.length+2) (S.length+1) M k).biUnion D := by
          intro v hv
          obtain ⟨a1, a2, a3, a4⟩ := mem_filter.mp hv
          rw [mem_wordsOf] at a1
          obtain ⟨st, p, hsq⟩ := not_good a4
          have hl : (S ++ [o]).length = S.length + 1 := by simp
          have c1 : S.length + 1 + M < st + 2*p := by
            by_contra hc
            apply not_good_take hsq (L := (S ++ [o]).length + M) (by omega)
            rwa [List.take_length_add_append, ← List.map_take]
          have hoy : Good ([o] ++ v.map σ) := by
            have : [o] ++ v.map σ = ([y] ++ v).map σ := by simp [hσ]
            rw [this, hgm]
            rw [List.append_assoc] at a2
            exact a2.right
          have c2 : st < S.length := by
            by_contra hc
            apply not_good_drop hsq (t := S.length) (by omega)
            rwa [List.append_assoc, List.drop_left]
          have c3 := new_first_half hS ho hsq (by omega)
          have c4 : st ≤ B.length := by
            by_contra hc
            -- the square lies after the last `y`, so it is also a square after `S y`
            have e1 : (S ++ [o] ++ v.map σ).drop (B.length+1) = (R ++ [y] ++ v).map σ := by
              have e2 : S ++ [o] ++ v.map σ = (B ++ [y]) ++ (R ++ [o] ++ v.map σ) := by simp [hSdef]
              have e3 : R.map σ = R := by
                conv_rhs => rw [← List.map_id R]
                apply List.map_congr_left
                intro a ha
                exact Equiv.swap_apply_of_ne_of_ne (by rintro rfl; exact hy ha)
                  (by rintro rfl; exact ho (List.mem_append_right _ (List.mem_cons_of_mem _ ha)))
              rw [e2, show B.length + 1 = (B ++ [y]).length by simp, List.drop_left]
              rw [List.map_append, List.map_append, e3]; simp [hσ]
            apply not_good_drop hsq (t := B.length+1) (by omega)
            rw [e1, hgm]
            have e4 : S ++ [y] ++ v = (B ++ [y]) ++ (R ++ [y] ++ v) := by simp [hSdef]
            rw [e4] at a2
            exact a2.right
          have c5 := hsq.2.1
          rw [List.length_append, hl, List.length_map] at c5
          refine mem_biUnion.mpr ⟨(p - ((S ++ [o]).length - st), (S ++ [o]).length - st), ?_,
            mem_filter.mpr ⟨hv, cen_of_sq hsq (by omega) (by omega)⟩⟩
          simp only [pairs, mem_filter, mem_product, mem_range, mem_Icc]
          omega
        refine (card_le_card hsub).trans (card_biUnion_le.trans (sum_le_sum fun x hx => ?_))
        simp only [pairs, mem_filter, mem_product, mem_range, mem_Icc] at hx
        rw [← card_image_of_injective (D x) hσinj]
        apply cen_count (x := S) (l := o) _ (by omega)
        intro u hu
        obtain ⟨v, hv, rfl⟩ := mem_image.mp hu
        obtain ⟨a1, a2⟩ := mem_filter.mp hv
        obtain ⟨a3, a4, _⟩ := mem_filter.mp a1
        refine ⟨by rw [mem_wordsOf] at a3; simpa using a3, ?_, a2⟩
        have : [o] ++ v.map σ = ([y] ++ v).map σ := by simp [hσ]
        rw [this, hgm]
        rw [List.append_assoc] at a4
        exact a4.right
      refine le_trans (le_of_eq ?_) goal
      congr
  rw [cX, cY]
  omega

end LargeLists
