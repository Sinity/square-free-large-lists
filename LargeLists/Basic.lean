module

public import Mathlib

@[expose] public section

/-!
# Squares, words and counting functions

Definitions used in the statements come first. `SquareFree`, `listCount`,
`continuations` and `countFrom` are the definitions of the three-letter
development (`SquareFree/Core.lean`, `SquareFree/Adaptive.lean`), unchanged.
`wordCount q` replaces `ternaryCount`.
-/

namespace LargeLists

open Finset
open scoped Classical

/-- In every pair of adjacent, equally long nonempty blocks, at least one
corresponding pair of letters differs. Positions are indexed from zero. -/
def SquareFree {α : Type} {n : ℕ} (w : Fin n → α) : Prop :=
  ∀ (start len : ℕ), 0 < len → (h : start + 2 * len ≤ n) →
    ∃ j : Fin len,
      w ⟨start + j.val, by omega⟩ ≠ w ⟨start + len + j.val, by omega⟩

/-- The number of square-free words of length `n` on a fixed alphabet of `q` letters. -/
noncomputable def wordCount (q n : ℕ) : ℕ :=
  (Finset.univ.filter (fun w : Fin n → Fin q => SquareFree w)).card

/-- The number of square-free words whose letter at each position `i` is in `L i`. -/
noncomputable def listCount {α : Type} {n : ℕ} (L : Fin n → Finset α) : ℕ :=
  (Finset.univ.filter
    (fun w : (i : Fin n) → ↥(L i) => SquareFree (fun i => (w i).val))).card

/-- A word with no factor `u u`, `u` nonempty. -/
def Good {α : Type} (w : List α) : Prop :=
  ∀ (x u y : List α), u ≠ [] → w ≠ x ++ u ++ u ++ y

/-- All words of length `n` that can follow the prefix `u`, when the letters
allowed after a word `v` are those in `choices v`. -/
noncomputable def continuations {α : Type} (choices : List α → Finset α) (u : List α) :
    ℕ → Finset (List α)
  | 0 => {[]}
  | n+1 => (choices u).biUnion fun a =>
      (continuations choices (u ++ [a]) n).image (List.cons a)

/-- Number of continuations making the whole word square-free. -/
noncomputable def countFrom {α : Type} (choices : List α → Finset α) (u : List α) (n : ℕ) : ℕ :=
  ((continuations choices u n).filter fun v => Good (u ++ v)).card

variable {α β : Type}

/-! ## Squares by position -/

/-- A square of period `p` starting at position `s`. -/
def Sq (w : List α) (s p : ℕ) : Prop :=
  0 < p ∧ s + 2 * p ≤ w.length ∧ ∀ i < p, w[s+i]? = w[s+p+i]?

theorem good_iff (w : List α) : Good w ↔ ∀ s p, ¬ Sq w s p := by
  constructor
  · rintro h s p ⟨hp, hl, he⟩
    apply h (w.take s) ((w.drop s).take p) (w.drop (s+2*p))
    · intro h0
      have := congrArg List.length h0
      simp at this
      omega
    · have e : (w.drop s).take p = (w.drop (s+p)).take p := by
        apply List.ext_getElem?
        intro i
        by_cases hi : i < p
        · simp only [List.getElem?_take, hi, ite_true, List.getElem?_drop]
          exact he i hi
        · simp [hi]
      have h1 : w.drop (s+p) = (w.drop (s+p)).take p ++ w.drop (s+2*p) := by
        conv_lhs => rw [← List.take_append_drop p (w.drop (s+p))]
        rw [List.drop_drop]
        congr 2
        omega
      have h2 : w.drop s = (w.drop s).take p ++ w.drop (s+p) := by
        conv_lhs => rw [← List.take_append_drop p (w.drop s)]
        rw [List.drop_drop]
      conv_lhs => rw [← List.take_append_drop s w, h2, h1, ← e]
      simp only [List.append_assoc]
  · rintro h x u y hu rfl
    apply h x.length u.length
    refine ⟨List.length_pos_iff.mpr hu, by simp; omega, ?_⟩
    intro i hi
    have a1 : (x ++ u ++ u ++ y)[x.length + i]? = u[i]? := by
      rw [List.append_assoc, List.append_assoc, List.getElem?_append_right (by omega),
        List.getElem?_append_left (by omega), Nat.add_sub_cancel_left]
    have a2 : (x ++ u ++ u ++ y)[x.length + u.length + i]? = u[i]? := by
      rw [List.append_assoc, List.getElem?_append_right (by simp),
        List.getElem?_append_left (by simp; omega), List.length_append, Nat.add_sub_cancel_left]
    rw [a1, a2]

theorem not_good {w : List α} (h : ¬ Good w) : ∃ s p, Sq w s p := by
  rw [good_iff] at h
  push Not at h
  exact h

theorem Good.infix {x w y : List α} (h : Good (x ++ w ++ y)) : Good w := by
  rintro a u b hu rfl
  exact h (x ++ a) u (b ++ y) hu (by simp)

theorem Good.right {x w : List α} (h : Good (x ++ w)) : Good w :=
  Good.infix (x := x) (y := []) (by simpa using h)

theorem Good.left {w y : List α} (h : Good (w ++ y)) : Good w :=
  Good.infix (x := []) (y := y) (by simpa using h)

theorem good_map {w : List α} {e : α → β} (he : ∀ a ∈ w, ∀ b ∈ w, e a = e b → a = b) :
    Good (w.map e) ↔ Good w := by
  rw [good_iff, good_iff]
  apply forall_congr'; intro s
  apply forall_congr'; intro p
  apply not_congr
  unfold Sq
  rw [List.length_map]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, fun i hi => ?_⟩
    have := h3 i hi
    have l1 : s + i < w.length := by omega
    have l2 : s + p + i < w.length := by omega
    simp only [List.getElem?_map, List.getElem?_eq_getElem l1, List.getElem?_eq_getElem l2,
      Option.map_some, Option.some.injEq] at this ⊢
    exact he _ (List.getElem_mem _) _ (List.getElem_mem _) this
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, fun i hi => ?_⟩
    simp only [List.getElem?_map, h3 i hi]

/-! ## Words over a finite alphabet -/

section Fin
variable [Fintype β]

/-- All words of length `k`. -/
noncomputable def wordsOf (β : Type) [Fintype β] (k : ℕ) : Finset (List β) :=
  (univ : Finset (Fin k → β)).image List.ofFn

@[simp] theorem mem_wordsOf {k : ℕ} {v : List β} : v ∈ wordsOf β k ↔ v.length = k := by
  unfold wordsOf
  simp only [mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨f, rfl⟩; simp
  · rintro rfl; exact ⟨v.get, List.ofFn_get v⟩

/-- Number of words `v` of length `k` with `s v` square-free. -/
noncomputable def F (s : List β) (k : ℕ) : ℕ := ((wordsOf β k).filter fun v => Good (s ++ v)).card

theorem F_zero (s : List β) : F s 0 = if Good s then 1 else 0 := by
  have : wordsOf β 0 = {[]} := by ext v; simp
  unfold F
  rw [this, filter_singleton]
  split <;> simp_all

theorem F_succ (s : List β) (k : ℕ) : F s (k+1) = ∑ a, F (s ++ [a]) k := by
  unfold F
  have : (wordsOf β (k+1)).filter (fun v => Good (s ++ v)) =
      univ.biUnion fun a => ((wordsOf β k).filter fun v => Good (s ++ [a] ++ v)).image
        (List.cons a) := by
    ext v
    simp only [mem_filter, mem_wordsOf, mem_biUnion, mem_univ, true_and, mem_image]
    constructor
    · rintro ⟨h1, h2⟩
      cases v with
      | nil => simp at h1
      | cons a v => exact ⟨a, v, ⟨by simpa using h1, by simpa using h2⟩, rfl⟩
    · rintro ⟨a, v, ⟨h1, h2⟩, rfl⟩
      exact ⟨by simpa using h1, by simpa using h2⟩
  rw [this, card_biUnion]
  · apply sum_congr rfl
    intro a _
    exact card_image_of_injective _ List.cons_injective
  · intro a _ b _ hne
    apply disjoint_left.mpr
    intro v ha hb
    obtain ⟨s, _, rfl⟩ := mem_image.mp ha
    obtain ⟨t, _, ht⟩ := mem_image.mp hb
    exact hne (List.cons.inj ht).1.symm

theorem F_append (x s : List β) (k : ℕ) : F (x ++ s) k ≤ F s k := by
  apply card_le_card
  intro v hv
  rw [mem_filter] at hv ⊢
  exact ⟨hv.1, Good.right (x := x) (by simpa using hv.2)⟩

theorem F_bad {s : List β} (h : ¬ Good s) (k : ℕ) : F s k = 0 := by
  unfold F
  rw [card_eq_zero, filter_eq_empty_iff]
  intro v _ hv
  exact h hv.left

theorem F_perm (π : β ≃ β) (s : List β) (k : ℕ) : F (s.map π) k = F s k := by
  unfold F
  symm
  apply card_bij (fun v _ => v.map π)
  · intro v hv
    simp only [mem_filter, mem_wordsOf, List.length_map] at hv ⊢
    refine ⟨hv.1, ?_⟩
    rw [← List.map_append, good_map (fun a _ b _ h => π.injective h)]
    exact hv.2
  · intro a _ b _ h
    exact List.map_injective_iff.mpr π.injective h
  · intro v hv
    simp only [mem_filter, mem_wordsOf] at hv
    refine ⟨v.map π.symm, ?_, by simp⟩
    simp only [mem_filter, mem_wordsOf, List.length_map]
    refine ⟨hv.1, ?_⟩
    rw [← good_map (e := π) (fun a _ b _ h => π.injective h)]
    simpa using hv.2

/-- An injective partial map extends to a permutation. -/
theorem exists_perm (s : Finset β) (f : β → β) (hf : Set.InjOn f s) :
    ∃ π : β ≃ β, ∀ a ∈ s, π a = f a := by
  obtain ⟨g, hg⟩ := Finset.exists_equiv_extend_of_card_eq (t := (univ : Finset β))
    (card_univ.symm) (s := s) (f := f) (subset_univ _) hf
  exact ⟨g.trans (Equiv.subtypeUnivEquiv (fun x => mem_univ x)), fun a ha => hg a ha⟩

theorem F_rename {s : List α} {e e' : α → β} (he : ∀ a ∈ s, ∀ b ∈ s, e a = e b → a = b)
    (he' : ∀ a ∈ s, ∀ b ∈ s, e' a = e' b → a = b) (k : ℕ) :
    F (s.map e) k = F (s.map e') k := by
  have hc : ∀ x ∈ s.map e, ∃ a ∈ s, e a = x := by simp
  let f : β → β := fun x => if h : x ∈ s.map e then e' (hc x h).choose else x
  have hfe : ∀ a ∈ s, f (e a) = e' a := by
    intro a ha
    have h : e a ∈ s.map e := List.mem_map_of_mem ha
    simp only [f, h, dite_eq_left]
    have := (hc _ h).choose_spec
    rw [he _ this.1 _ ha this.2]
  obtain ⟨π, hπ⟩ := exists_perm (s.map e).toFinset f (by
    intro x hx y hy hxy
    simp only [List.coe_toFinset, Set.mem_ofPred_eq] at hx hy
    obtain ⟨a, ha, rfl⟩ := hc x hx
    obtain ⟨b, hb, rfl⟩ := hc y hy
    rw [hfe a ha, hfe b hb] at hxy
    rw [he' a ha b hb hxy])
  rw [← F_perm π (s.map e), List.map_map]
  congr 1
  apply List.map_congr_left
  intro a ha
  have h : e a ∈ (s.map e).toFinset := by simpa using ⟨a, ha, rfl⟩
  rw [Function.comp_apply, hπ _ h, hfe a ha]

variable [Inhabited β]

/-- Number of square-free continuations of a single letter. -/
noncomputable def W (β : Type) [Fintype β] [Inhabited β] (k : ℕ) : ℕ := F [(default : β)] k

theorem F_single (y : β) (k : ℕ) : F [y] k = W β k := by
  have := F_perm (Equiv.swap y default) [y] k
  simpa [W] using this.symm

theorem good_single (y : α) : Good [y] := by
  rw [good_iff]
  rintro s p ⟨h1, h2, -⟩
  simp at h2
  omega

theorem W_zero : W β 0 = 1 := by
  unfold W
  rw [F_zero, ite_eq_left (good_single _)]

theorem F_le_W {s : List β} (h : s ≠ []) (k : ℕ) : F s k ≤ W β k := by
  obtain ⟨t, y, rfl⟩ : ∃ t y, s = t ++ [y] := ⟨_, _, (List.dropLast_append_getLast h).symm⟩
  exact (F_append t [y] k).trans_eq (F_single y k)

/-! ## Counting words with forced letters -/

/-- The letters of `v` at positions `m ≤ i < L` repeat those `P` places earlier in `h v`. -/
def Forced (h v : List β) (P m L : ℕ) : Prop :=
  ∀ i, m ≤ i → i < L → v[i]? = (h ++ v)[h.length + i - P]?

omit [Fintype β] [Inhabited β] in
theorem forced_agree {h v v' : List β} {P m L : ℕ} (hh : h ≠ []) (hP : 0 < P)
    (hv : Forced h v P m L) (hv' : Forced h v' P m L) (he : v.take m = v'.take m) :
    v.take L = v'.take L := by
  have hl := List.length_pos_iff.mpr hh
  have key : ∀ i, i < L → v[i]? = v'[i]? := by
    intro i
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      intro hi
      by_cases him : i < m
      · have := congrArg (fun l => l[i]?) he
        simpa [List.getElem?_take, him] using this
      · rw [hv i (by omega) hi, hv' i (by omega) hi]
        by_cases hc : h.length + i - P < h.length
        · rw [List.getElem?_append_left hc, List.getElem?_append_left hc]
        · rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega)]
          exact ih _ (by omega) (by omega)
  apply List.ext_getElem?
  intro i
  by_cases hi : i < L
  · simp [hi, key i hi]
  · simp [hi]

theorem count_forced (h : List β) (y : β) (S : Finset (List β)) {k P m L : ℕ}
    (hS : ∀ v ∈ S, v.length = k ∧ Good (y :: v) ∧ Forced h v P m L)
    (hh : h ≠ []) (hP : 0 < P) (hmk : m ≤ k) : S.card ≤ W β m * W β (k - L) := by
  have h1 : (S.image (List.take m)).card ≤ W β m := by
    rw [← F_single y m]
    apply card_le_card
    intro v hv
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hv
    rw [mem_filter, mem_wordsOf]
    refine ⟨by simp [(hS u hu).1, hmk], ?_⟩
    have := (hS u hu).2.1
    rw [← List.take_append_drop m u, ← List.cons_append] at this
    exact this.left
  rw [mul_comm]
  refine (card_le_mul_card_image (f := List.take m) S (W β (k-L)) ?_).trans
    (Nat.mul_le_mul_left _ h1)
  intro c hc
  obtain ⟨v₀, hv₀, rfl⟩ := mem_image.mp hc
  have hall : ∀ v ∈ S.filter (fun x => x.take m = v₀.take m), v.take L = v₀.take L := by
    intro v hv
    rw [mem_filter] at hv
    exact forced_agree hh hP (hS v hv.1).2.2 (hS v₀ hv₀).2.2 hv.2
  refine le_trans ?_ (F_le_W (s := y :: v₀.take L) (by simp) (k-L))
  apply card_le_card_of_injOn (List.drop L)
  · intro v hv
    have h2 := hall v hv
    have hv' := (mem_filter.mp hv).1
    simp only [coe_filter, Set.mem_ofPred_eq, mem_wordsOf, List.length_drop, (hS v hv').1, true_and]
    rw [← h2, List.cons_append, List.take_append_drop]
    exact (hS v hv').2.1
  · intro v hv v' hv' heq
    rw [← List.take_append_drop L v, ← List.take_append_drop L v', hall v hv, hall v' hv']
    rw [show v.drop L = v'.drop L from heq]

end Fin

end LargeLists
