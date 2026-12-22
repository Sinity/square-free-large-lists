module

public import LargeLists.Gap

@[expose] public section

/-!
# Words after which every letter completes a square

If `S` is square-free and `S y`, `S y'` end in squares of periods `p < p'` with `y ≠ y'`, then
`2 p ≤ p'`. So a word that is dead for four letters has at least 15 letters.
-/

namespace LargeLists

open Finset
open scoped Classical

variable {α : Type}

/-- Each letter of `S` completes a square after `S`. -/
def Dead (S : List α) : Prop := ∀ y ∈ S, ¬ Good (S ++ [y])

/-- `S y` ends in a square of period `p`. -/
def Ends (S : List α) (y : α) (p : ℕ) : Prop :=
  1 ≤ p ∧ 2*p ≤ S.length + 1 ∧ S[S.length - p]? = some y ∧
    ∀ i, 1 ≤ i → i < p → S[S.length - i]? = S[S.length - i - p]?

theorem exists_ends {S : List α} {y : α} (hS : Good S) (h : ¬ Good (S ++ [y])) : ∃ p, Ends S y p := by
  by_contra hn
  apply h
  apply good_snoc hS
  intro P h1 h2 h3
  apply hn
  refine ⟨P, h1, h2, ?_, ?_⟩
  · have := h3 0 (by omega)
    rw [Nat.sub_zero, mid_mid, mid_left (by omega)] at this
    exact this.symm
  · intro i hi1 hi2
    have := h3 i hi2
    rwa [mid_left (by omega), mid_left (by omega)] at this

theorem ends_double {S : List α} {y y' : α} {p p' : ℕ} (hS : Good S) (h : Ends S y p)
    (h' : Ends S y' p') (hlt : p < p') : 2*p ≤ p' := by
  by_contra hc
  obtain ⟨a1, a2, a3, a4⟩ := h
  obtain ⟨b1, b2, b3, b4⟩ := h'
  -- the letters at distance `p` and `p'` agree, which is a square of period `p' - p`
  apply (good_iff _).mp hS (S.length - p - 2*(p'-p)) (p'-p)
  refine ⟨by omega, by omega, fun t ht => ?_⟩
  have c1 := a4 (p'-p-t) (by omega) (by omega)
  have c2 := b4 (p'-p-t) (by omega) (by omega)
  rw [c1] at c2
  rw [show S.length - p - 2*(p'-p) + t = S.length - (p'-p-t) - p' by omega,
    show S.length - p - 2*(p'-p) + (p'-p) + t = S.length - (p'-p-t) - p by omega]
  exact c2.symm

theorem doubling (m : ℕ) : ∀ P : Finset ℕ, P.card = m+1 → (∀ a ∈ P, 1 ≤ a) →
    (∀ a ∈ P, ∀ b ∈ P, a < b → 2*a ≤ b) → ∃ a ∈ P, 2^m ≤ a := by
  induction m with
  | zero =>
    intro P h1 h2 _
    obtain ⟨a, ha⟩ := card_pos.mp (by omega : 0 < P.card)
    exact ⟨a, ha, by simpa using h2 a ha⟩
  | succ m ih =>
    intro P h1 h2 h3
    have hne : P.Nonempty := card_pos.mp (by omega)
    set b := P.max' hne with hb
    have hbP : b ∈ P := P.max'_mem hne
    obtain ⟨a, ha, h4⟩ := ih (P.erase b) (by rw [card_erase_of_mem hbP]; omega)
      (fun a ha => h2 a (mem_of_mem_erase ha))
      (fun a ha c hc => h3 a (mem_of_mem_erase ha) c (mem_of_mem_erase hc))
    have h5 : a < b := lt_of_le_of_ne (P.le_max' a (mem_of_mem_erase ha)) (ne_of_mem_erase ha)
    have := h3 a (mem_of_mem_erase ha) b hbP h5
    exact ⟨b, hbP, by rw [pow_succ]; omega⟩

theorem dead_length {S : List α} (hS : Good S) (h4 : 4 ≤ S.toFinset.card) (hD : Dead S) :
    15 ≤ S.length := by
  have h1 : ∀ y ∈ S.toFinset, ∃ p, Ends S y p := fun y hy =>
    exists_ends hS (hD y (List.mem_toFinset.mp hy))
  choose! p hp using h1
  obtain ⟨Y, hY, hYc⟩ := exists_subset_card_eq h4
  have hinj : Set.InjOn p (Y : Set α) := by
    intro a ha b hb hab
    have h2 := (hp a (hY ha)).2.2.1
    have h3 := (hp b (hY hb)).2.2.1
    rw [hab, h3] at h2
    exact (Option.some.inj h2).symm
  obtain ⟨a, ha, h5⟩ := doubling 3 (Y.image p) (by rw [card_image_of_injOn hinj, hYc])
    (by
      intro a ha
      obtain ⟨y, hy, rfl⟩ := mem_image.mp ha
      exact (hp y (hY hy)).1)
    (by
      intro a ha b hb hab
      obtain ⟨y, hy, rfl⟩ := mem_image.mp ha
      obtain ⟨y', hy', rfl⟩ := mem_image.mp hb
      exact ends_double hS (hp y (hY hy)) (hp y' (hY hy')) hab)
  obtain ⟨y, hy, rfl⟩ := mem_image.mp ha
  have := (hp y (hY hy)).2.1
  omega

end LargeLists
