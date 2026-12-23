module

public import FourLists.Counts
public import FourLists.Step

/-!
# Upper entries

`upper_of_check`: if every node of the upper trie passes `upperNode`, then every upper entry is
known (lengths 0 to 9, from the counts) or passes `HiStep` (lengths from 10 on).
-/

@[expose] public section

namespace LargeLists.Check

open LargeLists Finset
open scoped Classical

/-- Lower entries read from a trie; they do not depend on the length. -/
noncomputable def lowF (D : ℕ) (L : Trie) (w : List (Fin 4)) (_ : ℕ) : ℝ :=
    (Trie.find (code w) L : ℝ) / D

theorem exists_word : ∀ (m p : ℕ), p < 4^m → ∃ w : List (Fin 4), w.length = m ∧ enc w = p
  | 0, p, h => ⟨[], rfl, by simp at h; subst h; rfl⟩
  | m+1, p, h => by
    obtain ⟨w, h1, h2⟩ := exists_word m (p/4) (by rw [pow_succ] at h; omega)
    refine ⟨w ++ [Fin.ofNat 4 p], by simp [h1], ?_⟩
    rw [enc_snoc, h2, show (Fin.ofNat 4 p).val = p % 4 from rfl]; omega

theorem clash_of_prefix {p q : List (Fin 4)} (h : p <+: q ∨ q <+: p) :
    clash p.length (enc p) q.length (enc q) = true := by
  have key : ∀ p q : List (Fin 4), p <+: q → shr (enc q) (q.length - p.length) = enc p := by
    rintro p _ ⟨t, rfl⟩
    rw [enc_shr, List.length_append, Nat.add_sub_cancel_left, Nat.add_sub_cancel,
      List.take_left' rfl]
  unfold clash
  split
  · rename_i h1
    have h1 := Nat.le_of_ble_eq_true h1
    have h2 : p <+: q := by
      rcases h with h | h
      · exact h
      · rw [h.eq_of_length (le_antisymm h.length_le h1)]
    rw [show Nat.sub q.length p.length = q.length - p.length from rfl, key p q h2]
    exact Nat.beq_refl _
  · rename_i h1
    have h1 : ¬ p.length ≤ q.length := fun hc => by
      rw [show Nat.ble p.length q.length = true from Nat.ble_eq_true_of_le hc] at h1; cases h1
    have h2 : q <+: p := h.resolve_left fun h => h1 h.length_le
    rw [show Nat.sub p.length q.length = p.length - q.length from rfl, key q p h2]
    exact Nat.beq_refl _

abbrev pack (q : List (Fin 4)) : ℕ × ℕ := (q.length, enc q)

theorem free_spec {p : List (Fin 4)} : ∀ qs : List (List (Fin 4)),
    free p.length (enc p) (qs.map pack) = true →
    ∀ q ∈ qs, ¬ (p <+: q ∨ q <+: p)
  | [], _, q, hq => by simp at hq
  | q' :: qs, h, q, hq => by
    rw [List.map_cons] at h
    unfold free at h
    split at h
    · cases h
    rename_i h1
    rcases List.mem_cons.mp hq with rfl | hq
    · intro hc
      rw [clash_of_prefix hc] at h1; cases h1
    · exact free_spec qs h q hq

/-- In a list without prefixes a word begins only itself. -/
theorem prefix_eq : ∀ {qs : List (List (Fin 4))}, (qs.Pairwise fun p q => ¬ (p <+: q ∨ q <+: p)) →
    ∀ p ∈ qs, ∀ q ∈ qs, p <+: q → p = q
  | [], _, p, hp, _, _, _ => by simp at hp
  | a :: qs, h, p, hp, q, hq, hpq => by
    obtain ⟨h1, h2⟩ := List.pairwise_cons.mp h
    rcases List.mem_cons.mp hp with rfl | hp' <;> rcases List.mem_cons.mp hq with rfl | hq'
    · rfl
    · exact absurd (Or.inl hpq) (h1 q hq')
    · exact absurd (Or.inr hpq) (h1 p hp')
    · exact prefix_eq h2 p hp' q hq' hpq

theorem map_sum_div (f : List (Fin 4) → ℕ) (d : ℝ) : ∀ qs : List (List (Fin 4)),
    (qs.map fun q => (f q : ℝ) / d).sum = ((qs.map f).sum : ℕ) / d
  | [] => by simp
  | q :: qs => by
    rw [List.map_cons, List.sum_cons, map_sum_div f d qs, List.map_cons, List.sum_cons,
      Nat.cast_add, add_div]

theorem killsOk_spec {w : List (Fin 4)} : ∀ ps : Words, killsOk (enc w) w.length ps = true →
    ∃ qs : List (List (Fin 4)), ps = qs.map pack ∧ (∀ q ∈ qs, q ≠ [] ∧ enc q ≠ 0 ∧ ¬ Good (w ++ q))
      ∧
      qs.Pairwise fun p q => ¬ (p <+: q ∨ q <+: p)
  | [], _ => ⟨[], rfl, by simp, List.Pairwise.nil⟩
  | (m, p) :: ps, h => by
    unfold killsOk at h
    split at h
    · cases h
    rename_i h1
    split at h
    · cases h
    rename_i h2
    split at h
    · cases h
    rename_i h3
    obtain ⟨qs, rfl, b2, b3⟩ := killsOk_spec ps h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h1
    obtain ⟨⟨c1, c2⟩, c3⟩ := h1
    have c1 := Nat.eq_of_beq_eq_true c1
    rw [low_eq] at c1
    obtain ⟨q, rfl, rfl⟩ := exists_word m p (by rw [← c1]; exact Nat.mod_lt _ (by positivity))
    refine ⟨q :: qs, rfl, ?_, List.pairwise_cons.mpr ⟨free_spec qs h3, b3⟩⟩
    intro q' hq'
    rcases List.mem_cons.mp hq' with rfl | hq'
    · refine ⟨(by rintro rfl; cases c2), (fun h0 => by rw [h0] at c3; cases c3), ?_⟩
      refine sqIn_sound ?_ ?_ h2
      · rw [enc_append, shl_eq]; rfl
      · rw [List.length_append]; rfl
    · exact b2 q' hq'

theorem lowTotal_eq (L : Trie) (third R i : ℕ) : ∀ (qs : List (List (Fin 4))) (s : ℕ),
    lowTotal third R i (lowTerms L (qs.map pack)) s = s +
      ((qs.filter fun q => q.length ≤ i).map fun q =>
      if q.length = 1 then third else fld R q.length * exact L q.length (enc q)).sum
  | [], s => by simp [lowTerms, lowTotal]
  | q :: qs, s => by
    rw [List.map_cons]
    unfold lowTerms
    rw [force_eq]
    unfold lowTotal
    split
    · rename_i h
      have h : ¬ q.length ≤ i := fun hc => by
        rw [show Nat.ble q.length i = true from Nat.ble_eq_true_of_le hc] at h; cases h
      rw [lowTotal_eq L third R i qs, List.filter_cons_of_neg (by simpa using h)]
    · rename_i h
      have h := Nat.le_of_ble_eq_true h
      rw [List.filter_cons_of_pos (by simpa using h), List.map_cons, List.sum_cons]
      split
      · rename_i h1
        rw [force_eq, lowTotal_eq L third R i qs, if_pos (Nat.eq_of_beq_eq_true h1)]
        show s + third + _ = _; ring
      · rename_i h1
        have h1 : q.length ≠ 1 := fun hc => by rw [hc] at h1; cases h1
        rw [force_eq, lowTotal_eq L third R i qs, if_neg h1]
        show s + fld R q.length * _ + _ = _; ring

theorem upOk_spec {D third v : ℕ} {ts : Words} : ∀ (Rs : List ℕ) (i : ℕ), upOk D third v ts i Rs =
    true →
    ∀ j (hj : j < Rs.length), D*D ≤ lowTotal third Rs[j] (i+j) ts (D*v)
  | [], _, _, j, hj => by simp at hj
  | R :: Rs, i, h, j, hj => by
    unfold upOk at h
    split at h
    · rename_i h1
      cases j with
      | zero => exact Nat.le_of_ble_eq_true h1
      | succ j =>
        have := upOk_spec Rs (i+1) h j (by simpa using hj)
        rwa [show i + 1 + j = i + (j+1) by ring] at this
    · cases h

theorem start_spec {D row r : ℕ} : ∀ (ws : List ℕ) (i : ℕ), upperNode.start D row r i ws = true →
    ∀ j (hj : j < ws.length), D * fld r (i+j) ≤ fld row (i+j) * ws[j]
  | [], _, _, j, hj => by simp at hj
  | w :: ws, i, h, j, hj => by
    unfold upperNode.start at h
    split at h
    · rename_i h1
      cases j with
      | zero => exact Nat.le_of_ble_eq_true h1
      | succ j =>
        have := start_spec ws (i+1) h j (by simpa using hj)
        rwa [show i + 1 + j = i + (j+1) by ring] at this
    · cases h

/-- What the upper entries need from the lower ones and from the first numbers. -/
structure Lower (D : ℕ) (C L : Trie) (Ws Rlo : List ℕ) (third : ℕ) (ρ : ℕ → ℝ) : Prop where
  hC : C.all (countNode C) 0 0 = true
  hCne : C ≠ .nil
  hW : ∀ j (h : j < Ws.length), Ws[j] = W (Fin 4) j
  hWl : 10 ≤ Ws.length
  hL : ∀ t : List (Fin 4), Trie.find (code t) L ≠ 0 → Good t
  hR : Rlo.length = 13
  ratio : ∀ k n, 10 ≤ k → 1 ≤ n → n ≤ min k 22 → ∀ (h : min k 22 - 10 < Rlo.length),
    (fld (Rlo[min k 22 - 10]) n : ℝ) ≤ pr ρ k n * D
  hthird : 3 * third ≤ D*D

theorem upper_of_check {D : ℕ} (hD : 0 < D) {T C L : Trie} {Ws Rlo : List ℕ} {third top : ℕ}
    {ρ : ℕ → ℝ}
    {K : List (ℕ × ℕ × Words)} (S : Lower D C L Ws Rlo third ρ) (hT : T.ok = true)
      (htop : ∀ j ≤ 21, D ≤ fld top j)
    (h : T.all (upperNode D third C L Ws Rlo K top) 0 0 = true) (k : ℕ) (w : List (Fin 4))
      (hne : w ≠ []) (hg : Good w) :
    (F w k : ℝ) ≤ hiF D T w k * W (Fin 4) k ∨ HiStep ρ (lowF D L) (hiF D T) k w := by
  have hD' : (0:ℝ) < D := by exact_mod_cast hD
  by_cases hc : w.length ≤ 1 ∨ Trie.find (code w) T = 0
  · left; apply hi_trivial hne
    unfold hiF; rw [if_pos hc]
  have hhi : ∀ j, hiF D T w j = (fld (Trie.find (code w) T) (min j 21) : ℝ) / D := fun j => by
    unfold hiF; rw [if_neg hc]
  have h1 := all_word h (not_or.mp hc).2
  set row := Trie.find (code w) T with hrow
  have hst : stable row = true := find_stable _ T hT (not_or.mp hc).2
  unfold upperNode at h1
  split at h1
  · rename_i h2
    left; apply hi_trivial hne
    rw [hhi, le_div_iff₀ hD', one_mul, Nat.eq_of_beq_eq_true h2]
    exact_mod_cast htop _ (by omega)
  split at h1
  · cases h1
  rename_i hz
  rw [force_eq] at h1
  split at h1
  · cases h1
  rename_i hs
  rcases Nat.lt_or_ge k 10 with hk | hk
  · -- from the counts
    left
    have hp : C.pos := all_pos (fun x n => by
      unfold countNode; rw [show Nat.ble 1 (fld 0 0) = false from rfl]) C 0 0 S.hC
    have h4 := look_pos (code w) C [] 0 hp (Or.inr S.hCne)
    have h5 : F w k ≤ fld (look (code w) C [] 0) k := by
      rcases look_sub h4 with h5 | ⟨t, h5, h6⟩
      · exact absurd h5 h4
      · rw [← h5]
        exact (h6.F_le k).trans (counts_sound S.hC S.hCne k (by omega) t (good_of_sub h6 hg)
          (by rw [h5]; exact h4))
    have hkl : k < Ws.length := lt_of_lt_of_le hk S.hWl
    have h6 := start_spec Ws 0 hs k hkl
    rw [Nat.zero_add, S.hW, lets_enc _ _ le_rfl, List.take_of_length_le (by rw [code_length])] at h6
    rw [hhi, show min k 21 = k by omega, div_mul_eq_mul_div, le_div_iff₀ hD']
    have h7 : F w k * D ≤ fld row k * W (Fin 4) k := by
      calc _ = D * F w k := by ring
        _ ≤ D * fld (look (code w) C [] 0) k := Nat.mul_le_mul_left _ h5
        _ ≤ _ := h6
    exact_mod_cast h7
  · right
    rw [force_eq] at h1
    simp only at h1
    split at h1
    · cases h1
    rename_i hK
    obtain ⟨qs, b1, b2, b3⟩ := killsOk_spec _ hK
    rw [b1] at h1
    have hi : min k 22 - 10 < Rlo.length := by rw [S.hR]; omega
    have h2 := upOk_spec Rlo 10 h1 (min k 22 - 10) hi
    rw [show 10 + (min k 22 - 10) = min k 22 by omega, lowTotal_eq] at h2
    set κ := min k 22 with hκ
    set R := Rlo[κ - 10] with hR
    -- the last letter is 0
    obtain ⟨x, l, rfl⟩ : ∃ x l, w = x ++ [l] :=
      ⟨w.dropLast, w.getLast hne, (List.dropLast_append_getLast hne).symm⟩
    obtain rfl : l = 0 := by
      have := Nat.eq_of_beq_eq_true hz
      change enc (x ++ [l]) % 4 = 0 at this
      rw [enc_snoc] at this
      have := l.isLt
      exact Fin.ext (show l.val = 0 by omega)
    let c : List (Fin 4) → ℝ := fun q =>
      ((if q.length = 1 then third else fld R q.length * exact L q.length (enc q) : ℕ) : ℝ) / (D*D)
    have hnd : (qs.filter fun q => q.length ≤ κ).Nodup :=
      List.Nodup.filter _ (b3.imp fun h => by rintro rfl; exact h (Or.inl List.prefix_rfl))
    refine ⟨x, 0, (qs.filter fun q => q.length ≤ κ).toFinset, c, rfl, ?_, ?_, ?_⟩
    · intro q hq
      rw [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hq
      obtain ⟨d1, d2, d3⟩ := b2 q hq.1
      refine ⟨by omega, d3, ?_⟩
      have hl := List.length_pos_iff.mpr d1
      by_cases h1' : q.length = 1
      · right; left
        obtain ⟨b, rfl⟩ := List.length_eq_one_iff.mp h1'
        refine ⟨rfl, ⟨0, b, ?_, rfl⟩, ?_⟩
        · rintro rfl; exact d2 rfl
        · simp only [c]
          rw [if_pos h1', Fintype.card_fin, div_mul_eq_mul_div, div_le_one (by positivity)]
          have : ((3 * third : ℕ) : ℝ) ≤ ((D*D : ℕ) : ℝ) := by exact_mod_cast S.hthird
          push_cast at this ⊢
          linarith
      · by_cases h0 : exact L q.length (enc q) = 0
        · left; simp only [c]; rw [if_neg h1', h0]; simp
        · right; right
          obtain ⟨t, e1, e2, e3⟩ := exact_sub h0
          refine ⟨t, by rintro rfl; simp at e1, S.hL t (by rw [e2]; exact h0), e3,
        by unfold lowF; positivity, ?_⟩
          have hr := S.ratio k q.length hk hl hq.2 hi
          simp only [c]
          rw [if_neg h1']
          unfold lowF
          rw [e2, div_le_iff₀ (by positivity)]
          push_cast
          calc (fld R q.length : ℝ) * exact L q.length (enc q)
              ≤ (pr ρ k q.length * D) * exact L q.length (enc q) :=
                mul_le_mul_of_nonneg_right hr (by positivity)
            _ = _ := by field_simp
    · intro p hp q hq hpq
      rw [List.mem_toFinset, List.mem_filter] at hp hq
      exact prefix_eq b3 p hp.1 q hq.1 hpq
    · rw [List.sum_toFinset _ hnd, hhi, show min k 21 = min k 21 from rfl,
        stable_eq hst (by omega) (by omega)]
      have e : ((qs.filter fun q => q.length ≤ κ).map c).sum =
        (((qs.filter fun q => q.length ≤ κ).map fun q =>
          if q.length = 1 then third else fld R q.length * exact L q.length (enc q)).sum :
            ℕ) / ((D:ℝ)*D) :=
        map_sum_div _ _ _
      rw [e]
      have h3 := (Nat.cast_le (α := ℝ)).mpr h2
      push_cast at h3
      rw [sub_le_iff_le_add, ← sub_nonneg]
      have h4 : ((fld row 10 : ℝ))/D = (D * fld row 10)/(D*D) := by field_simp
      rw [h4, ← add_div, sub_nonneg, le_div_iff₀ (by positivity), one_mul]
      push_cast
      exact h3

end LargeLists.Check
