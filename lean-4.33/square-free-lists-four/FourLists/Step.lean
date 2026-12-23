module

public import FourLists.Names

/-!
# A passed check gives the step at every length

`lo_of_check`: if `loOk` returns `true`, the lower entry passes `LoStep` at every length `k ≥ 1`.
For `k ≥ 22` the check of length 22 is used; the rows are constant from field 10 on.
-/

@[expose] public section

namespace LargeLists.Check

open LargeLists Finset
open scoped Classical

/-- Upper entries read from the trie. Words with at most one letter get 1. -/
noncomputable def hiF (D : ℕ) (T : Trie) (w : List (Fin 4)) (j : ℕ) : ℝ :=
  if w.length ≤ 1 ∨ Trie.find (code w) T = 0 then 1 else (fld (Trie.find (code w) T) (min j 21) :
    ℝ) / D

theorem hiF_nonneg (D : ℕ) (T : Trie) (w : List (Fin 4)) (j : ℕ) : 0 ≤ hiF D T w j := by
  unfold hiF; split <;> positivity

/-! ## The sum of the program -/

/-- What one candidate adds. -/
def val (T : Trie) (h n top two R i : ℕ) (y : ℕ × ℕ) : ℕ :=
  if noKill h n y.2 y.1 = true then 0
  else if y.1 ≤ i then fld R y.1 * fld (rowOf T top two y.1 y.2) (i - y.1) else 0

theorem total_eq (R i : ℕ) : ∀ (ts : Words) (s : ℕ), total R i ts s =
    s + (ts.map fun y => if y.1 ≤ i then fld R y.1 * fld y.2 (i-y.1) else 0).sum
  | [], s => by simp [total]
  | (n, row) :: ts, s => by
    unfold total
    split
    · rename_i h
      rw [force_eq, total_eq R i ts, List.map_cons, List.sum_cons, if_pos (Nat.le_of_ble_eq_true h)]
      show s + fld R n * fld row (i-n) + _ = _
      ring
    · rename_i h
      rw [total_eq R i ts, List.map_cons, List.sum_cons, if_neg, Nat.zero_add]
      intro hc
      rw [show Nat.ble n i = true from Nat.ble_eq_true_of_le hc] at h
      cases h

theorem total_terms (T : Trie) (h n top two R i : ℕ) : ∀ (L : Words) (s : ℕ),
    total R i (terms T h n top two L) s = s + (L.map (val T h n top two R i)).sum := by
  intro L s
  rw [total_eq]
  congr 1
  induction L with
  | nil => rfl
  | cons y L ih =>
    obtain ⟨m, x⟩ := y
    unfold terms
    rw [force_eq, List.map_cons, List.sum_cons, ← ih]
    split
    · rename_i hk
      simp [val, hk]
    · rename_i hk
      rw [force_eq, List.map_cons, List.sum_cons]
      simp [val, hk]

theorem allOk_spec {D v tl M : ℕ} {ts : Words} : ∀ (Rs : List ℕ) (i : ℕ), allOk D v tl M ts i Rs =
    true →
    ∀ j (hj : j < Rs.length), total Rs[j] (i+j) ts (D * (if i+j ≤ M then v else v+tl)) ≤ D*D
  | [], _, _, j, hj => by simp at hj
  | R :: Rs, i, h, j, hj => by
    unfold allOk at h
    split at h
    · rename_i h1
      cases j with
      | zero =>
        have := Nat.le_of_ble_eq_true h1
        simp only [List.getElem_cons_zero, Nat.add_zero]
        refine le_trans (le_of_eq ?_) this
        congr 1
        show D * _ = D * _
        congr 1
        split
        · rename_i c; rw [show Nat.ble i M = true from Nat.ble_eq_true_of_le c]
        · rename_i c
          have : Nat.ble i M = false := by
            by_contra hc
            rw [Bool.not_eq_false] at hc
            exact c (Nat.le_of_ble_eq_true hc)
          rw [this]; rfl
      | succ j =>
        have := allOk_spec Rs (i+1) h j (by simpa using hj)
        rw [show i + 1 + j = i + (j+1) by ring] at this
        simpa using this
    · cases h

theorem sum_le_list {γ : Type} (g : γ → ℕ) : ∀ (L : List γ) (s : Finset γ), (∀ y ∈ s, y ∈ L) →
    ∑ y ∈ s, g y ≤ (L.map g).sum
  | [], s, h => by
    rw [show s = ∅ from Finset.eq_empty_of_forall_notMem fun y hy => by simpa using h y hy]; simp
  | a :: L, s, h => by
    have h1 := sum_le_list g L (s.erase a) (fun y hy => by
      obtain ⟨h2, h3⟩ := mem_erase.mp hy
      rcases List.mem_cons.mp (h y h3) with h4 | h4
      · exact absurd h4 h2
      · exact h4)
    rw [List.map_cons, List.sum_cons]
    by_cases ha : a ∈ s
    · rw [← add_sum_erase s g ha]; omega
    · rw [erase_eq_of_notMem ha] at h1; omega

theorem enc_inj {v w : List (Fin 4)} (hl : v.length = w.length) (h : enc v = enc w) : v = w :=
  code_inj (Nat.ofDigits_inj_of_len_eq (by norm_num) (by rw [code_length, code_length, hl])
    (code_lt v) (code_lt w) h)

/-! ## The data that all entries share -/

/-- Rows of ratio bounds, valid for the ratios `ρ`; `two` is the row for two letters. -/
structure Shared (D : ℕ) (T : Trie) (E : List (List ℕ)) (Rs : List ℕ) (top two : ℕ) (ρ : ℕ → ℝ) :
    Prop where
  hD : 0 < D
  hT : T.ok = true
  hE : EOk E
  hR : Rs.length = 22
  ratio : ∀ k n, 1 ≤ n → n ≤ 12 → n ≤ k → ∀ (h : min k 22 - 1 < Rs.length), pr ρ k n * D ≤
    fld (Rs[min k 22 - 1]) n
  htwo : ∀ i, 1 ≤ i → ∀ (h : i - 1 < Rs.length), D*D ≤ 3 * (fld (Rs[i-1]) 1 * fld two (i-1))
  htop : top ≠ 0 ∧ stable top = true ∧ ∀ j ≤ 21, D ≤ fld top j
  /-- the root and the one-letter word have the trivial row -/
  hroot : ∀ t : List ℕ, t.length ≤ 1 → Trie.find t T ≠ 0 → Trie.find t T = top

/-- The term of one candidate is an upper bound. -/
theorem term_ok {D : ℕ} {T : Trie} {E : List (List ℕ)} {Rs : List ℕ} {top two : ℕ} {ρ : ℕ → ℝ}
    (S : Shared D T E Rs top two ρ) {k : ℕ} {p : List (Fin 4)} (h1 : 1 ≤ p.length)
      (h2 : p.length ≤ 12)
    (hk : p.length ≤ k) (hi : min k 22 - 1 < Rs.length) :
    TermHi ρ (hiF D T) k p.length ([0] ++ p)
      ((fld (Rs[min k 22 - 1]) p.length * fld (rowOf T top two p.length (enc p))
        (min k 22 - p.length) : ℕ) / (D*D)) := by
  have hD : (0:ℝ) < D := by exact_mod_cast S.hD
  refine ⟨by positivity, ?_⟩
  by_cases hg : Good ([0] ++ p)
  swap
  · exact Or.inl hg
  right
  rcases Nat.eq_or_lt_of_le h1 with h1 | h1
  · left
    obtain ⟨b, rfl⟩ := List.length_eq_one_iff.mp h1.symm
    refine ⟨rfl, ⟨0, b, rfl⟩, ?_⟩
    have h3 := S.htwo (min k 22) (by simp at hk; omega) hi
    have h4 : ((D*D : ℕ) : ℝ) ≤ ((3 * (fld (Rs[min k 22 - 1]) 1 * fld two (min k 22 - 1)) : ℕ) :
      ℝ) := by exact_mod_cast h3
    have e : rowOf T top two [b].length (enc [b]) = two := rfl
    rw [e, Fintype.card_fin, div_mul_eq_mul_div, le_div_iff₀ (by positivity), one_mul]
    simp only [List.length_singleton]
    push_cast at h4 ⊢
    linarith
  · right
    -- the letters looked up
    obtain ⟨u, hu, hul⟩ : ∃ u, u = min (p.length+1) 7 ∧ u ≤ ([0] ++ p : List (Fin 4)).length :=
      ⟨_, rfl, by simp⟩
    set s := ([0] ++ p : List (Fin 4)) with hs
    have hsl : s.length = p.length + 1 := by simp [hs]
    set s' := s.drop (s.length - u) with hs'
    have he : enc s =
      enc p := by rw [hs, enc_append [0], show enc [0] = 0 from rfl, zero_mul, zero_add]
    have hrow : rowOf T top two p.length (enc p) = look (code s') T [] top := by
      unfold rowOf
      split
      · rename_i h; have := Nat.eq_of_beq_eq_true h; omega
      · rw [hs', code_drop, ← lets_enc u s hul, he]
        congr 2
        split
        · rename_i h; have := Nat.le_of_ble_eq_true h; show p.length + 1 = u; omega
        · rename_i h
          have : ¬ p.length ≤ 6 := fun hc => by
            rw [show Nat.ble p.length 6 = true from Nat.ble_eq_true_of_le hc] at h; cases h
          omega
    have hsuf : s' <:+ s := List.drop_suffix _ _
    obtain ⟨hn0, hst⟩ := look_ok (code s') T [] top S.hT S.htop.1
    have hst := hst S.htop.2.1
    rw [hrow]
    set row := look (code s') T [] top with hrdef
    -- ratio and field
    have hκ : fld row (min k 22 - p.length) = fld row (min (k - p.length) 21) := by
      rcases Nat.lt_or_ge k 22 with c | c
      · congr 1; omega
      · rw [stable_eq hst (by omega) (by omega), stable_eq hst (j := min (k - p.length) 21)
          (by omega) (by omega)]
    have hr := S.ratio k p.length (by omega) h2 hk hi
    rw [hκ]
    have key : ∀ y : ℝ, 0 ≤ y → y * D ≤ fld row (min (k - p.length) 21) →
        pr ρ k p.length * y ≤ ((fld (Rs[min k 22 - 1]) p.length * fld row (min (k - p.length) 21) :
          ℕ) : ℝ) / (D*D) := by
      intro y h0 hy
      rw [le_div_iff₀ (by positivity)]
      push_cast
      calc pr ρ k p.length * y * (D * D) = (pr ρ k p.length * D) * (y * D) := by ring
        _ ≤ _ := mul_le_mul hr hy (by positivity) (by positivity)
    have trivialCase : D ≤ fld row (min (k - p.length) 21) →
        ∃ t, t ≠ [] ∧ Good t ∧ Sub t s ∧ 0 ≤ hiF D T t (k - p.length) ∧
          pr ρ k p.length * hiF D T t (k - p.length) ≤
            ((fld (Rs[min k 22 - 1]) p.length * fld row (min (k - p.length) 21) : ℕ) : ℝ) /
              (D*D) := by
      intro h
      obtain ⟨p', a, hp⟩ : ∃ p' a, p = p' ++ [a] :=
        ⟨p.dropLast, p.getLast (by rintro rfl; simp at h1), (List.dropLast_append_getLast _).symm⟩
      refine ⟨[a], by simp, good_single a,
      ⟨id, fun _ _ _ _ h => h, [0] ++ p', by rw [hs, hp]; simp⟩,
        hiF_nonneg _ _ _ _, ?_⟩
      apply key _ (hiF_nonneg _ _ _ _)
      rw [show hiF D T [a] (k - p.length) =
        1 by unfold hiF; rw [if_pos (Or.inl (by simp))], one_mul]
      exact_mod_cast h
    rcases look_find (s := s') S.hT S.htop.1 with h3 | ⟨t, h3, h4⟩
    · exact trivialCase (by rw [hrdef, h3]; exact S.htop.2.2 _ (by omega))
    · rw [← hrdef] at h3
      by_cases ht : t.length ≤ 1
      · apply trivialCase
        rw [← h3, S.hroot _ (by rw [code_length]; exact ht) (by rw [h3]; exact hn0)]
        exact S.htop.2.2 _ (by omega)
      · refine ⟨t, by rintro rfl; simp at ht,
        good_of_sub (sub_suffix h4 hsuf) hg, sub_suffix h4 hsuf,
          hiF_nonneg _ _ _ _, ?_⟩
        apply key _ (hiF_nonneg _ _ _ _)
        unfold hiF
        rw [h3, if_neg (by rintro (h | h); exacts [ht h, hn0 h]), div_mul_cancel₀ _ hD.ne']

/-- **One lower entry.** -/
theorem lo_of_check {D : ℕ} {T : Trie} {E : List (List ℕ)} {Rs : List ℕ} {top two : ℕ} {ρ : ℕ → ℝ}
    (S : Shared D T E Rs top two ρ) {x₀ : ℝ} {x : List (Fin 4)} {v M tl : ℕ} (hM : M ≤ 12)
      (hME : M ≤ 2 * E.length + 1)
    (htl : tailSum x₀ 2 M + (x.length : ℕ) * x₀^(M+1) ≤ (tl : ℝ) / D)
    (h : loOk D T E Rs top two (enc (x ++ [0])) (x.length+1) v M tl = true)
    {lo : List (Fin 4) → ℕ → ℝ} {k : ℕ} (hk : 1 ≤ k) (hlo : lo (x ++ [0]) k ≤ (v : ℝ) / D) :
    LoStep x₀ ρ lo (hiF D T) k (x ++ [0]) := by
  have hD : (0:ℝ) < D := by exact_mod_cast S.hD
  have hi : min k 22 - 1 < Rs.length := by rw [S.hR]; omega
  have hl : (x ++ [(0 : Fin 4)]).length = x.length + 1 := by simp
  have h1 := allOk_spec Rs 1 h (min k 22 - 1) hi
  rw [show 1 + (min k 22 - 1) = min k 22 by omega, total_terms] at h1
  set L := cands M E (enc (x ++ [0])) (x.length+1) with hL
  set R := Rs[min k 22 - 1] with hR
  let c : List (Fin 4) → ℝ := fun p =>
    (fld R p.length * fld (rowOf T top two p.length (enc p)) (min k 22 - p.length) : ℕ) / (D*D)
  let K : Finset (List (Fin 4)) := ((range (min k M + 1)).biUnion fun m => wordsOf (Fin 4) m).filter
    fun p =>
    1 ≤ p.length ∧ (p.length, enc p) ∈ L ∧ noKill (enc (x ++ [0])) (x.length+1) (enc p) p.length =
      false
  have hK : ∀ p, p ∈ K ↔ p.length ≤ min k M ∧ 1 ≤ p.length ∧ (p.length, enc p) ∈ L ∧
      noKill (enc (x ++ [0])) (x.length+1) (enc p) p.length = false := by
    intro p
    simp only [K, mem_filter, mem_biUnion, mem_range, mem_wordsOf]
    constructor
    · rintro ⟨⟨m, hm, rfl⟩, h⟩; exact ⟨by omega, h⟩
    · rintro ⟨hm, h⟩; exact ⟨⟨_, by omega, rfl⟩, h⟩
  refine ⟨x, 0, K, c, M, if k ≤ M then 0 else (tl : ℝ)/D, rfl, ?_,
    ?_, by split <;> positivity, ?_, ?_⟩
  · intro p hp hpM hpk
    refine (hK p).mpr ⟨by omega, List.length_pos_iff.mpr hp.1, ?_, ?_⟩
    · rw [hL, ← hl]; exact cands_complete S.hE hME hp hpM
    · by_contra hc
      rw [Bool.not_eq_false, ← hl] at hc
      exact noKill_sound hc hp
  · intro p hp
    obtain ⟨b1, b2, _, _⟩ := (hK p).mp hp
    exact ⟨List.length_pos_iff.mp b2, by omega, term_ok S b2 (by omega) (by omega) hi⟩
  · by_cases hc : k ≤ M
    · left; exact hc
    · right; rw [if_neg hc, hl]; exact htl
  · -- the sum
    have h2 : ∑ p ∈ K, fld R p.length * fld (rowOf T top two p.length (enc p)) (min k 22 - p.length)
      ≤
        (L.map (val T (enc (x ++ [0])) (x.length+1) top two R (min k 22))).sum := by
      calc _ = ∑ p ∈ K, val T (enc (x ++ [0])) (x.length+1) top two R (min k 22) (p.length,
               enc p) := by
            apply sum_congr rfl
            intro p hp
            obtain ⟨b1, _, _, b4⟩ := (hK p).mp hp
            unfold val
            rw [if_neg (by simp only; rw [b4]; simp), if_pos (by simp only; omega)]
        _ = ∑ y ∈ K.image (fun p => (p.length, enc p)), val T (enc (x ++ [0])) (x.length+1) top two
          R (min k 22) y := by
            rw [sum_image]
            intro p _ p' _ he
            obtain ⟨e1, e2⟩ := Prod.mk.inj he
            exact enc_inj e1 e2
        _ ≤ _ := by
            apply sum_le_list
            intro y hy
            obtain ⟨p, hp, rfl⟩ := mem_image.mp hy
            exact ((hK p).mp hp).2.2.1
    have h3 : D * (if min k 22 ≤ M then v else v + tl) +
        ∑ p ∈ K, fld R p.length * fld (rowOf T top two p.length (enc p)) (min k 22 - p.length) ≤
          D*D :=
      (Nat.add_le_add_left h2 _).trans h1
    have h4 : (D:ℝ) * (v + if k ≤ M then 0 else (tl:ℝ)) +
        ∑ p ∈ K, ((fld R p.length * fld (rowOf T top two p.length (enc p)) (min k 22 - p.length) :
          ℕ) : ℝ) ≤ D*D := by
      have e : ((if min k 22 ≤ M then v else v + tl : ℕ) : ℝ) = v + if k ≤
        M then 0 else (tl:ℝ) := by
        by_cases hc : k ≤ M
        · rw [if_pos (by omega), if_pos hc, add_zero]
        · rw [if_neg (by omega), if_neg hc, Nat.cast_add]
      rw [← e]
      exact_mod_cast h3
    refine hlo.trans ?_
    have h5 : ∑ p ∈ K, c p = (∑ p ∈ K, ((fld R p.length * fld (rowOf T top two p.length (enc p))
        (min k 22 - p.length) : ℕ) : ℝ)) / (D*D) := by rw [sum_div]
    have h6 : (if k ≤ M then (0:ℝ) else (tl : ℝ)/D) =
      (if k ≤ M then 0 else (tl:ℝ))/D := by split <;> simp
    rw [h5, h6, div_le_iff₀ hD]
    have h7 : (1 - (∑ p ∈ K, ((fld R p.length * fld (rowOf T top two p.length (enc p))
        (min k 22 - p.length) : ℕ) : ℝ)) / (D*D) - (if k ≤ M then 0 else (tl:ℝ))/D) * D =
        (D*D - (∑ p ∈ K, ((fld R p.length * fld (rowOf T top two p.length (enc p))
        (min k 22 - p.length) : ℕ) : ℝ)) - D * (if k ≤ M then 0 else (tl:ℝ))) / D := by
      field_simp
    rw [h7, le_div_iff₀ hD]
    linarith

end LargeLists.Check
