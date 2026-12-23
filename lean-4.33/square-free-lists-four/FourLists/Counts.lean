module

public import LargeLists.Gap
public import FourLists.CheckUpper
public import FourLists.Names

/-!
# Exact counts and upper bounds for counts

`count_eq`: `count` is the number of square-free continuations. `counts_sound`: if every node of the
trie of counts passes `countNode`, its fields 0 to 9 bound the numbers of continuations.
-/

@[expose] public section

namespace LargeLists.Check

open LargeLists Finset
open scoped Classical

/-! ## Squares at the end -/

theorem low_code (w : List (Fin 4)) (p : ℕ) : low (enc w) p = Nat.ofDigits 4 ((code w).take p) := by
  rw [low_eq]
  exact Nat.ofDigits_mod_pow_eq_ofDigits_take p (by norm_num) _ (code_lt w)

theorem shr_code (w : List (Fin 4)) (p : ℕ) : shr (enc w) p = Nat.ofDigits 4 ((code w).drop p) := by
  rw [shr_eq]
  exact Nat.ofDigits_div_pow_eq_ofDigits_drop p (by norm_num) _ (code_lt w)

theorem code_get (w : List (Fin 4)) {i : ℕ} (hi : i < w.length) :
    (code w)[i]? = (w[w.length - 1 - i]?).map Fin.val := by
  unfold code
  rw [List.getElem?_reverse (by simpa using hi), List.length_map, List.getElem?_map]

theorem low_low_iff {w : List (Fin 4)} {p : ℕ} (h : 2*p ≤ w.length) :
    low (enc w) p = low (shr (enc w) p) p ↔
      ∀ i < p, w[w.length - 1 - i]? = w[w.length - 1 - i - p]? := by
  have h1 : low (shr (enc w) p) p = Nat.ofDigits 4 (((code w).drop p).take p) := by
    rw [low_eq, shr_code]
    exact Nat.ofDigits_mod_pow_eq_ofDigits_take p (by norm_num) _
      (fun x hx => code_lt w x (List.mem_of_mem_drop hx))
  have h2 : (code w).take p = ((code w).drop p).take p ↔ ∀ i < p, (code w)[i]? =
    (code w)[p+i]? := by
    constructor
    · intro h i hi
      have := congrArg (fun l => l[i]?) h
      simpa [List.getElem?_take, hi, List.getElem?_drop] using this
    · intro h
      apply List.ext_getElem?
      intro i
      rw [List.getElem?_take, List.getElem?_take, List.getElem?_drop]
      split
      · exact h i ‹_›
      · rfl
  rw [low_code, h1]
  constructor
  · intro h3 i hi
    have h4 := Nat.ofDigits_inj_of_len_eq (b := 4) (by norm_num)
      (by rw [List.length_take, List.length_take, List.length_drop, code_length]; omega)
      (fun x hx => code_lt w x (List.mem_of_mem_take hx))
      (fun x hx => code_lt w x (List.mem_of_mem_drop (List.mem_of_mem_take hx))) h3
    have h5 := h2.mp h4 i hi
    rw [code_get w (by omega), code_get w (by omega)] at h5
    rw [show w.length - 1 - i - p = w.length - 1 - (p+i) by omega]
    exact Option.map_injective Fin.val_injective h5
  · intro h3
    rw [h2.mpr]
    intro i hi
    rw [code_get w (by omega), code_get w (by omega), h3 i hi,
      show w.length - 1 - i - p = w.length - 1 - (p + i) by omega]

theorem endSq_iff (x n : ℕ) : ∀ P, endSq x n P = true ↔
    ∃ p, 1 ≤ p ∧ p ≤ P ∧ 2*p ≤ n ∧ low x p = low (shr x p) p
  | 0 => by simp [endSq]
  | P+1 => by
    have ih := endSq_iff x n P
    unfold endSq
    constructor
    · intro h
      have up : endSq x n P = true → ∃ p, 1 ≤ p ∧ p ≤ P+1 ∧ 2*p ≤ n ∧ low x p = low (shr x p) p :=
        fun h => by
        obtain ⟨p, h1, h2, h3⟩ := ih.mp h
        exact ⟨p, h1, Nat.le_succ_of_le h2, h3⟩
      split at h
      · exact up h
      · rename_i h1
        split at h
        · rename_i h2
          exact ⟨P+1, by omega, le_rfl, Nat.le_of_ble_eq_true h1, Nat.eq_of_beq_eq_true h2⟩
        · exact up h
    · rintro ⟨p, h1, h2, h3, h4⟩
      rcases Nat.eq_or_lt_of_le h2 with rfl | h2
      · rw [show Nat.ble (Nat.mul 2 (Nat.succ P)) n = true from Nat.ble_eq_true_of_le h3]
        rw [show Nat.beq (low x (Nat.succ P)) (low (shr x (Nat.succ P)) (Nat.succ P)) = true by
          rw [show low x (Nat.succ P) = _ from h4]; exact Nat.beq_refl _]
      · have := ih.mpr ⟨p, h1, by omega, h3, h4⟩
        split
        · exact this
        · split
          · rfl
          · exact this

theorem endSq_good {w : List (Fin 4)} (c : Fin 4) (hw : Good w) :
    endSq (enc (w ++ [c])) (w.length+1) ((w.length+1)/2) = false ↔ Good (w ++ [c]) := by
  have hl : (w ++ [c]).length = w.length + 1 := by simp
  rw [← Bool.not_eq_true, endSq_iff]
  constructor
  · intro h
    apply good_snoc hw
    intro P h1 h2 h3
    refine h ⟨P, h1, by omega, h2, (low_low_iff (by rw [hl]; exact h2)).mpr fun i hi => ?_⟩
    rw [hl, Nat.add_sub_cancel]
    exact h3 i hi
  · rintro hg ⟨P, h1, _, h2, h3⟩
    have h4 := (low_low_iff (by rw [hl]; exact h2)).mp h3
    apply (good_iff _).mp hg (w.length + 1 - 2*P) P
    refine ⟨h1, by rw [hl]; omega, fun i hi => ?_⟩
    have := h4 (P-1-i) (by omega)
    rw [hl] at this
    rw [show w.length + 1 - 2*P + i = w.length + 1 - 1 - (P-1-i) - P by omega,
      show w.length + 1 - 2*P + P + i = w.length + 1 - 1 - (P-1-i) by omega]
    exact this.symm

theorem enc_snoc (w : List (Fin 4)) (c : Fin 4) : enc (w ++ [c]) = 4 * enc w + c.val := by
  rw [enc_append]; simp [enc, code]; ring

theorem isGood_sound : ∀ (n : ℕ) (w : List (Fin 4)), w.length = n → isGood (enc w) n = true → Good w
  | 0, w, hl, _ => by
    rw [List.length_eq_zero_iff.mp hl]
    intro x u y hu h
    have := congrArg List.length h
    simp only [List.length_nil, List.length_append] at this
    exact hu (List.length_eq_zero_iff.mp (by omega))
  | n+1, w, hl, h => by
    obtain ⟨w', c, rfl⟩ : ∃ w' c, w = w' ++ [c] := by
      have hw : w ≠ [] := by rintro rfl; simp at hl
      exact ⟨w.dropLast, w.getLast hw, (List.dropLast_append_getLast hw).symm⟩
    have hl' : w'.length = n := by simpa using hl
    unfold isGood at h
    rw [force_eq] at h
    split at h
    · cases h
    · rename_i h1
      rw [force_eq] at h
      have hc := c.isLt
      rw [show Nat.div (enc (w' ++ [c])) 4 = enc w' by
        rw [enc_snoc]; show (4 * enc w' + c.val)/4 = _; omega] at h
      subst hl'
      exact (endSq_good c (isGood_sound _ w' rfl h)).mp h1

/-! ## Exact counts -/

theorem count_eq : ∀ (k : ℕ) (w : List (Fin 4)), Good w → count k (enc w) w.length = F w k
  | 0, w, h => by rw [F_zero, if_pos h]; rfl
  | k+1, w, h => by
    have one : ∀ a : Fin 4, (force (Nat.add (Nat.mul 4 (enc w)) a.val) fun y =>
        match force (Nat.div (Nat.succ w.length) 2) (endSq y (Nat.succ w.length)) with
        | true => 0
        | false => force (Nat.succ w.length) (count k y)) = F (w ++ [a]) k := by
      intro a
      rw [force_eq, force_eq, show Nat.add (Nat.mul 4 (enc w)) a.val =
        enc (w ++ [a]) from (enc_snoc w a).symm]
      split
      · rename_i h1
        rw [F_bad]
        intro hg
        rw [show endSq (enc (w ++ [a])) (Nat.succ w.length) (Nat.div (Nat.succ w.length) 2) =
          false from
          (endSq_good a h).mpr hg] at h1
        cases h1
      · rename_i h1
        rw [force_eq, show Nat.succ w.length = (w ++ [a]).length by simp]
        exact count_eq k _ ((endSq_good a h).mp h1)
    rw [F_succ, Fin.sum_univ_four, ← one 0, ← one 1, ← one 2, ← one 3]
    unfold count
    simp only [force_eq]
    rfl

theorem W_count (k : ℕ) : W (Fin 4) (k+1) = 3 * count k 1 2 := by
  have h1 : Good [(0 : Fin 4), 1] := by
    apply isGood_sound 2 _ rfl; decide
  have h2 := F_two (β := Fin 4) (show (0 : Fin 4) ≠ 1 by decide) k
  rw [Fintype.card_fin] at h2
  have h3 := count_eq k _ h1
  rw [show count k (enc [(0 : Fin 4), 1]) [(0 : Fin 4), 1].length = count k 1 2 from rfl] at h3
  rw [h3]
  have : ((W (Fin 4) (k+1) : ℕ) : ℝ) = ((3 * F [(0 : Fin 4), 1] k : ℕ) : ℝ) := by
    rw [← h2]; push_cast; ring
  exact_mod_cast this

theorem countsOk_spec : ∀ (ws : List ℕ) (i : ℕ), countsOk i ws = true →
    ∀ j (h : j < ws.length), ws[j] = W (Fin 4) (i+j+1)
  | [], _, _, j, h => by simp at h
  | w :: ws, i, h, j, hj => by
    unfold countsOk at h
    split at h
    · rename_i h1
      cases j with
      | zero => rw [W_count]; exact (Nat.eq_of_beq_eq_true h1).symm
      | succ j =>
        have := countsOk_spec ws (i+1) h j (by simpa using hj)
        rw [List.getElem_cons_succ, this]
        congr 1; omega
    · cases h

/-! ## All nodes -/

theorem all_spec {f : ℕ → ℕ → ℕ → Bool} : ∀ (t : List ℕ) (T : Trie) (x n : ℕ), T.all f x n = true →
    Trie.find t T ≠ 0 → f (x + 4^n * Nat.ofDigits 4 t) (n + t.length) (Trie.find t T) = true
  | [], .nil, _, _, _, h => by exact absurd rfl h
  | [], .node row a b c d, x, n, h, _ => by
    unfold Trie.all at h
    split at h
    · cases h
    · rename_i h1; simpa [Trie.find] using h1
  | y :: t, .nil, _, _, _, h => by exact absurd (find_nil t) h
  | y :: t, .node row a b c d, x, n, h, h0 => by
    unfold Trie.all at h
    split at h
    · cases h
    split at h
    · cases h
    rename_i ha
    split at h
    · cases h
    rename_i hb
    split at h
    · cases h
    rename_i hc
    have e : ∀ y, x + 4^n * Nat.ofDigits 4 (y :: t) = (x + shl y n) + 4^(n+1) * Nat.ofDigits 4 t :=
      fun y => by
      rw [Nat.ofDigits_cons, shl_eq]; ring
    have e' : n + (y :: t).length = n+1+t.length := by rw [List.length_cons]; ring
    rw [e, e']
    match y, h0 with
    | 0, h0 =>
      have := all_spec t a x (n+1) ha h0
      rwa [show shl 0 n = 0 by rw [shl_eq]; ring, Nat.add_zero]
    | 1, h0 => exact all_spec t b _ (n+1) hb h0
    | 2, h0 => exact all_spec t c _ (n+1) hc h0
    | 3, h0 => exact all_spec t d _ (n+1) h h0
    | _+4, h0 => exact absurd (find_nil t) h0

theorem all_word {f : ℕ → ℕ → ℕ → Bool} {T : Trie} (h : T.all f 0 0 = true) {w : List (Fin 4)}
    (hw : Trie.find (code w) T ≠ 0) : f (enc w) w.length (Trie.find (code w) T) = true := by
  have := all_spec (code w) T 0 0 h hw
  rwa [pow_zero, one_mul, Nat.zero_add, Nat.zero_add, code_length] at this

/-- No node has the row 0. -/
def Trie.pos : Trie → Prop
  | .nil => True
  | .node row a b c d => row ≠ 0 ∧ a.pos ∧ b.pos ∧ c.pos ∧ d.pos

theorem all_pos {f : ℕ → ℕ → ℕ → Bool} (hf : ∀ x n, f x n 0 = false) : ∀ (T : Trie) (x n : ℕ),
    T.all f x n = true → T.pos
  | .nil, _, _, _ => trivial
  | .node row a b c d, x, n, h => by
    unfold Trie.all at h
    split at h
    · cases h
    rename_i h1
    split at h
    · cases h
    rename_i ha
    split at h
    · cases h
    rename_i hb
    split at h
    · cases h
    rename_i hc
    exact ⟨(by rintro rfl; rw [hf] at h1; cases h1), all_pos hf a _ _ ha, all_pos hf b _ _ hb,
      all_pos hf c _ _ hc,
      all_pos hf d _ _ h⟩

theorem look_pos : ∀ (r : List ℕ) (T : Trie) (seen : List ℕ) (best : ℕ), T.pos →
    (best ≠ 0 ∨ T ≠ .nil) →
    look r T seen best ≠ 0
  | [], .nil, _, _, _, h => h.resolve_right fun h => h rfl
  | [], .node _ _ _ _ _, _, _, h, _ => h.1
  | _ :: _, .nil, _, _, _, h => h.resolve_right fun h => h rfl
  | x :: r, .node row a b c d, seen, _, h, _ => by
    unfold look
    refine look_pos r _ _ row ?_ (Or.inl h.1)
    obtain ⟨_, h1, h2, h3, h4⟩ := h
    generalize idx x seen = i
    match i with
    | 0 => exact h1
    | 1 => exact h2
    | 2 => exact h3
    | 3 => exact h4
    | _+4 => trivial

/-! ## The counts for the lengths 0 to 9 -/

theorem fieldsOk_spec {s : ℕ → ℕ} {row : ℕ} : ∀ m j, fieldsOk s row m j = true → ∀ i < m, s (j+i) ≤
    fld row (j+i)
  | 0, _, _, i, hi => by omega
  | m+1, j, h, i, hi => by
    unfold fieldsOk at h
    split at h
    · rename_i h1
      cases i with
      | zero => exact Nat.le_of_ble_eq_true h1
      | succ i =>
        have := fieldsOk_spec m (j+1) h i (by omega)
        rwa [show j+1+i = j+(i+1) by ring] at this
    · cases h

theorem sub_F {t s : List (Fin 4)} (h : Sub t s) (k : ℕ) : F s k ≤ F t k := h.F_le k

theorem counts_sound {C : Trie} (hC : C.all (countNode C) 0 0 = true) (hne : C ≠ .nil) : ∀ (j : ℕ),
    j ≤ 9 →
    ∀ w : List (Fin 4), Good w → Trie.find (code w) C ≠ 0 → F w j ≤
      fld (Trie.find (code w) C) j := by
  have hz : ∀ x n, countNode C x n 0 = false := fun x n => by
    unfold countNode; rw [show Nat.ble 1 (fld 0 0) = false from rfl]
  have hpos := all_pos hz C 0 0 hC
  intro j
  induction j with
  | zero =>
    intro _ w hg hw
    have := all_word hC hw
    unfold countNode at this
    split at this
    · cases this
    · rename_i h1; rw [F_zero, if_pos hg]; exact Nat.le_of_ble_eq_true h1
  | succ j ih =>
    intro hj w hg hw
    have h1 := all_word hC hw
    unfold countNode at h1
    split at h1
    · cases h1
    simp only [force_eq] at h1
    have h2 := fieldsOk_spec 9 1 h1 j (by omega)
    rw [Nat.add_comm 1 j] at h2
    refine le_trans ?_ h2
    have one : ∀ a : Fin 4, F (w ++ [a]) j ≤ fld (after C (enc w) w.length a.val) j := by
      intro a
      unfold after
      rw [force_eq, force_eq, show Nat.add (Nat.mul 4 (enc w)) a.val =
        enc (w ++ [a]) from (enc_snoc w a).symm]
      split
      · rename_i h3
        rw [F_bad]
        · exact Nat.zero_le _
        intro hg'
        rw [show endSq (enc (w ++ [a])) (Nat.succ w.length) (Nat.div (Nat.succ w.length) 2) =
          false from
          (endSq_good a hg).mpr hg'] at h3
        cases h3
      · rename_i h3
        have hg' := (endSq_good a hg).mp h3
        have hl : Nat.succ w.length = (w ++ [a]).length := by simp
        rw [hl, lets_enc _ _ le_rfl, List.take_of_length_le (by rw [code_length])]
        have h4 := look_pos (code (w ++ [a])) C [] 0 hpos (Or.inr hne)
        rcases look_sub h4 with h5 | ⟨t, h5, h6⟩
        · exact absurd h5 h4
        · rw [← h5]
          exact (sub_F h6 j).trans (ih (by omega) t (good_of_sub h6 hg') (by rw [h5]; exact h4))
    rw [F_succ, Fin.sum_univ_four]
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (one 0) (one 1)) (one 2)) (one 3)

/-! ## Words equal up to names -/

theorem idx_get (x : ℕ) : ∀ S : List ℕ, x ∈ S → S[idx x S]? = some x
  | [], h => by simp at h
  | a :: S, h => by
    unfold idx
    split
    · rename_i h1; rw [Nat.eq_of_beq_eq_true h1]; rfl
    · rename_i h1
      have hne : x ≠ a := by
        rintro rfl
        rw [show Nat.beq x x = true from Nat.beq_refl x] at h1; cases h1
      rw [List.getElem?_cons_succ]
      exact idx_get x S ((List.mem_cons.mp h).resolve_left hne)

theorem names_spec : ∀ (r seen : List ℕ), seen.Nodup → ∃ S : List ℕ, S.Nodup ∧ seen <+: S ∧
    names r seen = r.map (fun x => idx x S) ∧ ∀ x ∈ r, x ∈ S
  | [], seen, h => ⟨seen, h, List.prefix_rfl, rfl, by simp⟩
  | x :: r, seen, h => by
    obtain ⟨h1, h2, h3, _⟩ := add_spec x seen h
    obtain ⟨S, b1, b2, b3, b4⟩ := names_spec r (add x seen) h1
    have hx : S[idx x seen]? = some x := by
      obtain ⟨t, rfl⟩ := b2
      rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h3).1, h3]
    have hxS : x ∈ S := List.mem_of_getElem? hx
    refine ⟨S, b1, h2.trans b2, ?_, ?_⟩
    · unfold names
      rw [List.map_cons, b3]
      congr 1
      have h5 := idx_get x S hxS
      obtain ⟨l1, e1⟩ := List.getElem?_eq_some_iff.mp hx
      obtain ⟨l2, e2⟩ := List.getElem?_eq_some_iff.mp h5
      exact (List.Nodup.getElem_inj_iff b1).mp (e1.trans e2.symm)
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hxS
      · exact b4 y hy

theorem get_eq_find : ∀ (r : List ℕ) (T : Trie), exact.get r T = Trie.find r T
  | [], .nil => rfl
  | [], .node _ _ _ _ _ => rfl
  | _ :: r, _ => get_eq_find r _

/-- A nonzero node at the names of `s` belongs to a table word that equals `s` up to names. -/
theorem names_word {L : Trie} {s : List (Fin 4)} (h : Trie.find (names (code s) []) L ≠ 0) :
    ∃ t : List (Fin 4), t.length = s.length ∧ Trie.find (code t) L =
      Trie.find (names (code s) []) L ∧
      Sub s t := by
  obtain ⟨S, h1, _, h3, h4⟩ := names_spec (code s) [] List.nodup_nil
  have h5 := find_lt _ L h
  have h6 : ∀ a ∈ s, idx a.val S < 4 := by
    intro a ha
    apply h5
    rw [h3]
    exact List.mem_map_of_mem (f := fun x => idx x S)
      (by unfold code; rw [List.mem_reverse]; exact List.mem_map_of_mem ha)
  have hc : code (s.map fun a => Fin.ofNat 4 (idx a.val S)) = names (code s) [] := by
    rw [h3]
    unfold code
    rw [List.map_reverse, List.map_map, List.map_map]
    congr 1
    apply List.map_congr_left
    intro a ha
    exact Nat.mod_eq_of_lt (h6 a ha)
  refine ⟨s.map fun a => Fin.ofNat 4 (idx a.val S), by rw [List.length_map], by rw [hc],
    fun a => Fin.ofNat 4 (idx a.val S), ?_, List.suffix_rfl⟩
  intro a ha b hb hab
  have h7 := congrArg Fin.val hab
  rw [show (Fin.ofNat 4 (idx a.val S)).val = _ from Nat.mod_eq_of_lt (h6 a ha),
    show (Fin.ofNat 4 (idx b.val S)).val = _ from Nat.mod_eq_of_lt (h6 b hb)] at h7
  have ma : ∀ a ∈ s, a.val ∈ S := fun a ha => h4 _ (by
    unfold code; rw [List.mem_reverse]; exact List.mem_map_of_mem ha)
  have ga := idx_get a.val S (ma a ha)
  have gb := idx_get b.val S (ma b hb)
  rw [h7, gb] at ga
  exact Fin.ext (Option.some.inj ga).symm

/-- A nonzero value found by `exact` belongs to a table word that equals `0 p` up to names. -/
theorem exact_sub {L : Trie} {p : List (Fin 4)} (h : exact L p.length (enc p) ≠ 0) :
    ∃ t : List (Fin 4), t.length = p.length + 1 ∧ Trie.find (code t) L = exact L p.length (enc p) ∧
      Sub ([0] ++ p) t := by
  have he : enc p =
    enc ([0] ++ p) := by rw [enc_append [0], show enc [0] = 0 from rfl, zero_mul, zero_add]
  have hl : Nat.succ p.length = ([0] ++ p : List (Fin 4)).length := by simp
  have e : exact L p.length (enc p) = Trie.find (names (code ([0] ++ p)) []) L := by
    unfold exact
    rw [get_eq_find, he, hl, lets_enc _ _ le_rfl, List.take_of_length_le (by rw [code_length])]
  rw [e] at h ⊢
  obtain ⟨t, h1, h2, h3⟩ := names_word h
  exact ⟨t, by rw [h1]; exact hl.symm, h2, h3⟩

end LargeLists.Check
