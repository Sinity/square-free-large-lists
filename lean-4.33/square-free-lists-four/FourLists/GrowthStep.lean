module

public import FourLists.Growth
public import FourLists.UpperStep

/-!
# Growth

`grow_of_check`: if `growOk` returns `true`, the bounds for `W i / W (i+1)` pass `GrowStep` for
every `i ≥ 10`. A pattern of period `P` is `0 c 0 c'`, where `c` has `P-1` letters and `c'` is `c`
without its last letter.
-/

@[expose] public section

namespace LargeLists.Check

open LargeLists Finset
open scoped Classical

/-! ## The words after 0 -/

theorem sameList_eq : ∀ l m : List ℕ, sameList l m = true → l = m
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [sameList] at h
  | _ :: _, [], h => by simp [sameList] at h
  | x :: l, y :: m, h => by
    unfold sameList at h
    simp only at h
    split at h
    · rename_i h1
      rw [Nat.eq_of_beq_eq_true h1, sameList_eq l m h]
    · cases h

theorem mem_keep {n y z : ℕ} {rest : List ℕ} : z ∈ keep n y rest ↔
    (z = y ∧ sqIn y n steps = false) ∨ z ∈ rest := by
  unfold keep
  rw [force_eq]
  split <;> rename_i h <;> simp [h]

theorem mem_children {n c a : ℕ} (ha : a < 4) (h : sqIn (4*c+a) n steps = false) : ∀ cs : List ℕ,
    c ∈ cs →
    4*c+a ∈ children n cs
  | [], hc => by simp at hc
  | d :: cs, hc => by
    unfold children
    rw [force_eq]
    simp only [mem_keep]
    rcases List.mem_cons.mp hc with rfl | hc
    · interval_cases a
      · exact Or.inl ⟨rfl, h⟩
      · exact Or.inr (Or.inl ⟨rfl, h⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, h⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (mem_children ha h cs hc))))

theorem level_complete : ∀ (E : List (List ℕ)) (n : ℕ) (cs : List ℕ), levelsOk n (cs :: E) = true →
    (∀ c : List (Fin 4), c.length = n → Good ([0] ++ c) → enc c ∈ cs) →
    ∀ j (hj : j < (cs :: E).length), ∀ c : List (Fin 4), c.length = n + j → Good ([0] ++ c) →
      enc c ∈ (cs :: E)[j]
  | _, _, _, _, h0, 0, _, c, hc, hg => h0 c hc hg
  | [], _, _, _, _, j+1, hj, _, _, _ => by simp at hj
  | ds :: E, n, cs, h, h0, j+1, hj, c, hc, hg => by
    unfold levelsOk at h
    simp only at h
    split at h
    · rename_i h1
      refine level_complete E (n+1) ds h ?_ j (by simpa using hj) c (by omega) hg
      intro c hc hg
      obtain ⟨c', a, rfl⟩ : ∃ c' a, c = c' ++ [a] := by
        have hw : c ≠ [] := by rintro rfl; simp at hc
        exact ⟨c.dropLast, c.getLast hw, (List.dropLast_append_getLast hw).symm⟩
      have hg' : Good ([0] ++ c') := by rw [← List.append_assoc] at hg; exact hg.left
      rw [← sameList_eq _ _ h1, enc_snoc]
      refine mem_children a.isLt ?_ cs (h0 c' (by simpa using hc) hg')
      rw [← Bool.not_eq_true]
      intro h4
      rw [← enc_snoc] at h4
      exact absurd hg
        (sqIn_sound (by rw [enc_append [0], show enc [0] = 0 from rfl, zero_mul, zero_add])
        (by rw [List.length_append, hc]; simp; omega) h4)
    · cases h

theorem after0_complete {E : List (List ℕ)} (h : levelsOk 0 E = true) (h0 : E.head? = some [0]) :
    ∀ j (hj : j < E.length), ∀ c : List (Fin 4), c.length = j → Good ([0] ++ c) → enc c ∈ E[j] := by
  cases E with
  | nil => simp at h0
  | cons cs E =>
    obtain rfl : cs = [0] := by simpa using h0
    intro j hj c hc
    refine level_complete E 0 [0] h ?_ j hj c (by omega)
    intro c hc _
    rw [List.length_eq_zero_iff.mp hc]; simp [enc, code]

theorem ascending_spec {b : ℕ} : ∀ (l : List ℕ) (x : ℕ), ascending b x l = true →
    (∀ y ∈ l, x < y ∧ y < b) ∧ l.Nodup
  | [], _, _ => by simp
  | y :: l, x, h => by
    unfold ascending at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    have h1 : x < y := Nat.blt_eq.mp h1
    have h2 : y < b := Nat.blt_eq.mp h2
    obtain ⟨h4, h5⟩ := ascending_spec l y h3
    refine ⟨?_, List.nodup_cons.mpr ⟨fun hy => absurd (h4 y hy).1 (lt_irrefl _), h5⟩⟩
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact ⟨h1, h2⟩
    · exact ⟨h1.trans (h4 z hz).1, (h4 z hz).2⟩

theorem sorted_spec : ∀ (E : List (List ℕ)) (n : ℕ), sortedOk n E = true → ∀ j (hj : j < E.length),
    E[j].Nodup ∧ ∀ c ∈ E[j], c < 4^(n+j)
  | [], _, _, j, hj => by simp at hj
  | cs :: E, n, h, j, hj => by
    unfold sortedOk at h
    simp only [Bool.and_eq_true] at h
    cases j with
    | zero =>
      obtain ⟨h1, h2⟩ := ascending_spec _ _ h.1
      refine ⟨List.Nodup.of_map _ h2, fun c hc => ?_⟩
      have := (h1 _ (List.mem_map_of_mem hc)).2
      rw [shl_eq, one_mul] at this
      simpa using this
    | succ j =>
      have := sorted_spec E (n+1) h.2 j (by simpa using hj)
      rw [List.getElem_cons_succ, show n + (j+1) = n+1+j by ring]
      exact this

/-! ## Patterns -/

/-- The pattern without its first letter. -/
def patTail (c : List (Fin 4)) : List (Fin 4) := c ++ ([0] ++ c).dropLast

theorem patTail_length (c : List (Fin 4)) : (patTail c).length = 2 * c.length := by
  unfold patTail; simp; ring

theorem enc_patTail (c : List (Fin 4)) : enc (patTail c) = shl (enc c) c.length + enc c / 4 := by
  unfold patTail
  have h1 : (([0] ++ c : List (Fin 4)).dropLast).length = c.length := by simp
  have h2 : enc (([0] ++ c : List (Fin 4)).dropLast) = enc c / 4 := by
    have := enc_shr ([0] ++ c) 1
    rw [enc_append [0], show enc [0] = 0 from rfl, zero_mul, zero_add, shr_eq, pow_one] at this
    rw [this, List.dropLast_eq_take]
  rw [enc_append, h1, h2, shl_eq]

theorem patTail_inj {c c' : List (Fin 4)} (h : patTail c = patTail c') : c = c' := by
  have hl : c.length = c'.length := by
    have := congrArg List.length h
    rw [patTail_length, patTail_length] at this; omega
  exact (List.append_inj h hl).1

theorem pat_patTail {c : List (Fin 4)} (hc : 1 ≤ c.length) (hg : Good ([0] ++ patTail c)) :
    Pat 0 (c.length+1) ([0] ++ patTail c) := by
  refine ⟨by omega, by rw [List.length_append, patTail_length]; simp; omega, rfl, hg,
    fun i hi => ?_⟩
  have e : [0] ++ patTail c = ([0] ++ c) ++ ([0] ++ c).dropLast := by unfold patTail; simp
  have l1 : ([0] ++ c : List (Fin 4)).length = c.length + 1 := by simp
  rw [e, List.getElem?_append_left (l₁ := [0] ++ c) (by omega),
    List.getElem?_append_right (l₁ := [0] ++ c) (by omega), l1,
    Nat.add_sub_cancel_left, List.dropLast_eq_take, List.getElem?_take_of_lt (by omega)]

theorem patTail_of_pat {P : ℕ} {π : List (Fin 4)} (h : Pat 0 P π) :
    ∃ c : List (Fin 4), c.length + 1 = P ∧ π = [0] ++ patTail c := by
  obtain ⟨h1, h2, h3, _, h5⟩ := h
  obtain ⟨π', rfl⟩ : ∃ π', π = 0 :: π' := by
    cases π with
    | nil => simp at h3
    | cons a t => simp at h3; exact ⟨t, by rw [h3]⟩
  simp only [List.length_cons] at h2
  have l1 : (π'.take (P-1)).length = P-1 := by rw [List.length_take]; omega
  refine ⟨π'.take (P-1), by omega, ?_⟩
  have e : [0] ++ patTail (π'.take (P-1)) = (0 :: π').take P ++ ((0 :: π').take P).dropLast := by
    unfold patTail
    obtain ⟨P, rfl⟩ : ∃ P', P = P'+1 := ⟨P-1, by omega⟩
    simp
  rw [e]
  apply List.ext_getElem?
  intro i
  have l2 : ((0 :: π').take P).length = P := by rw [List.length_take, List.length_cons]; omega
  rcases Nat.lt_or_ge i P with c | c
  · rw [List.getElem?_append_left (by omega), List.getElem?_take_of_lt c]
  · rw [List.getElem?_append_right (by omega), l2]
    rcases Nat.lt_or_ge i (2*P-1) with d | d
    · rw [List.dropLast_eq_take, l2, List.getElem?_take_of_lt (by omega),
        List.getElem?_take_of_lt (by omega),
        h5 (i-P) (by omega), show P + (i-P) = i by omega]
    · rw [List.getElem?_eq_none (by rw [List.length_cons]; omega),
        List.getElem?_eq_none (by rw [List.length_dropLast, l2]; omega)]

/-! ## The sums of the program -/

/-- All pairs (length, word) of the levels from `n` on. -/
def pairsOf : ℕ → List (List ℕ) → List (ℕ × ℕ)
  | _, [] => []
  | n, cs :: E => cs.map (fun c => (n, c)) ++ pairsOf (n+1) E

theorem mem_pairsOf : ∀ (E : List (List ℕ)) (n : ℕ) (y : ℕ × ℕ), y ∈ pairsOf n E ↔
    ∃ j, ∃ h : j < E.length, y.1 = n + j ∧ y.2 ∈ E[j]
  | [], n, y => by simp [pairsOf]
  | cs :: E, n, y => by
    unfold pairsOf
    rw [List.mem_append, mem_pairsOf E (n+1) y]
    constructor
    · rintro (h | ⟨j, hj, h1, h2⟩)
      · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp h
        exact ⟨0, by simp, rfl, hc⟩
      · exact ⟨j+1, by simpa using hj, by omega, by simpa using h2⟩
    · rintro ⟨j, hj, h1, h2⟩
      cases j with
      | zero => left; exact List.mem_map.mpr ⟨y.2, by simpa using h2, by ext <;> simp [h1]⟩
      | succ j => right; exact ⟨j, by simpa using hj, by omega, by simpa using h2⟩

theorem pairsOf_nodup : ∀ (E : List (List ℕ)) (n : ℕ), (∀ j (h : j < E.length), E[j].Nodup) →
    (pairsOf n E).Nodup
  | [], _, _ => List.nodup_nil
  | cs :: E, n, h => by
    unfold pairsOf
    refine List.Nodup.append ?_ (pairsOf_nodup E (n+1) fun j hj => by
      have := h (j+1) (by simpa using hj)
      rwa [List.getElem_cons_succ] at this) ?_
    · exact List.Nodup.map (fun a b h => (Prod.mk.inj h).2) (h 0 (by simp))
    · intro y h1 h2
      obtain ⟨c, _, rfl⟩ := List.mem_map.mp h1
      obtain ⟨j, _, h3, _⟩ := (mem_pairsOf E (n+1) _).mp h2
      simp only at h3; omega

/-- Number of the pattern without its first letter. -/
def patNum (y : ℕ × ℕ) : ℕ := shl y.2 y.1 + y.2 / 4

def fldc (row j : ℕ) : ℕ := fld row (min j 10)

theorem growSum_eq (Rh Rl i : ℕ) (g : ℕ → ℕ → Bool) : ∀ (l : List (ℕ × ℕ × ℕ)) (s t : ℕ),
    growSum Rh Rl i g l s t =
    g (s + (l.map fun y => if y.1 ≤ i then fld Rh y.1 * fldc y.2.1 (i-y.1) else 0).sum)
      (t + (l.map fun y => if y.1 ≤ i then fld Rl y.1 * y.2.2 else 0).sum)
  | [], s, t => by simp [growSum]
  | (m, row, v) :: l, s, t => by
    unfold growSum
    split
    · rename_i h
      have h : ¬ m ≤ i := fun hc => by
        rw [show Nat.ble m i = true from Nat.ble_eq_true_of_le hc] at h; cases h
      rw [growSum_eq Rh Rl i g l]; simp [h]
    · rename_i h
      have h := Nat.le_of_ble_eq_true h
      rw [force_eq, force_eq, growSum_eq Rh Rl i g l]
      have fin : ∀ z, z = fldc row (i-m) → g (Nat.add s (Nat.mul (fld Rh m) z) +
          (l.map fun y => if y.1 ≤ i then fld Rh y.1 * fldc y.2.1 (i-y.1) else 0).sum)
          (Nat.add t (Nat.mul (fld Rl m) v) +
            (l.map fun y => if y.1 ≤ i then fld Rl y.1 * y.2.2 else 0).sum) =
          g (s + (((m, row, v) :: l).map fun y => if y.1 ≤ i then fld Rh y.1 *
            fldc y.2.1 (i-y.1) else 0).sum)
            (t + (((m, row, v) :: l).map fun y => if y.1 ≤ i then fld Rl y.1 *
              y.2.2 else 0).sum) := by
        rintro z rfl
        simp only [List.map_cons, List.sum_cons, h, if_true]
        congr 1
        · show s + fld Rh m * _ + _ = _; ring
        · show t + fld Rl m * v + _ = _; ring
      cases hb : Nat.ble (Nat.sub i m) 10 with
      | true =>
        have h2 : i - m ≤ 10 := Nat.le_of_ble_eq_true hb
        exact fin _ (by unfold fldc; rw [min_eq_left h2]; rfl)
      | false =>
        have : ¬ i - m ≤ 10 := fun hc => by
          rw [show Nat.ble (Nat.sub i m) 10 = true from Nat.ble_eq_true_of_le hc] at hb; cases hb
        exact fin _ (by unfold fldc; rw [min_eq_right (by omega)])

theorem patterns_sum (T L : Trie) (top two : ℕ) (g : ℕ → ℕ → ℕ → ℕ) (n : ℕ) :
    ∀ (cs : List ℕ) (rest : List (ℕ × ℕ × ℕ)),
    ((patterns T L top two (n+1) cs rest).map fun y => g y.1 y.2.1 y.2.2).sum =
      (cs.map fun c => if sqIn (patNum (n, c)) (2*n+1) steps = true then 0
        else g (2*n) (rowOf T top two (2*n) (patNum (n, c))) (exact L (2*n) (patNum (n, c)))).sum +
      (rest.map fun y => g y.1 y.2.1 y.2.2).sum
  | [], rest => by simp [patterns]
  | c :: cs, rest => by
    unfold patterns
    rw [force_eq, force_eq]
    have ih := patterns_sum T L top two g n cs rest
    have e : Nat.add (shl c (Nat.pred (n+1))) (Nat.div c 4) = patNum (n, c) := rfl
    have e' : Nat.mul 2 (Nat.pred (n+1)) = 2*n := rfl
    rw [e, e', List.map_cons, List.sum_cons]
    split
    · rename_i h; rw [if_pos h, ih]; ring
    · rename_i h
      rw [if_neg (by rw [show 2*n+1 = Nat.succ (2*n) from rfl, h]; simp), force_eq, force_eq,
        List.map_cons,
        List.sum_cons, ih]
      ring

theorem allPatterns_sum (T L : Trie) (top two : ℕ) (g : ℕ → ℕ → ℕ → ℕ) :
    ∀ (E : List (List ℕ)) (n : ℕ),
    ((allPatterns T L top two (n+1) E).map fun y => g y.1 y.2.1 y.2.2).sum =
      ((pairsOf n E).map fun y => if sqIn (patNum y) (2*y.1+1) steps = true then 0
        else g (2*y.1) (rowOf T top two (2*y.1) (patNum y)) (exact L (2*y.1) (patNum y))).sum
  | [], _ => rfl
  | cs :: E, n => by
    unfold allPatterns pairsOf
    rw [patterns_sum, List.map_append, List.sum_append, List.map_map]
    congr 1
    exact allPatterns_sum T L top two g E (n+1)

theorem growOk_spec {D A B rest : ℕ} {l : List (ℕ × ℕ × ℕ)} : ∀ (Rs : List (ℕ × ℕ)) (i : ℕ),
    growOk D A B rest l i Rs = true → ∀ j (hj : j < Rs.length),
      D*(D*D) + B * ((l.map fun y => if y.1 ≤ i+j then fld Rs[j].1 y.1 *
        fldc y.2.1 (i+j-y.1) else 0).sum + D*rest)
        ≤ B*(3*(D*D)) ∧
      A*(3*(D*D)) ≤ D*(D*D) + A * (l.map fun y => if y.1 ≤ i+j then fld Rs[j].2 y.1 *
        y.2.2 else 0).sum
  | [], _, _, j, hj => by simp at hj
  | (Rh, Rl) :: Rs, i, h, j, hj => by
    unfold growOk at h
    split at h
    · rename_i h1
      cases j with
      | zero =>
        rw [growSum_eq] at h1
        split at h1
        · cases h1
        rename_i h2
        have h2 := Nat.le_of_ble_eq_true h2
        have h1 := Nat.le_of_ble_eq_true h1
        rw [Nat.zero_add] at h1 h2
        exact ⟨h2, h1⟩
      | succ j =>
        have := growOk_spec Rs (i+1) h j (by simpa using hj)
        rw [show i + 1 + j = i + (j+1) by ring] at this
        simpa using this
    · cases h

/-! ## The step -/

/-- What growth needs from the tables. `Es` lists the words after 0 from length 1 on. -/
structure GrowData (D A B rest : ℕ) (T L : Trie) (top two : ℕ) (Es : List (List ℕ)) (Rs :
    List (ℕ × ℕ))
    (ρlo ρhi : ℕ → ℝ) : Prop where
  hD : 0 < D
  hT : T.ok = true
  htop : top ≠ 0 ∧ stable top = true ∧ ∀ j ≤ 21, D ≤ fld top j
  hroot : ∀ t : List ℕ, t.length ≤ 1 → Trie.find t T ≠ 0 → Trie.find t T = top
  hL : ∀ t : List (Fin 4), Trie.find (code t) L ≠ 0 → Good t
  hEl : Es.length = 8
  hE : ∀ j (hj : j < Es.length), ∀ c : List (Fin 4), c.length = j+1 → Good ([0] ++ c) →
    enc c ∈ Es[j]
  hEs : ∀ j (hj : j < Es.length), Es[j].Nodup ∧ ∀ c ∈ Es[j], c < 4^(j+1)
  hR : Rs.length = 17
  hhi : ∀ k n, 10 ≤ k → 1 ≤ n → n ≤ min k 26 → n ≤ 16 → ∀ (h : min k 26 - 10 < Rs.length),
    pr ρhi k n * D ≤ fld (Rs[min k 26 - 10]).1 n
  hlo : ∀ k n, 10 ≤ k → 1 ≤ n → n ≤ min k 26 → n ≤ 16 → ∀ (h : min k 26 - 10 < Rs.length),
    (fld (Rs[min k 26 - 10]).2 n : ℝ) ≤ pr ρlo k n * D
  hrest : ((B:ℝ)/D)^9/(1-(B:ℝ)/D) ≤ rest / D
  hBD : B < D

theorem grow_of_check {D A B rest : ℕ} {T L : Trie} {top two : ℕ} {Es : List (List ℕ)}
    {Rs : List (ℕ × ℕ)}
    {ρlo ρhi : ℕ → ℝ} (S : GrowData D A B rest T L top two Es Rs ρlo ρhi)
    (h : growOk D A B rest (allPatterns T L top two 2 Es) 10 Rs = true) {i : ℕ} (hi : 10 ≤ i)
    (hA : ρlo (i+1) = (A:ℝ)/D) (hB : ρhi (i+1) = (B:ℝ)/D) :
    GrowStep ((B:ℝ)/D) ρlo ρhi (lowF D L) (hiF D T) i := by
  have hD : (0:ℝ) < D := by exact_mod_cast S.hD
  have hil : min i 26 - 10 < Rs.length := by rw [S.hR]; omega
  obtain ⟨g1, g2⟩ := growOk_spec Rs 10 h (min i 26 - 10) hil
  rw [show 10 + (min i 26 - 10) = min i 26 by omega] at g1 g2
  set κ := min i 26 with hκ
  set Rh := (Rs[κ - 10]).1 with hRh
  set Rl := (Rs[κ - 10]).2 with hRl
  have s1 := allPatterns_sum T L top two (fun m row _ => if m ≤ κ then fld Rh m *
    fldc row (κ-m) else 0) Es 1
  have s2 := allPatterns_sum T L top two (fun m _ v => if m ≤ κ then fld Rl m * v else 0) Es 1
  rw [s1] at g1
  rw [s2] at g2
  set Z := pairsOf 1 Es with hZ
  have hZn : Z.Nodup := pairsOf_nodup Es 1 fun j hj => (S.hEs j hj).1
  -- every pair comes from a word
  have hword : ∀ y ∈ Z, ∃ c : List (Fin 4), 1 ≤ c.length ∧ c.length ≤ 8 ∧ y =
    (c.length, enc c) := by
    intro y hy
    obtain ⟨j, hj, h1, h2⟩ := (mem_pairsOf Es 1 y).mp hy
    obtain ⟨c, h3, h4⟩ := exists_word (j+1) y.2 ((S.hEs j hj).2 _ h2)
    have := S.hEl
    exact ⟨c, by omega, by omega, Prod.ext (by simp only; omega) h4.symm⟩
  have hnum : ∀ c : List (Fin 4), patNum (c.length, enc c) = enc (patTail c) := fun c =>
    (enc_patTail c).symm
  have hen : ∀ c : List (Fin 4), enc ([0] ++ patTail c) = enc (patTail c) := fun c => by
    rw [enc_append [0], show enc [0] = 0 from rfl, zero_mul, zero_add]
  -- the good patterns, as words `c`
  let G : Finset (List (Fin 4)) := ((range 9).biUnion fun m => wordsOf (Fin 4) m).filter fun c =>
    1 ≤ c.length ∧ 2 * c.length ≤ i ∧ Good ([0] ++ patTail c)
  have hG : ∀ c, c ∈ G ↔ c.length ≤ 8 ∧ 1 ≤ c.length ∧ 2 * c.length ≤ i ∧
    Good ([0] ++ patTail c) := by
    intro c
    simp only [G, mem_filter, mem_biUnion, mem_range, mem_wordsOf]
    constructor
    · rintro ⟨⟨m, hm, rfl⟩, h⟩; exact ⟨by omega, h⟩
    · rintro ⟨hm, h⟩; exact ⟨⟨_, by omega, rfl⟩, h⟩
  have hinj : Function.Injective fun c : List (Fin 4) => [0] ++ patTail c := fun c c' h =>
    patTail_inj (List.append_cancel_left h)
  have hpinj : ∀ c ∈ G, ∀ c' ∈ G, (c.length, enc c) = (c'.length, enc c') → c = c' :=
    fun c _ c' _ h =>
    enc_inj (Prod.mk.inj h).1 (Prod.mk.inj h).2
  let uhi : List (Fin 4) → ℕ := fun c =>
    fld Rh (2*c.length) * fldc (rowOf T top two (2*c.length) (enc (patTail c))) (κ - 2*c.length)
  let ulo : List (Fin 4) → ℕ := fun c => fld Rl (2*c.length) *
    exact L (2*c.length) (enc (patTail c))
  let dd : List (Fin 4) → ℝ := fun π => (uhi (π.tail.take (π.length/2)) : ℝ)/(D*D)
  let cc : List (Fin 4) → ℝ := fun π => (ulo (π.tail.take (π.length/2)) : ℝ)/(D*D)
  have hback : ∀ c : List (Fin 4), (([0] ++ patTail c).tail.take (([0] ++ patTail c).length/2)) =
    c := by
    intro c
    rw [List.length_append, patTail_length, show ([(0 : Fin 4)].length + 2 * c.length)/2 =
      c.length by simp; omega]
    show (patTail c).take c.length = c
    unfold patTail; exact List.take_left' rfl
  refine ⟨0, 9, G.image fun c => [0] ++ patTail c, cc, dd, by omega, ?_, ?_, ?_, ?_, ?_⟩
  · intro π hπ
    obtain ⟨c, hc, rfl⟩ := mem_image.mp hπ
    obtain ⟨_, h2, h3, h4⟩ := (hG c).mp hc
    exact ⟨by rw [List.length_append, patTail_length]; simp; omega, _, pat_patTail h2 h4⟩
  · intro P π hπ hP hl
    obtain ⟨c, hc, rfl⟩ := patTail_of_pat hπ
    have h1 := hπ.1
    rw [List.length_append, patTail_length, List.length_singleton] at hl
    exact mem_image.mpr ⟨c, (hG c).mpr ⟨by omega, by omega, by omega, hπ.2.2.2.1⟩, rfl⟩
  · intro π hπ
    obtain ⟨c, hc, rfl⟩ := mem_image.mp hπ
    obtain ⟨h1, h2, h3, h4⟩ := (hG c).mp hc
    have hl : ([0] ++ patTail c).length - 1 = (patTail c).length := by rw [List.length_append]; simp
    have hl2 := patTail_length c
    rw [hl]
    have hκi : 2 * c.length ≤ κ := by omega
    constructor
    · -- lower
      simp only [cc, hback, ulo]
      by_cases h0 : exact L (2*c.length) (enc (patTail c)) = 0
      · left; rw [h0]; simp
      · right; right
        rw [← hl2] at h0
        obtain ⟨t, e1, e2, e3⟩ := exact_sub h0
        refine ⟨t, by rintro rfl; simp at e1, S.hL t (by rw [e2]; exact h0), e3,
        by unfold lowF; positivity, ?_⟩
        have hr := S.hlo i (2*c.length) hi (by omega) hκi (by omega) hil
        unfold lowF
        rw [e2, hl2, div_le_iff₀ (by positivity)]
        push_cast
        calc (fld Rl (2*c.length) : ℝ) * exact L (2*c.length) (enc (patTail c))
            ≤ (pr ρlo i (2*c.length) * D) * exact L (2*c.length) (enc (patTail c)) :=
              mul_le_mul_of_nonneg_right hr (by positivity)
          _ = _ := by field_simp
    · -- upper
      simp only [dd, hback, uhi]
      refine ⟨by positivity, Or.inr (Or.inr ?_)⟩
      obtain ⟨u, hu, hul⟩ : ∃ u, u = min ((patTail c).length+1) 7 ∧ u ≤ ([0] ++ patTail c).length :=
        ⟨_, rfl, by simp⟩
      set s := [0] ++ patTail c with hs
      have hsl : s.length = (patTail c).length + 1 := by rw [hs, List.length_append]; simp; omega
      set s' := s.drop (s.length - u) with hs'
      have hrow : rowOf T top two (2*c.length) (enc (patTail c)) = look (code s') T [] top := by
        unfold rowOf
        split
        · rename_i h; have := Nat.eq_of_beq_eq_true h; omega
        · rw [hs', code_drop, ← lets_enc u s hul, hen]
          congr 2
          split
          · rename_i h; have := Nat.le_of_ble_eq_true h; show 2*c.length + 1 = u; omega
          · rename_i h
            have : ¬ 2*c.length ≤ 6 := fun hc => by
              rw [show Nat.ble (2*c.length) 6 = true from Nat.ble_eq_true_of_le hc] at h; cases h
            omega
      have hsuf : s' <:+ s := List.drop_suffix _ _
      obtain ⟨hn0, hst⟩ := look_ok (code s') T [] top S.hT S.htop.1
      have hst := hst S.htop.2.1
      rw [hrow]
      set row := look (code s') T [] top with hrdef
      have hκ' : fldc row (κ - 2*c.length) = fld row (min (i - 2*c.length) 21) := by
        unfold fldc
        rcases Nat.lt_or_ge (i - 2*c.length) 10 with c' | c'
        · congr 1; omega
        · rw [stable_eq hst (by omega) (by omega), stable_eq hst (j := min (i - 2*c.length) 21)
            (by omega) (by omega)]
      have hr := S.hhi i (2*c.length) hi (by omega) hκi (by omega) hil
      rw [hκ', hl2]
      have key : ∀ y : ℝ, 0 ≤ y → y * D ≤ fld row (min (i - 2*c.length) 21) →
          pr ρhi i (2*c.length) * y ≤ ((fld Rh (2*c.length) * fld row (min (i - 2*c.length) 21) :
            ℕ) : ℝ) / (D*D) := by
        intro y h0 hy
        rw [le_div_iff₀ (by positivity)]
        push_cast
        calc pr ρhi i (2*c.length) * y * (D * D) = (pr ρhi i (2*c.length) * D) * (y * D) := by ring
          _ ≤ _ := mul_le_mul hr hy (by positivity) (by positivity)
      have trivialCase : D ≤ fld row (min (i - 2*c.length) 21) →
          ∃ t, t ≠ [] ∧ Good t ∧ Sub t s ∧ 0 ≤ hiF D T t (i - 2*c.length) ∧
            pr ρhi i (2*c.length) * hiF D T t (i - 2*c.length) ≤
              ((fld Rh (2*c.length) * fld row (min (i - 2*c.length) 21) : ℕ) : ℝ) / (D*D) := by
        intro h
        obtain ⟨p', a, hp⟩ : ∃ p' a, s = p' ++ [a] :=
          ⟨s.dropLast, s.getLast (by rw [hs]; simp), (List.dropLast_append_getLast _).symm⟩
        refine ⟨[a], by simp, good_single a, ⟨id, fun _ _ _ _ h => h, p', by rw [hp]; simp⟩,
          hiF_nonneg _ _ _ _, ?_⟩
        apply key _ (hiF_nonneg _ _ _ _)
        rw [show hiF D T [a] (i - 2*c.length) =
          1 by unfold hiF; rw [if_pos (Or.inl (by simp))], one_mul]
        exact_mod_cast h
      rcases look_find (s := s') S.hT S.htop.1 with h3 | ⟨t, h3, h4'⟩
      · exact trivialCase (by rw [hrdef, h3]; exact S.htop.2.2 _ (by omega))
      · rw [← hrdef] at h3
        by_cases ht : t.length ≤ 1
        · apply trivialCase
          rw [← h3, S.hroot _ (by rw [code_length]; exact ht) (by rw [h3]; exact hn0)]
          exact S.htop.2.2 _ (by omega)
        · refine ⟨t, by rintro rfl; simp at ht,
        good_of_sub (sub_suffix h4' hsuf) h4, sub_suffix h4' hsuf,
            hiF_nonneg _ _ _ _, ?_⟩
          apply key _ (hiF_nonneg _ _ _ _)
          unfold hiF
          rw [h3, if_neg (by rintro (h | h); exacts [ht h, hn0 h]), div_mul_cancel₀ _ hD.ne']
  · -- upper sum
    rw [sum_image fun c _ c' _ h => hinj h, hB, Fintype.card_fin]
    simp only [dd, hback]
    rw [← sum_div]
    have h1 : ∑ c ∈ G, uhi c ≤ (Z.map fun y => if sqIn (patNum y) (2*y.1+1) steps = true then 0
        else if 2*y.1 ≤ κ then fld Rh (2*y.1) * fldc (rowOf T top two (2*y.1) (patNum y))
          (κ-2*y.1) else 0).sum := by
      refine le_trans (le_of_eq ?_) (sum_le_list _ Z (G.image fun c => (c.length, enc c)) ?_)
      · rw [sum_image hpinj]
        apply sum_congr rfl
        intro c hc
        obtain ⟨h1, h2, h3, h4⟩ := (hG c).mp hc
        simp only
        rw [hnum, if_neg, if_pos (by omega)]
        intro hs
        exact sqIn_sound (hen c).symm (by rw [List.length_append, patTail_length]; simp; omega) hs
          h4
      · intro y hy
        obtain ⟨c, hc, rfl⟩ := mem_image.mp hy
        obtain ⟨h1, h2, _, h4⟩ := (hG c).mp hc
        have := S.hEl
        refine (mem_pairsOf Es 1 _).mpr ⟨c.length - 1, by omega, by simp only; omega, ?_⟩
        apply S.hE _ _ c (by omega)
        unfold patTail at h4
        rw [← List.append_assoc] at h4
        exact h4.left
    have h2 : D*(D*D) + B*(∑ c ∈ G, uhi c + D*rest) ≤ B*(3*(D*D)) :=
      le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add_right h1 _)) _) g1
    have h3 : (D:ℝ)*(D*D) + B*((∑ c ∈ G, (uhi c : ℝ)) + D*rest) ≤
      B*(3*(D*D)) := by exact_mod_cast h2
    have h4 := S.hrest
    have hB0 : (0:ℝ) ≤ (B:ℝ)/D := by positivity
    have h5 : (1:ℝ) ≤ (B:ℝ)/D * (3 - (∑ c ∈ G, (uhi c : ℝ))/(D*D) - rest/D) := by
      have e : (B:ℝ)/D * (3 - (∑ c ∈ G, (uhi c : ℝ))/(D*D) - rest/D) =
          (B*(3*(D*D)) - B*((∑ c ∈ G, (uhi c : ℝ)) + D*rest))/(D*(D*D)) := by field_simp; ring
      rw [e, le_div_iff₀ (by positivity)]
      linarith
    refine h5.trans (mul_le_mul_of_nonneg_left ?_ hB0)
    push_cast
    linarith
  · -- lower sum
    rw [sum_image fun c _ c' _ h => hinj h, hA, Fintype.card_fin]
    simp only [cc, hback]
    rw [← sum_div]
    have h1 : (Z.map fun y => if sqIn (patNum y) (2*y.1+1) steps = true then 0
        else if 2*y.1 ≤ κ then fld Rl (2*y.1) * exact L (2*y.1) (patNum y) else 0).sum ≤ ∑ c ∈ G,
          ulo c := by
      rw [← List.sum_toFinset _ hZn]
      refine le_trans (sum_le_sum_of_ne_zero (t := G.image fun c => (c.length, enc c)) ?_)
        (le_of_eq ?_)
      · intro y hy h0
        rw [List.mem_toFinset] at hy
        obtain ⟨c, h1, h2, rfl⟩ := hword y hy
        refine mem_image.mpr ⟨c, (hG c).mpr ⟨h2, h1, ?_, ?_⟩, rfl⟩
        · by_contra hc
          apply h0
          simp only
          rw [if_neg (show ¬ 2*c.length ≤ κ by omega)]; simp
        · simp only at h0
          rw [hnum] at h0
          have h3 : exact L (patTail c).length (enc (patTail c)) ≠ 0 := by
            intro hc
            rw [patTail_length] at hc
            apply h0; rw [hc]; simp
          obtain ⟨t, _, e2, e3⟩ := exact_sub h3
          exact good_of_sub e3 (S.hL t (by rw [e2]; exact h3))
      · rw [sum_image hpinj]
        apply sum_congr rfl
        intro c hc
        obtain ⟨h1, h2, h3, h4⟩ := (hG c).mp hc
        simp only
        rw [hnum, if_neg, if_pos (by omega)]
        intro hs
        exact sqIn_sound (hen c).symm (by rw [List.length_append, patTail_length]; simp; omega) hs
          h4
    have h2 : A*(3*(D*D)) ≤ D*(D*D) + A*(∑ c ∈ G, ulo c) :=
      g2.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ h1) _)
    have h3 : (A:ℝ)*(3*(D*D)) ≤ D*(D*D) + A*(∑ c ∈ G, (ulo c : ℝ)) := by exact_mod_cast h2
    have e : (A:ℝ)/D * (((4:ℕ):ℝ) - 1 - (∑ c ∈ G, (ulo c : ℝ))/(D*D)) =
        (A*(3*(D*D)) - A*(∑ c ∈ G, (ulo c : ℝ)))/(D*(D*D)) := by push_cast; field_simp; ring
    rw [e, div_le_one (by positivity)]
    linarith

end LargeLists.Check
