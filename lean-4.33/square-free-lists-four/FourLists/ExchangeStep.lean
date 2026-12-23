module

public import FourLists.CheckExchange
public import FourLists.Exchange
public import FourLists.GrowthStep

/-!
# Soundness of the checker for the exchange

`exchange_of_check`: if `exchangeOk` returns `true`, then `F (S y) i + g W i ≤ F (S 0) i` for all `i
≥ 10`, with the margins `g` of the list (as fractions of `D`). All bounds are statements about
natural numbers.
-/

@[expose] public section

namespace LargeLists.Check

open LargeLists Finset
open scoped Classical

/-! ## Reading the tables for any word -/

/-- The row found for `s` bounds `F s`. -/
def UpperValid (D : ℕ) (T : Trie) (top : ℕ) : Prop := ∀ s : List (Fin 4), s ≠ [] → Good s → ∀ j,
  F s j * D ≤ fldc (rowAny T top s.length (enc s)) j * W (Fin 4) j

/-- The value found for `s` bounds `F s` from below. -/
def LowerValid (D : ℕ) (L : Trie) : Prop := ∀ s : List (Fin 4), s ≠ [] → ∀ j,
  exactAny L s.length (enc s) * W (Fin 4) j ≤ F s j * D

theorem upper_valid {D : ℕ} {T : Trie} {top : ℕ} (hD : 0 < D) (hT : T.ok = true) (h0 : top ≠ 0)
    (h1 : stable top = true) (h2 : ∀ j ≤ 21, D ≤ fld top j)
    (hroot : ∀ t : List ℕ, t.length ≤ 1 → Trie.find t T ≠ 0 → Trie.find t T = top)
    (hv : ∀ k, HiValid (Fin 4) (hiF D T) k) : UpperValid D T top := by
  intro s hne hg j
  have hD' : (0:ℝ) < D := by exact_mod_cast hD
  obtain ⟨u, hu, hul⟩ : ∃ u, u = min s.length 7 ∧ u ≤ s.length := ⟨_, rfl, by simp⟩
  set s' := s.drop (s.length - u) with hs'
  have hrow : rowAny T top s.length (enc s) = look (code s') T [] top := by
    unfold rowAny
    rw [hs', code_drop, ← lets_enc u s hul]
    congr 2
    split
    · rename_i h; have := Nat.le_of_ble_eq_true h; omega
    · rename_i h
      have : ¬ s.length ≤ 7 := fun hc => by
        rw [show Nat.ble s.length 7 = true from Nat.ble_eq_true_of_le hc] at h; cases h
      omega
  have hsuf : s' <:+ s := List.drop_suffix _ _
  obtain ⟨hn0, hst⟩ := look_ok (code s') T [] top hT h0
  have hst := hst h1
  rw [hrow]
  have hc : fldc (look (code s') T [] top) j = fld (look (code s') T [] top) (min j 21) := by
    unfold fldc
    rcases Nat.lt_or_ge j 10 with c | c
    · congr 1; omega
    · rw [stable_eq hst (by omega) (by omega), stable_eq hst (j := min j 21) (by omega) (by omega)]
  rw [hc]
  have triv : look (code s') T [] top = top →
      F s j * D ≤ fld (look (code s') T [] top) (min j 21) * W (Fin 4) j := by
    intro h
    rw [h, mul_comm]
    exact Nat.mul_le_mul (h2 _ (by omega)) (F_le_W hne j)
  rcases look_find (s := s') hT h0 with h3 | ⟨t, h3, h4⟩
  · exact triv h3
  · by_cases ht : t.length ≤ 1
    · apply triv
      rw [← h3]
      exact hroot _ (by rw [code_length]; exact ht) (by rw [h3]; exact hn0)
    · have h5 : Sub t s := sub_suffix h4 hsuf
      have h6 := hv j t (by rintro rfl; simp at ht) (good_of_sub h5 hg)
      unfold hiF at h6
      rw [h3, if_neg (by rintro (h | h); exacts [ht h, hn0 h]), div_mul_eq_mul_div,
        le_div_iff₀ hD'] at h6
      have h7 : F t j * D ≤ fld (look (code s') T [] top) (min j 21) *
        W (Fin 4) j := by exact_mod_cast h6
      exact (Nat.mul_le_mul_right _ (h5.F_le j)).trans h7

theorem exactAny_sub {L : Trie} {s : List (Fin 4)} (hne : s ≠ [])
    (h : exactAny L s.length (enc s) ≠ 0) :
    ∃ t : List (Fin 4), t ≠ [] ∧ Trie.find (code t) L = exactAny L s.length (enc s) ∧ Sub s t := by
  have e : exactAny L s.length (enc s) = Trie.find (names (code s) []) L := by
    unfold exactAny
    rw [get_eq_find, lets_enc _ _ le_rfl, List.take_of_length_le (by rw [code_length])]
  rw [e] at h ⊢
  obtain ⟨t, h1, h2, h3⟩ := names_word h
  exact ⟨t, by rintro rfl; exact hne (List.length_eq_zero_iff.mp h1.symm), by rw [h2], h3⟩

theorem lower_valid {D : ℕ} {L : Trie} (hD : 0 < D)
    (hL : ∀ t : List (Fin 4), Trie.find (code t) L ≠ 0 → Good t)
    (hv : ∀ k, LoValid (Fin 4) (lowF D L) k) : LowerValid D L := by
  intro s hne j
  have hD' : (0:ℝ) < D := by exact_mod_cast hD
  by_cases h : exactAny L s.length (enc s) = 0
  · rw [h, zero_mul]; exact Nat.zero_le _
  obtain ⟨t, h1, h2, h3⟩ := exactAny_sub hne h
  have h4 := hv j t h1 (hL t (by rw [h2]; exact h))
  unfold lowF at h4
  rw [h2, div_mul_eq_mul_div, div_le_iff₀ hD'] at h4
  have h5 : exactAny L s.length (enc s) * W (Fin 4) j ≤ F t j * D := by exact_mod_cast h4
  exact h5.trans (Nat.mul_le_mul_right _ (h3.F_le j))

/-! ## The program -/

theorem swap_spec (y : Fin 4) : ∀ (m : ℕ) (p : List (Fin 4)), p.length = m →
    swap y m (enc p) = enc (p.map (Equiv.swap y 0))
  | 0, p, h => by rw [List.length_eq_zero_iff.mp h]; rfl
  | m+1, p, h => by
    obtain ⟨p', a, rfl⟩ : ∃ p' a, p = p' ++ [a] := by
      have hw : p ≠ [] := by rintro rfl; simp at h
      exact ⟨p.dropLast, p.getLast hw, (List.dropLast_append_getLast hw).symm⟩
    have h1 : enc (p' ++ [a]) / 4 = enc p' := by rw [enc_snoc]; have := a.isLt; omega
    have h2 : enc (p' ++ [a]) % 4 = a.val := by rw [enc_snoc]; have := a.isLt; omega
    unfold swap
    rw [force_eq, force_eq, show Nat.div (enc (p' ++ [a])) 4 = _ from h1,
      show Nat.mod (enc (p' ++ [a])) 4 = _ from h2,
      swap_spec y m p' (by simpa using h), List.map_append, List.map_cons, List.map_nil, enc_snoc]
    show 4 * enc (p'.map _) + _ = _
    congr 1
    split
    · rename_i h3
      obtain rfl : a = 0 := Fin.ext (Nat.eq_of_beq_eq_true h3)
      simp
    · rename_i h3
      have h3 : a ≠ 0 := by rintro rfl; cases h3
      split
      · rename_i h4
        obtain rfl : a = y := Fin.ext (Nat.eq_of_beq_eq_true h4)
        simp
      · rename_i h4
        have h4 : a ≠ y := by rintro rfl; rw [Nat.beq_refl] at h4; cases h4
        rw [Equiv.swap_apply_of_ne_of_ne h4 h3]

theorem enc_swapped (S p : List (Fin 4)) (y : Fin 4) :
    Nat.add (shl (Nat.add (Nat.mul 4 (enc S)) y) p.length) (swap y p.length (enc p)) =
      enc (S ++ [y] ++ p.map (Equiv.swap y 0)) := by
  rw [swap_spec y _ p rfl, enc_append (S ++ [y]), List.length_map, enc_snoc, shl_eq]; rfl

theorem upSum_eq (R i : ℕ) : ∀ (l : Words) (s : ℕ), upSum R i l s =
    s + (l.map fun y => if y.1 ≤ i then fld R y.1 * fldc y.2 (i-y.1) else 0).sum
  | [], s => by simp [upSum]
  | (m, row) :: l, s => by
    unfold upSum
    split
    · rename_i h
      have h : ¬ m ≤ i :=
        fun hc => by rw [show Nat.ble m i = true from Nat.ble_eq_true_of_le hc] at h; cases h
      rw [upSum_eq R i l]; simp [h]
    · rename_i h
      have h := Nat.le_of_ble_eq_true h
      rw [force_eq, upSum_eq R i l]
      have fin : ∀ z, z = fldc row (i-m) → Nat.add s (Nat.mul (fld R m) z) +
          (l.map fun y => if y.1 ≤ i then fld R y.1 * fldc y.2 (i-y.1) else 0).sum =
          s + (((m, row) :: l).map fun y => if y.1 ≤ i then fld R y.1 *
            fldc y.2 (i-y.1) else 0).sum := by
        rintro z rfl
        simp only [List.map_cons, List.sum_cons, h, if_true]
        show s + fld R m * _ + _ = _; ring
      cases hb : Nat.ble (Nat.sub i m) 10 with
      | true =>
        have h2 : i - m ≤ 10 := Nat.le_of_ble_eq_true hb
        exact fin _ (by unfold fldc; rw [min_eq_left h2]; rfl)
      | false =>
        have : ¬ i - m ≤ 10 := fun hc => by
          rw [show Nat.ble (Nat.sub i m) 10 = true from Nat.ble_eq_true_of_le hc] at hb; cases hb
        exact fin _ (by unfold fldc; rw [min_eq_right (by omega)])

theorem lowSum_eq (R i : ℕ) : ∀ (l : Words) (s : ℕ), lowSum R i l s =
    s + (l.map fun y => if y.1 ≤ i then fld R y.1 * y.2 else 0).sum
  | [], s => by simp [lowSum]
  | (m, v) :: l, s => by
    unfold lowSum
    split
    · rename_i h
      have h : ¬ m ≤ i :=
        fun hc => by rw [show Nat.ble m i = true from Nat.ble_eq_true_of_le hc] at h; cases h
      rw [lowSum_eq R i l]; simp [h]
    · rename_i h
      have h := Nat.le_of_ble_eq_true h
      rw [force_eq, lowSum_eq R i l]
      simp only [List.map_cons, List.sum_cons, h, if_true]
      show s + fld R m * _ + _ = _; ring

theorem gapOk_spec {D tail : ℕ} {up lo : Words} : ∀ (Rs : List (ℕ × ℕ)) (gs : List ℕ) (i : ℕ),
    gapOk D tail up lo i Rs gs = true → ∀ j (hj : j < Rs.length),
      upSum Rs[j].1 (i+j) up (D * (tail + gs.getD j 0)) ≤ lowSum Rs[j].2 (i+j) lo 0
  | [], _, _, _, j, hj => by simp at hj
  | _ :: _, [], _, h, _, _ => by simp [gapOk] at h
  | (Rh, Rl) :: Rs, g :: gs, i, h, j, hj => by
    unfold gapOk at h
    split at h
    · rename_i h1
      cases j with
      | zero => exact Nat.le_of_ble_eq_true h1
      | succ j =>
        have := gapOk_spec Rs gs (i+1) h j (by simpa using hj)
        rw [show i + 1 + j = i + (j+1) by ring] at this
        simpa using this
    · cases h

theorem gain_spec {S : List (Fin 4)} {y : Fin 4} : ∀ ps : Words, gainOk (enc S) S.length y ps =
    true →
    ∃ qs : List (List (Fin 4)), ps = qs.map pack ∧
      (∀ q ∈ qs, q.length ≤ 16 ∧ ¬ Good (S ++ [y] ++ q.map (Equiv.swap y 0))) ∧
      qs.Pairwise fun p q => ¬ (p <+: q ∨ q <+: p)
  | [], _ => ⟨[], rfl, by simp, List.Pairwise.nil⟩
  | (m, p) :: ps, h => by
    unfold gainOk at h
    split at h
    · rename_i h1
      simp only [Bool.and_eq_true] at h1
      obtain ⟨⟨⟨c0, c1⟩, c2⟩, c3⟩ := h1
      obtain ⟨qs, rfl, b2, b3⟩ := gain_spec ps h
      have c1 := Nat.eq_of_beq_eq_true c1
      rw [low_eq] at c1
      obtain ⟨q, rfl, rfl⟩ := exists_word m p (by rw [← c1]; exact Nat.mod_lt _ (by positivity))
      refine ⟨q :: qs, rfl, ?_, List.pairwise_cons.mpr ⟨free_spec qs c3, b3⟩⟩
      intro q' hq'
      rcases List.mem_cons.mp hq' with rfl | hq'
      · refine ⟨Nat.le_of_ble_eq_true c0, sqIn_sound (enc_swapped S q' y) ?_ c2⟩
        simp only [List.length_append, List.length_map, List.length_singleton]; rfl
      · exact b2 q' hq'
    · cases h

theorem gainTerms_eq (L : Trie) (S : List (Fin 4)) : ∀ qs : List (List (Fin 4)),
    gainTerms L (enc S) S.length (qs.map pack) =
      qs.map fun q => (q.length, exactAny L (S ++ [0] ++ q).length (enc (S ++ [0] ++ q)))
  | [] => rfl
  | q :: qs => by
    rw [List.map_cons]
    unfold gainTerms
    rw [force_eq, gainTerms_eq L S qs, List.map_cons]
    congr 3
    · simp only [List.length_append, List.length_singleton]; rfl
    · rw [enc_append (S ++ [0]), enc_snoc, shl_eq]; rfl

/-- What one candidate adds to the upper sum. -/
def valLost (T : Trie) (top s n y R i : ℕ) (x : ℕ × ℕ) : ℕ :=
  if noKill (Nat.mul 4 s) (Nat.succ n) x.2 x.1 = true then 0
  else
    let u := Nat.add (shl (Nat.add (Nat.mul 4 s) y) x.1) (swap y x.1 x.2)
    if sqIn u (Nat.add (Nat.succ n) x.1) steps = true then 0
    else if x.1 ≤ i then fld R x.1 * fldc (rowAny T top (Nat.add (Nat.succ n) x.1) u) (i-x.1) else 0

theorem lostTerms_sum (T : Trie) (top s n y R i : ℕ) : ∀ l : Words,
    ((lostTerms T top s n y l).map fun x => if x.1 ≤ i then fld R x.1 * fldc x.2 (i-x.1) else 0).sum
      =
      (l.map (valLost T top s n y R i)).sum
  | [] => rfl
  | (m, x) :: l => by
    have ih := lostTerms_sum T top s n y R i l
    unfold lostTerms
    rw [force_eq, List.map_cons, List.sum_cons, ← ih]
    split
    · rename_i h; unfold valLost; rw [if_pos h, Nat.zero_add]
    · rename_i h
      have h : ¬ noKill (Nat.mul 4 s) (Nat.succ n) x m = true := by rw [h]; simp
      rw [force_eq, force_eq]
      split
      · rename_i h1; unfold valLost; simp only [if_neg h, if_pos h1, Nat.zero_add]
      · rename_i h1
        have h1 : ¬ sqIn (Nat.add (shl (Nat.add (Nat.mul 4 s) y) m) (swap y m x))
          (Nat.add (Nat.succ n) m) steps = true := by
          rw [h1]; simp
        rw [force_eq, List.map_cons, List.sum_cons]
        unfold valLost
        simp only [if_neg h, if_neg h1]

/-! ## The comparison -/

/-- `Rs` lists rows of bounds for `W (i-n) / W i`, upper and lower, for `i = 10, …, 26`. -/
def RowsValid (D : ℕ) (Rs : List (ℕ × ℕ)) : Prop := ∀ i n, 10 ≤ i → 1 ≤ n → n ≤ min i 26 → n ≤ 16 →
  ∀ h : min i 26 - 10 < Rs.length, W (Fin 4) (i-n) * D ≤ fld (Rs[min i 26 - 10]).1 n * W (Fin 4) i ∧
    fld (Rs[min i 26 - 10]).2 n * W (Fin 4) i ≤ W (Fin 4) (i-n) * D

theorem exchange_of_check {D : ℕ} (hD : 0 < D) {T L : Trie} {E : List (List ℕ)} {Rs : List (ℕ × ℕ)}
    {top M tail : ℕ}
    {K : Words} {gs : List ℕ} (hT : UpperValid D T top) (hL : LowerValid D L) (hE : EOk E)
      (hR : RowsValid D Rs)
    (hRl : Rs.length = 17) (hM : M ≤ 16) (hME : M ≤ 2 * E.length + 1)
    {B R : List (Fin 4)} {y : Fin 4} (hS : Good (B ++ y :: R)) (h0 : (0 : Fin 4) ∉ B ++ y :: R)
      (hy : y ∉ R)
    (hSy : Good (B ++ y :: R ++ [y]))
    (h : exchangeOk D T L E Rs top M (enc (B ++ y :: R)) (B ++ y :: R).length y tail K gs = true)
    {i : ℕ} (hi : 10 ≤ i)
    (htail : (∑ x ∈ pairs (R.length+2) ((B ++ y :: R).length+1) M i, W (Fin 4) (i - (x.1 + x.2))) *
      D ≤
      tail * W (Fin 4) i) :
    F (B ++ y :: R ++ [y]) i * D + gs.getD (min i 26 - 10) 0 * W (Fin 4) i ≤
      F (B ++ y :: R ++ [0]) i * D := by
  have hex := fun K₁ K₂ => exchange_kills hS h0 hy i M K₁ K₂
  rw [show (fun a b : Fin 4 => Classical.propDecidable (a = b)) =
    instDecidableEqFin 4 from Subsingleton.elim _ _] at hex
  set S := B ++ y :: R with hSdef
  set σ := Equiv.swap y (0 : Fin 4) with hσ
  have hyS : y ≠ 0 := by rintro rfl; exact h0 (by simp [hSdef])
  have hσσ : ∀ v : List (Fin 4), (v.map σ).map σ = v := fun v => by
    rw [List.map_map]; conv_rhs => rw [← List.map_id v]
    apply List.map_congr_left; intro a _; simp [hσ]
  have hinj : Function.Injective (List.map σ) := List.map_injective_iff.mpr σ.injective
  unfold exchangeOk at h
  split at h
  · cases h
  rename_i h1
  obtain ⟨qs, rfl, k1, k2⟩ := gain_spec K h1
  have hil : min i 26 - 10 < Rs.length := by rw [hRl]; omega
  have h2 := gapOk_spec _ _ _ h (min i 26 - 10) hil
  rw [show 10 + (min i 26 - 10) =
    min i 26 by omega, upSum_eq, lowSum_eq, gainTerms_eq, Nat.zero_add, List.map_map] at h2
  set κ := min i 26 with hκ
  set g := gs.getD (κ - 10) 0 with hg
  set Rh := (Rs[κ - 10]).1 with hRh
  set Rl := (Rs[κ - 10]).2 with hRl'
  set w := W (Fin 4) i with hw
  have hqd : qs.Nodup := k2.imp fun h => by rintro rfl; exact h (Or.inl (List.prefix_refl _))
  have hfree : ∀ p ∈ qs.toFinset, ∀ q ∈ qs.toFinset, p <+: q → p = q := by
    intro p hp q hq hpq
    exact prefix_eq k2 p (List.mem_toFinset.mp hp) q (List.mem_toFinset.mp hq) hpq
  let K₂ : Finset (List (Fin 4)) := ((range (M+1)).biUnion fun m => wordsOf (Fin 4) m).filter
    fun p =>
    p.length ≤ i ∧ Good (S ++ [y] ++ p) ∧ Kill (S ++ [0]) 0 (p.map σ)
  have hK₂ : ∀ p, p ∈ K₂ ↔ p.length ≤ M ∧ p.length ≤ i ∧ Good (S ++ [y] ++ p) ∧
    Kill (S ++ [0]) 0 (p.map σ) := by
    intro p
    simp only [K₂, mem_filter, mem_biUnion, mem_range, mem_wordsOf]
    constructor
    · rintro ⟨⟨m, hm, rfl⟩, h⟩; exact ⟨by omega, h⟩
    · rintro ⟨hm, h⟩; exact ⟨⟨_, by omega, rfl⟩, h⟩
  have main := hex qs.toFinset K₂ (fun p hp => (k1 p (List.mem_toFinset.mp hp)).2) hfree (by
    intro p c1 c2 c3 c4 c5 c6
    refine (hK₂ p).mpr ⟨c5, c6, c2, by simpa using c1, ?_, c3, ?_⟩
    · rw [List.append_assoc] at c2
      have h3 : [0] ++ p.map σ = ([y] ++ p).map σ := by simp [hσ]
      rw [h3]
      exact (good_map fun a _ b _ h => σ.injective h).mpr c2.right
    · rwa [← List.map_dropLast])
  -- the words lost after `S y` only
  have low : (qs.map ((fun y => if y.1 ≤ κ then fld Rl y.1 * y.2 else 0) ∘ fun q =>
      (q.length, exactAny L (S ++ [0] ++ q).length (enc (S ++ [0] ++ q))))).sum * w ≤
        D * D * ∑ p ∈ qs.toFinset, Fp (S ++ [0]) p i := by
    rw [← List.sum_toFinset _ hqd, sum_mul, mul_sum]
    apply sum_le_sum
    intro q hq
    obtain ⟨c1, c2⟩ := k1 q (List.mem_toFinset.mp hq)
    simp only [Function.comp]
    split
    · rename_i h3
      have h4 : 1 ≤ q.length := by
        rw [Nat.one_le_iff_ne_zero, Ne, List.length_eq_zero_iff]
        rintro rfl; exact c2 (by simpa using hSy)
      have h5 := (hR i q.length hi h4 h3 c1 hil).2
      have h6 := hL (S ++ [0] ++ q) (by simp) (i - q.length)
      unfold Fp
      rw [if_pos (by omega)]
      calc _ = (fld Rl q.length * w) * exactAny L (S ++ [0] ++ q).length
               (enc (S ++ [0] ++ q)) := by ring
        _ ≤ (W (Fin 4) (i - q.length) * D) * exactAny L (S ++ [0] ++ q).length
          (enc (S ++ [0] ++ q)) :=
          Nat.mul_le_mul_right _ h5
        _ = D * (exactAny L (S ++ [0] ++ q).length (enc (S ++ [0] ++ q)) *
          W (Fin 4) (i - q.length)) := by ring
        _ ≤ D * (F (S ++ [0] ++ q) (i - q.length) * D) := Nat.mul_le_mul_left _ h6
        _ = _ := by ring
    · rw [zero_mul]; exact Nat.zero_le _
  -- the words lost after `S 0` only
  set C := cands M E (Nat.mul 4 (enc S)) (Nat.succ S.length) with hC
  rw [lostTerms_sum, ← hκ] at h2
  have up : D * D * ∑ p ∈ K₂, Fp (S ++ [y]) p i ≤
    (C.map (valLost T top (enc S) S.length y Rh κ)).sum * w := by
    refine le_trans ?_ (Nat.mul_le_mul_right w (sum_le_list _ C (K₂.image fun p => pack (p.map σ))
      ?_))
    · rw [sum_image, mul_sum, sum_mul]
      · apply sum_le_sum
        intro p hp
        obtain ⟨c1, c2, c3, c4⟩ := (hK₂ p).mp hp
        have h4 : 1 ≤ p.length := by
          rw [Nat.one_le_iff_ne_zero, Ne, List.length_eq_zero_iff]
          rintro rfl; exact c4.1 rfl
        have h3 : p.length ≤ κ := by omega
        have hu : Nat.add (shl (Nat.add (Nat.mul 4 (enc S)) y) (p.map σ).length)
          (swap y (p.map σ).length (enc (p.map σ))) =
            enc (S ++ [y] ++ p) := by rw [enc_swapped, hσσ]
        have hl : Nat.add (Nat.succ S.length) (p.map σ).length = (S ++ [y] ++ p).length := by
          simp only [List.length_append, List.length_map, List.length_singleton]; rfl
        have n1 : ¬ noKill (Nat.mul 4 (enc S)) (Nat.succ S.length) (enc (p.map σ))
          (p.map σ).length = true := by
          intro hc
          refine noKill_sound (h := S ++ [0]) ?_ c4
          rw [enc_snoc, List.length_append]; exact hc
        have n2 : ¬ sqIn (enc (S ++ [y] ++ p)) (S ++ [y] ++ p).length steps = true := fun hc =>
          sqIn_sound rfl rfl hc c3
        unfold valLost pack
        simp only [if_neg n1, hu, hl, if_neg n2]
        rw [List.length_map, if_pos h3]
        have h5 := (hR i p.length hi h4 h3 (by omega) hil).1
        have h6 := hT (S ++ [y] ++ p) (by simp) c3 (i - p.length)
        have h7 : ∀ row, fldc row (i - p.length) = fldc row (κ - p.length) := fun row => by
          unfold fldc; congr 1; omega
        rw [h7] at h6
        unfold Fp
        rw [if_pos c2]
        calc _ = D * (F (S ++ [y] ++ p) (i - p.length) * D) := by ring
          _ ≤ D * (fldc (rowAny T top (S ++ [y] ++ p).length (enc (S ++ [y] ++ p))) (κ - p.length) *
              W (Fin 4) (i - p.length)) := Nat.mul_le_mul_left _ h6
          _ = fldc (rowAny T top (S ++ [y] ++ p).length (enc (S ++ [y] ++ p))) (κ - p.length) *
              (W (Fin 4) (i - p.length) * D) := by ring
          _ ≤ fldc (rowAny T top (S ++ [y] ++ p).length (enc (S ++ [y] ++ p))) (κ - p.length) *
              (fld Rh p.length * w) := Nat.mul_le_mul_left _ h5
          _ = _ := by ring
      · intro p _ q _ hpq
        exact hinj (enc_inj (Prod.mk.inj hpq).1 (Prod.mk.inj hpq).2)
    · intro x hx
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hx
      obtain ⟨c1, _, _, c4⟩ := (hK₂ p).mp hp
      have := cands_complete hE hME c4 (by rw [List.length_map]; exact c1)
      rw [enc_snoc, List.length_append] at this
      exact this
  have h3 := Nat.mul_le_mul_right w h2
  have h4 := Nat.mul_le_mul_left (D*D) main
  have h5 := Nat.mul_le_mul_left D htail
  refine Nat.le_of_mul_le_mul_left ?_ hD
  rw [add_mul] at h3
  simp only [mul_add] at h4 h3 ⊢
  linarith

end LargeLists.Check
