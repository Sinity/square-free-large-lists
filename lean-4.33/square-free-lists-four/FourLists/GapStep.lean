module

public import FourLists.CheckGap
public import FourLists.ExchangeStep
public import FourLists.Known

/-!
# The gap at the letter that is not new

`gap_of_check`: if `loseOk` returns `true` for `c`, `S` and the fees `fee`, then after every history
that ends in `c 0 S` the letter 0 leaves less continuations than after `S` alone, and the difference
is at least the fee.
-/

@[expose] public section

namespace LargeLists.Check

open LargeLists Finset
open scoped Classical

/-- Row `i`, field `n + 4`, bounds `D W (i-n) / W i` from below; here `i = j - l` and `i - n = j -
m`. -/
def GapRows (D : ℕ) (Rs : List ℕ) : Prop := ∀ j l m, l ≤ j → m ≤ j → l ≤ m + 4 → m ≤ l + 8 →
  fld (Rs.getD (min (j-l) 44) 0) (m + 4 - l) * W (Fin 4) (j-l) ≤ D * W (Fin 4) (j-m)

theorem feesOk_spec {D : ℕ} {fee : ℕ → ℕ} {ts : Words} : ∀ (Rs : List ℕ) (i : ℕ),
    feesOk D fee ts i Rs = true →
    ∀ j < Rs.length, D * fee (i+j) ≤ lowSum (Rs.getD j 0) (i+j+4) ts 0
  | [], _, _, j, hj => by simp at hj
  | R :: Rs, i, h, j, hj => by
    unfold feesOk at h
    split at h
    · rename_i h1
      cases j with
      | zero => exact Nat.le_of_ble_eq_true h1
      | succ j =>
        have := feesOk_spec Rs (i+1) h j (by simpa using hj)
        rw [show i + 1 + j = i + (j+1) by ring] at this
        rwa [List.getD_cons_succ]
    · cases h

theorem losesOk_spec {w : List (Fin 4)} : ∀ ps : Words, losesOk (enc w) w.length ps = true →
    ∃ qs : List (List (Fin 4)), ps = qs.map pack ∧ (∀ q ∈ qs, ¬ Good (w ++ q)) ∧
      qs.Pairwise fun p q => ¬ (p <+: q ∨ q <+: p)
  | [], _ => ⟨[], rfl, by simp, List.Pairwise.nil⟩
  | (m, p) :: ps, h => by
    unfold losesOk at h
    split at h
    · rename_i h1
      simp only [Bool.and_eq_true] at h1
      obtain ⟨⟨c1, c2⟩, c3⟩ := h1
      obtain ⟨qs, rfl, b2, b3⟩ := losesOk_spec ps h
      have c1 := Nat.eq_of_beq_eq_true c1
      rw [low_eq] at c1
      obtain ⟨q, rfl, rfl⟩ := exists_word m p (by rw [← c1]; exact Nat.mod_lt _ (by positivity))
      refine ⟨q :: qs, rfl, ?_, List.pairwise_cons.mpr ⟨free_spec qs c3, b3⟩⟩
      intro q' hq'
      rcases List.mem_cons.mp hq' with rfl | hq'
      · refine sqIn_sound ?_ ?_ c2
        · rw [enc_append, shl_eq]; rfl
        · rw [List.length_append]; rfl
      · exact b2 q' hq'
    · cases h

theorem loseTerms_eq (L : Trie) (S : List (Fin 4)) : ∀ qs : List (List (Fin 4)),
    loseTerms L (Nat.mul 4 (enc S)) S.length (qs.map pack) =
      qs.map fun q => (q.length + 4 - S.length,
        exactAny L (S ++ [0] ++ q).length (enc (S ++ [0] ++ q)))
  | [] => rfl
  | q :: qs => by
    rw [List.map_cons]
    unfold loseTerms
    rw [force_eq, loseTerms_eq L S qs, List.map_cons]
    congr 3
    · simp only [List.length_append, List.length_singleton]; rfl
    · rw [enc_append (S ++ [0]), enc_snoc, shl_eq]; rfl

/-- The sum of the terms, against the words that are lost. -/
theorem lose_sum {D : ℕ} {L : Trie} {Rs : List ℕ} (hL : LowerValid D L) (hR : GapRows D Rs)
    {S : List (Fin 4)}
    {qs : List (List (Fin 4))} (hd : qs.Nodup) (hq : ∀ q ∈ qs, S.length ≤ q.length + 4 ∧ q.length ≤
      S.length + 8)
    {j : ℕ} (hj : S.length ≤ j) :
    lowSum (Rs.getD (min (j - S.length) 44) 0) (min (j - S.length) 44 + 4) (qs.map fun q =>
      (q.length + 4 - S.length, exactAny L (S ++ [0] ++ q).length (enc (S ++ [0] ++ q)))) 0 *
        W (Fin 4) (j - S.length) ≤
        D * D * ∑ q ∈ qs.toFinset, Fp (S ++ [0]) q j := by
  rw [lowSum_eq, Nat.zero_add, List.map_map, ← List.sum_toFinset _ hd, sum_mul, mul_sum]
  apply sum_le_sum
  intro q hq'
  obtain ⟨h1, h2⟩ := hq q (List.mem_toFinset.mp hq')
  simp only [Function.comp]
  split
  · rename_i h3
    have h4 : q.length ≤ j := by omega
    have h5 := hR j S.length q.length hj h4 h1 h2
    have h6 := hL (S ++ [0] ++ q) (by simp) (j - q.length)
    unfold Fp
    rw [if_pos h4]
    calc _ = (fld (Rs.getD (min (j - S.length) 44) 0) (q.length + 4 - S.length) *
             W (Fin 4) (j - S.length)) *
          exactAny L (S ++ [0] ++ q).length (enc (S ++ [0] ++ q)) := by ring
      _ ≤ (D * W (Fin 4) (j - q.length)) * exactAny L (S ++ [0] ++ q).length
        (enc (S ++ [0] ++ q)) :=
        Nat.mul_le_mul_right _ h5
      _ = D * (exactAny L (S ++ [0] ++ q).length (enc (S ++ [0] ++ q)) *
        W (Fin 4) (j - q.length)) := by ring
      _ ≤ D * (F (S ++ [0] ++ q) (j - q.length) * D) := Nat.mul_le_mul_left _ h6
      _ = _ := by ring
  · rw [zero_mul]; exact Nat.zero_le _

theorem ofLetters_eq (S : List (Fin 4)) : ofLetters (S.map Fin.val) = enc S := by
  unfold ofLetters
  induction S using List.reverseRecOn with
  | nil => rfl
  | append_singleton S a ih =>
    rw [List.map_append, List.foldl_append, ih, enc_snoc]; rfl

theorem smallSum_le (S : List (Fin 4)) (j : ℕ) : ∀ qs : List (List (Fin 4)),
    smallSum (Nat.mul 4 (enc S)) S.length j (qs.map pack) ≤ (qs.map fun q => Fp (S ++ [0]) q j).sum
  | [] => le_rfl
  | q :: qs => by
    rw [List.map_cons, List.map_cons, List.sum_cons, Nat.add_comm]
    unfold smallSum
    refine Nat.add_le_add (smallSum_le S j qs) ?_
    have e1 : Nat.add (shl (Nat.mul 4 (enc S)) q.length) (enc q) = enc (S ++ [0] ++ q) := by
      rw [enc_append (S ++ [0]), enc_snoc, shl_eq]; rfl
    have e2 : Nat.add (Nat.succ S.length) q.length = (S ++ [0] ++ q).length := by
      simp only [List.length_append, List.length_singleton]; rfl
    split
    · rename_i h1
      have h1 : q.length ≤ j := Nat.le_of_ble_eq_true h1
      rw [force_eq, force_eq, e1, e2]
      split
      · rename_i h2
        rw [count_eq _ _ (isGood_sound _ _ rfl h2)]
        unfold Fp
        rw [if_pos h1]
        exact le_rfl
      · exact Nat.zero_le _
    · exact Nat.zero_le _

theorem gap_of_check {D : ℕ} (hD : 0 < D) {L : Trie} {Rs : List ℕ} (hL : LowerValid D L)
    (hR : GapRows D Rs)
    (hRl : Rs.length = 45) {Ws : List ℕ} (hW : ∀ j ≤ 10, Ws.getD j 0 = W (Fin 4) j)
      {c S : List (Fin 4)} {K : Words} {fee : ℕ → ℕ}
    (h : loseOk D L Rs Ws (c.map Fin.val) (S.map Fin.val) K fee = true) (x : List (Fin 4)) {j : ℕ}
      (hj : S.length ≤ j) :
    F (x ++ (c ++ 0 :: S) ++ [0]) j * D + fee (min (j - S.length) 44) * W (Fin 4) (j - S.length) ≤
      F (S ++ [0]) j * D := by
  have e : c.map Fin.val ++ 0 :: S.map Fin.val = (c ++ 0 :: S).map Fin.val := by simp
  unfold loseOk at h
  rw [force_eq, force_eq, force_eq, e, ofLetters_eq, ofLetters_eq, List.length_map,
    List.length_map] at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h9⟩, h3⟩ := h
  have e1 : Nat.mul 4 (enc (c ++ 0 :: S)) = enc (c ++ 0 :: S ++ [0]) := (enc_snoc _ 0).symm
  have e2 : Nat.add c.length (Nat.add S.length 2) = (c ++ 0 :: S ++ [0]).length := by
    simp only [List.length_append, List.length_cons, List.length_nil]
    show c.length + (S.length + 2) = _
    ring
  rw [e1, e2] at h2
  obtain ⟨qs, rfl, k1, k2⟩ := losesOk_spec K h2
  have hd : qs.Nodup := k2.imp fun h => by rintro rfl; exact h (Or.inl (List.prefix_refl _))
  have hq : ∀ q ∈ qs, S.length ≤ q.length + 4 ∧ q.length ≤ S.length + 8 := by
    intro q hq
    have := List.all_eq_true.mp h1 _ (List.mem_map_of_mem (f := pack) hq)
    simp only [Bool.and_eq_true] at this
    exact ⟨Nat.le_of_ble_eq_true this.1, Nat.le_of_ble_eq_true this.2⟩
  rw [loseTerms_eq] at h3
  have h4 := feesOk_spec Rs 0 h3 (min (j - S.length) 44) (by omega)
  rw [Nat.zero_add] at h4
  have h5 := lose_sum hL hR hd hq hj
  have h6 := gap_words (x ++ c ++ [0]) (S ++ [0]) j qs.toFinset (fun q hq hg => by
      refine k1 q (List.mem_toFinset.mp hq) (Good.right (x := x) ?_)
      simpa using hg)
    (fun p hp q hq hpq => prefix_eq k2 p (List.mem_toFinset.mp hp) q (List.mem_toFinset.mp hq) hpq)
  rw [show x ++ c ++ [0] ++ (S ++ [0]) = x ++ (c ++ 0 :: S) ++ [0] by simp] at h6
  have h7 : D * fee (min (j - S.length) 44) * W (Fin 4) (j - S.length) ≤ D * D * ∑ q ∈ qs.toFinset,
    Fp (S ++ [0]) q j := by
    rcases Nat.lt_or_ge (j - S.length) 5 with h | h
    · have a1 := Nat.le_of_ble_eq_true (List.all_eq_true.mp h9 (j - S.length)
        (List.mem_range.mpr h))
      rw [hW _ (by omega), show Nat.add S.length (j - S.length) = j from Nat.add_sub_of_le hj] at a1
      have a2 := smallSum_le S j qs
      rw [← List.sum_toFinset _ hd] at a2
      rw [show min (j - S.length) 44 = j - S.length by omega, Nat.mul_assoc, Nat.mul_assoc]
      exact Nat.mul_le_mul_left D (a1.trans (Nat.mul_le_mul_left D a2))
    · rw [show Nat.ble 5 (min (j - S.length) 44) = true from Nat.ble_eq_true_of_le (by omega)] at h4
      exact (Nat.mul_le_mul_right (W (Fin 4) (j - S.length)) h4).trans h5
  have h8 := Nat.mul_le_mul_left (D*D) h6
  refine Nat.le_of_mul_le_mul_left ?_ hD
  calc _ = D * D * F (x ++ (c ++ 0 :: S) ++ [0]) j + D * fee (min (j - S.length) 44) *
           W (Fin 4) (j - S.length) := by ring
    _ ≤ D * D * F (x ++ (c ++ 0 :: S) ++ [0]) j + D * D * ∑ q ∈ qs.toFinset, Fp (S ++ [0]) q j :=
      Nat.add_le_add_left h7 _
    _ = D * D * (F (x ++ (c ++ 0 :: S) ++ [0]) j + ∑ q ∈ qs.toFinset, Fp (S ++ [0]) q j) := by ring
    _ ≤ _ := h8
    _ = _ := by ring

end LargeLists.Check
