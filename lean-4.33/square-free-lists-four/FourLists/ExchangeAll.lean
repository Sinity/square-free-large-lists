module

public import FourLists.GapData.ExchangeFee
public import FourLists.ExchangeStep
public import FourLists.LongPrefix
public import FourLists.Pairs
public import FourLists.Tables

/-!
# The exchange of an old letter and a new one

`exchange_all`: if `S` is square-free, `o` does not occur in `S` and `y ≠ o`, then `F (S y) j ≤ F (S
o) j` for every `j`. `exchange_many` is the stronger form for `j ≥ 10`, with the margins of the
table.
-/

public section

namespace LargeLists.Check

open LargeLists Finset
open scoped Classical

/-! ## Short lengths -/

theorem count_look {C : Trie} (hC : C.all (countNode C) 0 0 = true) (hne : C ≠ .nil)
    {w : List (Fin 4)} (hg : Good w)
    {j : ℕ} (hj : j ≤ 9) : F w j ≤ fld (look (lets w.length (enc w)) C [] 0) j := by
  have hp : C.pos := all_pos (fun x n => by
    unfold countNode; rw [show Nat.ble 1 (fld 0 0) = false from rfl]) C 0 0 hC
  have h4 := look_pos (code w) C [] 0 hp (Or.inr hne)
  rw [lets_enc _ _ le_rfl, List.take_of_length_le (by rw [code_length])]
  rcases look_sub h4 with h5 | ⟨t, h5, h6⟩
  · exact absurd h5 h4
  · rw [← h5]
    exact (h6.F_le j).trans (counts_sound hC hne j hj t (good_of_sub h6 hg) (by rw [h5]; exact h4))

theorem shortFee_spec {D : ℕ} {C L : Trie} {Ws : List ℕ} {fee : ℕ → ℕ}
    (hC : C.all (countNode C) 0 0 = true)
    (hne : C ≠ .nil) (hL : LowerValid D L) (hW : ∀ j ≤ 10, Ws.getD j 0 = W (Fin 4) j)
      {S : List (Fin 4)} {y : Fin 4}
    (hS : Good (S ++ [0])) (hSy : Good (S ++ [y])) : ∀ (m j : ℕ),
      shortFee D C L Ws fee (enc S) S.length y m j = true → ∀ i, j ≤ i → i < j + m → i ≤ 9 →
        F (S ++ [y]) i * D + fee (i - S.length) * W (Fin 4) (i - S.length) ≤ F (S ++ [0]) i * D
  | 0, _, _, i, h1, h2, _ => by omega
  | m+1, j, h, i, h1, h2, h3 => by
    have ey : Nat.add (Nat.mul 4 (enc S)) y = enc (S ++ [y]) := (enc_snoc S y).symm
    have e0 : Nat.mul 4 (enc S) = enc (S ++ [0]) := (enc_snoc S 0).symm
    have ly : Nat.succ S.length = (S ++ [y]).length := by simp
    have l0 : Nat.succ S.length = (S ++ [(0 : Fin 4)]).length := by simp
    have ih := fun h h1 => shortFee_spec (fee := fee) hC hne hL hW hS hSy m (j+1) h i h1 (by omega)
      h3
    unfold shortFee at h
    rw [force_eq] at h
    rcases Nat.eq_or_lt_of_le h1 with rfl | h1
    · have hf : Nat.mul (fee (Nat.sub j S.length)) (Ws.getD (Nat.sub j S.length) 0) =
          fee (j - S.length) * W (Fin 4) (j - S.length) := by rw [← hW _ (by omega)]; rfl
      rw [hf] at h
      split at h
      · rename_i h4
        have h4 := Nat.le_of_ble_eq_true h4
        rw [hW _ (by omega), ey] at h4
        have h5 := count_look hC hne hSy h3
        rw [← ly] at h5
        have h6 := hL (S ++ [0]) (by simp) j
        rw [← l0, ← e0] at h6
        refine le_trans (Nat.add_le_add_right ?_ _) (h4.trans h6)
        rw [Nat.mul_comm]
        exact Nat.mul_le_mul_left _ h5
      · split at h
        · rename_i h4
          have h4 := Nat.le_of_ble_eq_true h4
          rw [ey, e0] at h4
          have c1 : count j (enc (S ++ [y])) (Nat.succ S.length) =
            F (S ++ [y]) j := by rw [ly]; exact count_eq _ _ hSy
          have c2 : count j (enc (S ++ [0])) (Nat.succ S.length) =
            F (S ++ [0]) j := by rw [l0]; exact count_eq _ _ hS
          rw [c1, c2] at h4
          rw [Nat.mul_comm, Nat.mul_comm (F (S ++ [0]) j)]
          exact h4
        · cases h
    · split at h
      · exact ih h h1
      · split at h
        · exact ih h h1
        · cases h

theorem entriesOk_spec {D : ℕ} {T L : Trie} {E : List (List ℕ)} {Rs : List (ℕ × ℕ)} {top M : ℕ}
    {tail : ℕ → ℕ} :
    ∀ l : List Entry, entriesOk D T L E Rs top M tail l = true → ∀ e ∈ l,
      exchangeOk D T L E Rs top M e.2.1 e.1 e.2.2.1 (tail (lastPos e.2.2.1 e.1 e.2.1)) e.2.2.2.1
        e.2.2.2.2 = true
  | [], _, _, he => by simp at he
  | (n, s, y, K, gs) :: l, h, e, he => by
    unfold entriesOk at h
    rw [force_eq] at h
    split at h
    · rename_i h1
      rcases List.mem_cons.mp he with rfl | he
      · exact h1
      · exact entriesOk_spec l h e he
    · cases h

theorem lastPos_spec {B : List (Fin 4)} {y : Fin 4} : ∀ (R : List (Fin 4)), y ∉ R →
    lastPos y (B ++ y :: R).length (enc (B ++ y :: R)) = R.length := by
  intro R
  induction R using List.reverseRecOn with
  | nil =>
    intro _
    rw [enc_snoc, List.length_append]
    show lastPos y (B.length + 1) _ = 0
    unfold lastPos
    rw [show Nat.mod (4 * enc B + y.val) 4 = y.val by
      show (4 * enc B + y.val) % 4 = _; have := y.isLt; omega, Nat.beq_refl]
  | append_singleton R a ih =>
    intro hy
    have ha : a.val ≠ y.val := fun h => hy (by rw [Fin.ext h]; simp)
    have hR : y ∉ R := fun h => hy (List.mem_append_left _ h)
    have e : B ++ y :: (R ++ [a]) = (B ++ y :: R) ++ [a] := by simp
    rw [e, enc_snoc, List.length_append]
    show lastPos y ((B ++ y :: R).length + 1) _ = _
    unfold lastPos
    have := a.isLt
    rw [show Nat.mod (4 * enc (B ++ y :: R) + a.val) 4 = a.val by
        show (4 * enc (B ++ y :: R) + a.val) % 4 = _; omega,
      show Nat.beq a.val y.val = false by
        rw [← Bool.not_eq_true]; exact fun hc => ha (Nat.eq_of_beq_eq_true hc),
      show Nat.div (4 * enc (B ++ y :: R) + a.val) 4 = enc (B ++ y :: R) by
        show (4 * enc (B ++ y :: R) + a.val) / 4 = _; omega]
    simp only
    rw [ih hR]; simp

/-- Split a word at the last `y`. -/
theorem split_last {S : List (Fin 4)} {y : Fin 4} (h : y ∈ S) : ∃ B R, S = B ++ y :: R ∧ y ∉ R := by
  induction S with
  | nil => simp at h
  | cons a S ih =>
    by_cases hS : y ∈ S
    · obtain ⟨B, R, rfl, h2⟩ := ih hS
      exact ⟨a :: B, R, rfl, h2⟩
    · obtain rfl : y = a := (List.mem_cons.mp h).resolve_right hS
      exact ⟨[], S, rfl, hS⟩

namespace Data

theorem W_pow (k : ℕ) : ∀ i ≤ k, (W (Fin 4) (k-i) : ℝ) ≤ ((B:ℝ)/D)^i * W (Fin 4) k := by
  intro i
  induction i with
  | zero => simp
  | succ i ih =>
    intro hi
    have h1 := ((tables_sound (k-i)).1 (by omega)).2
    unfold RatioHi at h1
    rw [show k - (i+1) = k - i - 1 by omega]
    have h2 : (0:ℝ) ≤ (B:ℝ)/D := by positivity
    calc _ ≤ rat B D (k-i) * W (Fin 4) (k-i) := h1
      _ ≤ (B:ℝ)/D * W (Fin 4) (k-i) := mul_le_mul_of_nonneg_right (rat_le _) (Nat.cast_nonneg _)
      _ ≤ (B:ℝ)/D * (((B:ℝ)/D)^i * W (Fin 4) k) := mul_le_mul_of_nonneg_left (ih (by omega)) h2
      _ = _ := by ring

theorem upperValid : UpperValid D upper top :=
  upper_valid D_pos upper_shape shared.htop.1 shared.htop.2.1 shared.htop.2.2 shared.hroot fun k =>
    (tables_sound k).2.2

theorem lowerValid : LowerValid D lower := lower_valid D_pos lower_words fun k =>
    (tables_sound k).2.1

theorem rowsValid : RowsValid D ratiosGrow := by
  intro i n h0 h1 h2 h3 h
  have hr := fun j (hj : 1 ≤ j) (_ : j ≤ i) => (tables_sound j).1 hj
  have a1 := le_pr (β := Fin 4) (rat_nonneg B D) (fun j h h' => (hr j h h').2) (n := n) (k :=
    i) (by omega)
  have a2 := pr_le (β := Fin 4) (rat_nonneg A D) (fun j h h' => (hr j h h').1) (n := n) (k :=
    i) (by omega)
  have b1 := growData.hhi i n h0 h1 h2 h3 h
  have b2 := growData.hlo i n h0 h1 h2 h3 h
  have hW : (0:ℝ) ≤ W (Fin 4) i := Nat.cast_nonneg _
  have hD : (0:ℝ) ≤ D := Nat.cast_nonneg _
  have c1 := mul_le_mul_of_nonneg_right a1 hD
  have c2 := mul_le_mul_of_nonneg_right b1 hW
  have c3 := mul_le_mul_of_nonneg_right a2 hD
  have c4 := mul_le_mul_of_nonneg_right b2 hW
  constructor
  · have : (W (Fin 4) (i-n) : ℝ) * D ≤ fld (ratiosGrow[min i 26 - 10]).1 n *
      W (Fin 4) i := by linarith
    exact_mod_cast this
  · have : (fld (ratiosGrow[min i 26 - 10]).2 n : ℝ) * W (Fin 4) i ≤ W (Fin 4) (i-n) *
      D := by linarith
    exact_mod_cast this

theorem exchangeTail_ok {r : ℕ} (hr : r ≤ 8) : tailSum ((B:ℝ)/D) (r+2) 11 ≤
    (exchangeTail r : ℝ) / D := by
  have e : (B:ℝ)/D = 769/2000 := by norm_num [B, D]
  have eD : (D:ℝ) = 1000000000 := by norm_num [D]
  rw [e, eD]
  interval_cases r <;> norm_num [tailSum, sum_range_succ, exchangeTail]

/-- The table applied to a word with at most nine letters. -/
theorem exchange_entry {S : List (Fin 4)} (hl : S.length ≤ 9) (hS : Good S) (h0 : (0 : Fin 4) ∉ S)
    {y : Fin 4} (hy : y ∈ S)
    (hSy : Good (S ++ [y])) :
    ∃ seen gs, Seen S seen ∧
      (∃ y' K, (S.length, enc (S.map (nm seen)), y', K, gs) ∈ exchangeAll.flatten) ∧
      (∀ i, 10 ≤ i → F (S ++ [y]) i * D + gs.getD (min i 26 - 10) 0 * W (Fin 4) i ≤ F (S ++ [0]) i *
        D) ∧
      ∀ i, S.length ≤ i → i ≤ 9 → F (S ++ [y]) i * D +
        feeAt S.length (enc (S.map (nm seen))) (i - S.length) * W (Fin 4) (i - S.length) ≤
          F (S ++ [0]) i * D := by
  obtain ⟨seen, h1, K, gs, h2⟩ := pair_mem exchange_keys hl hS h0 hy hSy
  refine ⟨seen, gs, h1, ⟨_, K, h2⟩, ?_⟩
  -- pass to the renamed word
  set e := nm seen with he
  have hinj := nm_inj h1
  have he0 : e 0 = 0 := by rw [he]; unfold nm; rw [if_pos rfl]
  set S' := S.map e with hS'
  have hsub : ∀ z ∈ (0 :: S : List (Fin 4)), ∀ a ∈ S ++ [z], a ∈ 0 :: S := by
    intro z hz a ha
    rcases List.mem_append.mp ha with ha | ha
    · exact List.mem_cons_of_mem _ ha
    · rw [List.mem_singleton.mp ha]; exact hz
  have hF : ∀ z ∈ (0 :: S : List (Fin 4)), ∀ k, F (S' ++ [e z]) k = F (S ++ [z]) k := by
    intro z hz k
    have h3 := F_rename (s := S ++ [z]) (e := e) (e' := id)
      (fun a ha b hb => hinj a (hsub z hz a ha) b (hsub z hz b hb)) (fun a _ b _ h => h) k
    rwa [List.map_id, List.map_append, List.map_cons, List.map_nil] at h3
  have hyS : y ∈ (0 :: S : List (Fin 4)) := List.mem_cons_of_mem _ hy
  have hl' : S'.length = S.length := List.length_map _
  have hS1 : Good S' := (good_map fun a ha b hb =>
    hinj a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)).mpr hS
  have h01 : (0 : Fin 4) ∉ S' := by
    intro h
    obtain ⟨a, ha, h3⟩ := List.mem_map.mp h
    have := hinj a (List.mem_cons_of_mem _ ha) 0 List.mem_cons_self (h3.trans he0.symm)
    exact h0 (this ▸ ha)
  have hSy1 : Good (S' ++ [e y]) := by
    have := (good_map (w := S ++ [y]) (e := e) fun a ha b hb =>
      hinj a (hsub y hyS a ha) b (hsub y hyS b hb)).mpr hSy
    rwa [List.map_append, List.map_cons, List.map_nil] at this
  have f0 := hF 0 List.mem_cons_self
  rw [he0] at f0
  constructor
  · intro i hi
    obtain ⟨l, hl1, hl2⟩ := List.mem_flatten.mp h2
    have h3 := entriesOk_spec l (exchangeAll_ok l hl1) _ hl2
    simp only at h3
    rw [← hl'] at h3
    obtain ⟨B', R, h4, h5⟩ := split_last (List.mem_map_of_mem (f := e) hy)
    rw [← hF y hyS, ← f0]
    change S' = _ at h4
    rw [h4] at h3 hS1 h01 hSy1 ⊢
    rw [lastPos_spec R h5] at h3
    have hR : R.length ≤ 8 := by
      have := congrArg List.length h4
      rw [hl', List.length_append, List.length_cons] at this; omega
    refine exchange_of_check D_pos upperValid lowerValid
      (eok_of_levels after0Long_ok lengths_ok.2.2.2.2.2.2.2.1) rowsValid lengths_ok.2.2.1
        (by norm_num)
      (by rw [lengths_ok.2.2.2.2.2.1]; norm_num) hS1 h01 h5 hSy1 h3 hi ?_
    have hD : (0:ℝ) < D := by exact_mod_cast D_pos
    have h6 := pairs_W (β := Fin 4) (x := (B:ℝ)/D) (by norm_num [B, D]) (by norm_num [B, D])
      (W_pow i) (R.length+2)
      ((B' ++ e y :: R).length+1) 11
    have h7 := h6.trans (mul_le_mul_of_nonneg_right (exchangeTail_ok hR) (Nat.cast_nonneg _))
    rw [div_mul_eq_mul_div, le_div_iff₀ hD] at h7
    exact_mod_cast h7
  · intro i h3 h4
    have h5 := List.all_eq_true.mp exchange_short _ h2
    unfold shortEntry at h5
    simp only at h5
    rw [← hl'] at h5 ⊢
    have h6 : Good (S' ++ [0]) := good_snoc_new hS1 h01
    rw [← hF y hyS, ← f0]
    refine shortFee_spec counts_ok counts_ne lowerValid firstW_eq h6 hSy1 _ _ h5 i ?_ ?_ h4
    · omega
    · show i < S'.length + (10 - S'.length); omega

/-- Nine letters without a square and without 0 use all other letters. -/
theorem mem_of_nine {V : List (Fin 4)} (hl : V.length = 9) (hV : Good V) (h0 : (0 : Fin 4) ∉ V)
    {y : Fin 4}
    (hy : y ≠ 0) : y ∈ V := by
  have h9 : HasWords 9 _ :=
    hasWords_succ (hasWords_succ (hasWords_succ (hasWords_succ (hasWords_succ (hasWords_succ
    (hasWords_succ (hasWords_succ hasWords_one)))))))
  obtain ⟨seen, h1, h2⟩ := h9 V hl hV h0
  have h3 : seen.length + 1 = 4 := nine_letters _ h2
  have h4 : (0 :: seen).Nodup := List.nodup_cons.mpr ⟨h1.zero, h1.nodup⟩
  have h5 : (0 :: seen).toFinset = univ := by
    apply eq_univ_of_card
    rw [List.toFinset_card_of_nodup h4, Fintype.card_fin, List.length_cons, h3]
  have h6 : y ∈ (0 :: seen).toFinset := h5 ▸ mem_univ y
  exact (h1.mem y).mp ((List.mem_cons.mp (List.mem_toFinset.mp h6)).resolve_left hy)

end Data

/-- A letter that does not occur in `S` is as good as any other such letter. -/
theorem F_new {S : List (Fin 4)} {o y : Fin 4} (ho : o ∉ S) (hy : y ∉ S) (k : ℕ) : F (S ++ [y]) k =
    F (S ++ [o]) k := by
  have e : (S ++ [o]).map (Equiv.swap y o) = S ++ [y] := by
    rw [List.map_append]
    congr 1
    · conv_rhs => rw [← List.map_id S]
      apply List.map_congr_left
      intro a ha
      exact Equiv.swap_apply_of_ne_of_ne (by rintro rfl; exact hy ha) (by rintro rfl; exact ho ha)
    · simp
  rw [← e, F_perm]

/-- With at most nine letters to come. -/
theorem exchange_few {S : List (Fin 4)} (hS : Good S) (h0 : (0 : Fin 4) ∉ S) (y : Fin 4) {j : ℕ}
    (hj : j ≤ 9) :
    F (S ++ [y]) j ≤ F (S ++ [0]) j := by
  have short : ∀ V : List (Fin 4), V.length ≤ 8 → V.length < j → Good V → 0 ∉ V → y ∈ V →
      F (V ++ [y]) j ≤ F (V ++ [0]) j := by
    intro V h1 h2 hV h0 hy
    by_cases hg : Good (V ++ [y])
    · obtain ⟨_, _, _, _, _, h3⟩ := Data.exchange_entry (by omega) hV h0 hy hg
      exact Nat.le_of_mul_le_mul_right ((Nat.le_add_right _ _).trans (h3 j h2.le hj)) Data.D_pos
    · rw [F_bad hg]; exact Nat.zero_le _
  by_cases hy : y ∈ S
  swap
  · exact (F_new h0 hy j).le
  rcases Nat.lt_or_ge S.length j with h | h
  · exact short S (by omega) h hS h0 hy
  · have e : S.take (S.length - (j-1)) ++ S.drop (S.length - (j-1)) = S := List.take_append_drop _ _
    have hl : (S.drop (S.length - (j-1))).length = j-1 := by rw [List.length_drop]; omega
    rw [← e] at hS h0 ⊢
    refine exchange_window hS h0 (by omega) fun hyV => ?_
    have := List.length_pos_of_mem hyV
    exact short _ (by omega) (by omega) hS.right (fun h => h0 (List.mem_append_right _ h)) hyV

/-- With at least ten letters to come there is a margin. -/
theorem exchange_many {S : List (Fin 4)} (hS : Good S) (h0 : (0 : Fin 4) ∉ S) {y : Fin 4}
    (hy : y ∈ S) {j : ℕ}
    (hj : 10 ≤ j) : (F (S ++ [y]) j : ℝ) + 39/10000 * W (Fin 4) j ≤ F (S ++ [0]) j ∨
      ¬ Good (S ++ [y]) := by
  by_cases hg : Good (S ++ [y])
  swap
  · exact Or.inr hg
  left
  have hD : (0:ℝ) < Data.D := by exact_mod_cast Data.D_pos
  have eD : (Data.D:ℝ) = 1000000000 := by norm_num [Data.D]
  have hW : (0:ℝ) ≤ W (Fin 4) j := Nat.cast_nonneg _
  have short : ∀ V : List (Fin 4), V.length ≤ 9 → Good V → 0 ∉ V → y ∈ V → Good (V ++ [y]) →
      (F (V ++ [y]) j : ℝ) + 4/1000 * W (Fin 4) j ≤ F (V ++ [0]) j := by
    intro V h1 hV h0 hy hg
    obtain ⟨_, gs, _, ⟨_, _, h2⟩, h3, _⟩ := Data.exchange_entry h1 hV h0 hy hg
    have h4 := Data.exchange_margins _ h2 (min j 26 - 10) (by omega)
    simp only at h4
    have h5 := h3 j hj
    have h6 := (Nat.add_le_add_left (Nat.mul_le_mul_right (W (Fin 4) j) h4) _).trans h5
    have h7 : (F (V ++ [y]) j : ℝ) * Data.D + 4000000 * W (Fin 4) j ≤ F (V ++ [0]) j *
      Data.D := by exact_mod_cast h6
    rw [eD] at h7
    linarith
  rcases Nat.lt_or_ge 9 S.length with h | h
  · have e : S.take (S.length - 9) ++ S.drop (S.length - 9) = S := List.take_append_drop _ _
    have hl : (S.drop (S.length - 9)).length = 9 := by rw [List.length_drop]; omega
    have hy0 : y ≠ 0 := by rintro rfl; exact h0 hy
    rw [← e] at hS h0 hg ⊢
    have hV0 : (0 : Fin 4) ∉ S.drop (S.length - 9) := fun h => h0 (List.mem_append_right _ h)
    have h1 := short _ hl.le hS.right hV0 (Data.mem_of_nine hl hS.right hV0 hy0) (by
      rw [List.append_assoc] at hg; exact hg.right)
    have h2 := exchange_long (ξ := (Data.B:ℝ)/Data.D) (by norm_num [Data.B, Data.D])
      (by norm_num [Data.B, Data.D])
      hS h0 (Data.W_pow j) h1
    rw [hl] at h2
    have h3 : tailSum ((Data.B:ℝ)/Data.D) (9+2) 0 ≤ 1/10000 := by
      rw [show (Data.B:ℝ)/Data.D = 769/2000 by norm_num [Data.B, Data.D]]
      norm_num [tailSum, sum_range_succ]
    have h4 := mul_le_mul_of_nonneg_right h3 hW
    rw [sub_mul] at h2
    linarith
  · have := short S h hS h0 hy hg
    linarith

/-- **Exchange.** A new letter is at least as good as an old one, for every length. -/
theorem exchange_all {S : List (Fin 4)} (hS : Good S) {o : Fin 4} (ho : o ∉ S) (y : Fin 4) (j : ℕ) :
    F (S ++ [y]) j ≤ F (S ++ [o]) j := by
  have key : ∀ (S : List (Fin 4)), Good S → (0 : Fin 4) ∉ S → ∀ y, F (S ++ [y]) j ≤
    F (S ++ [0]) j := by
    intro S hS h0 y
    rcases Nat.lt_or_ge j 10 with h | h
    · exact exchange_few hS h0 y (by omega)
    · by_cases hy : y ∈ S
      · rcases exchange_many hS h0 hy h with h1 | h1
        · have h2 : (0:ℝ) ≤ 39/10000 * W (Fin 4) j := by positivity
          exact_mod_cast (le_add_of_nonneg_right h2).trans h1
        · rw [F_bad h1]; exact Nat.zero_le _
      · exact (F_new h0 hy j).le
  -- rename `o` to 0
  let π := Equiv.swap o (0 : Fin 4)
  have h1 : Good (S.map π) := (good_map fun a _ b _ h => π.injective h).mpr hS
  have h2 : (0 : Fin 4) ∉ S.map π := by
    intro h
    obtain ⟨a, ha, h3⟩ := List.mem_map.mp h
    have : a = o := π.injective (h3.trans (Equiv.swap_apply_left o 0).symm)
    exact ho (this ▸ ha)
  have h3 := key _ h1 h2 (π y)
  have e1 : S.map π ++ [π y] = (S ++ [y]).map π := by simp
  have e2 : S.map π ++ [(0 : Fin 4)] = (S ++ [o]).map π := by simp [π]
  rwa [e1, e2, F_perm, F_perm] at h3

end LargeLists.Check
