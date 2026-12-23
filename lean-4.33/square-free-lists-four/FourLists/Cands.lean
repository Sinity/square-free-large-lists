module

public import FourLists.Packed

/-!
# The generated candidates contain every kill
-/

@[expose] public section

namespace LargeLists.Check

open LargeLists

/-! ## The candidates are complete -/

theorem wrap_sub {g a j n : ℕ} {rest : Words} : ∀ cs, ∀ y ∈ rest, y ∈ wrap g a j n cs rest
  | [], _, h => h
  | _ :: cs, y, h => List.mem_cons_of_mem _ (wrap_sub cs y h)

theorem mem_wrap {g a j n c : ℕ} {rest : Words} : ∀ cs, c ∈ cs →
    (n, shl (shl c a + g) j + c) ∈ wrap g a j n cs rest
  | [], h => by simp at h
  | _ :: cs, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem_wrap cs h)

theorem wraps_sub {M g a : ℕ} {rest : Words} : ∀ E j, ∀ y ∈ rest, y ∈ wraps M g a j E rest
  | [], _, _, h => h
  | cs :: E, j, y, h => by
    unfold wraps
    rw [force_eq]
    split
    · exact wrap_sub cs y (wraps_sub E _ y h)
    · exact h

theorem mem_wraps {M g a c : ℕ} {rest : Words} : ∀ (E : List (List ℕ)) (j i : ℕ)
    (cs : List ℕ), E[i]? = some cs → c ∈ cs → 2*(j+i) + a ≤ M →
      (2*(j+i)+a, shl (shl c a + g) (j+i) + c) ∈ wraps M g a j E rest
  | [], _, _, _, h, _, _ => by simp at h
  | cs' :: E, j, i, cs, h, hc, hM => by
    unfold wraps
    rw [force_eq, show Nat.ble (Nat.add (Nat.mul 2 j) a) M = true from
      Nat.ble_eq_true_of_le (show 2*j + a ≤ M by omega)]
    cases i with
    | zero =>
      obtain rfl : cs' = cs := by simpa using h
      exact mem_wrap _ hc
    | succ i =>
      apply wrap_sub
      have := mem_wraps (M := M) (g := g) (a := a) (rest := rest) E (j+1) i cs (by simpa using h) hc
        (by omega)
      rwa [show j+1+i = j+(i+1) by ring] at this

theorem form1_sub {M h : ℕ} {E : List (List ℕ)} {rest : Words} : ∀ a, ∀ y ∈ rest,
    y ∈ form1 M E h a rest
  | 0, _, hy => hy
  | a+1, y, hy => by
    unfold form1
    split
    · exact hy
    · rw [force_eq]; exact wraps_sub E _ y (form1_sub a y hy)

theorem mem_form1 {M h c j : ℕ} {E : List (List ℕ)} {rest : Words} {cs : List ℕ}
    (hj : E[j]? = some cs)
    (hc : c ∈ cs) {a : ℕ} (h2 : 2 ≤ a) (hM : 2*j + a ≤ M) : ∀ n, a ≤ n →
      (2*j+a, shl (shl c a + low h a) j + c) ∈ form1 M E h n rest
  | 0, h1 => by omega
  | n+1, h1 => by
    unfold form1
    split
    · rename_i h0
      have := Nat.eq_of_beq_eq_true h0
      omega
    · rw [force_eq]
      rcases Nat.eq_or_lt_of_le h1 with rfl | h1
      · have := mem_wraps (M := M) (g := low h (n+1)) (a := n+1) (rest := form1 M E h n rest) E 0 j
          cs hj hc
          (by omega)
        rwa [Nat.zero_add] at this
      · exact wraps_sub E _ _ (mem_form1 hj hc h2 hM n (by omega))

theorem run2_sub {M h n P : ℕ} {rest : Words} : ∀ e, ∀ y ∈ rest, y ∈ run2 M h n P e rest
  | 0, _, hy => hy
  | e+1, y, hy => by
    have : y ∈ run2 M h n P e rest := run2_sub e y hy
    unfold run2
    split
    · exact this
    · split
      · exact this
      · split
        · exact this
        · exact List.mem_cons_of_mem _ this

theorem mem_run2 {M h₀ n P : ℕ} {rest : Words} {e : ℕ} (h1 : 1 ≤ e) (h2 : P + e ≤ n)
    (h3 : low h₀ e = low (shr h₀ P) e) (h4 : P - e ≤ M) : ∀ k, e ≤ k →
      (P - e, low (shr h₀ e) (P-e)) ∈ run2 M h₀ n P k rest
  | 0, h => by omega
  | k+1, h => by
    rcases Nat.eq_or_lt_of_le h with rfl | h
    · unfold run2
      rw [show Nat.ble (Nat.add P (Nat.succ k)) n = true from Nat.ble_eq_true_of_le h2]
      rw [show Nat.beq (low h₀ (Nat.succ k)) (low (shr h₀ P) (Nat.succ k)) = true by
        rw [show low h₀ (Nat.succ k) = _ from h3]; exact Nat.beq_refl _]
      rw [show Nat.ble (Nat.sub P (Nat.succ k)) M = true from Nat.ble_eq_true_of_le h4]
      exact List.mem_cons_self
    · have := mem_run2 (rest := rest) h1 h2 h3 h4 k (by omega)
      unfold run2
      split
      · exact this
      · split
        · exact this
        · split
          · exact this
          · exact List.mem_cons_of_mem _ this

theorem mem_form2 {M h n P : ℕ} {rest : Words} {y : ℕ × ℕ} (hy : ∀ r, y ∈ run2 M h n P (P-1) r)
    (hP : 1 ≤ P) :
    ∀ k, P ≤ k → y ∈ form2 M h n k rest
  | 0, h => by omega
  | k+1, h => by
    unfold form2
    rcases Nat.eq_or_lt_of_le h with rfl | h
    · exact hy _
    · exact run2_sub _ _ (mem_form2 hy hP k (by omega))

/-- `E` contains all words that can follow the letter 0, by length. -/
def EOk (E : List (List ℕ)) : Prop :=
  ∀ j < E.length, ∀ c : List (Fin 4), c.length = j → Good ([0] ++ c) → ∃ cs, E[j]? = some cs ∧
    enc c ∈ cs

theorem cands_complete {E : List (List ℕ)} (hE : EOk E) {M : ℕ} (hM : M ≤ 2 * E.length + 1)
    {x p : List (Fin 4)} (hk : Kill (x ++ [0]) 0 p) (hp : p.length ≤ M) :
    (p.length, enc p) ∈ cands M E (enc (x ++ [0])) (x ++ [0]).length := by
  obtain ⟨h, hh⟩ : ∃ h, h = x ++ [(0 : Fin 4)] := ⟨_, rfl⟩
  have hkf := kill_form hk
  rw [← hh] at hkf ⊢
  unfold cands
  rcases hkf with ⟨c, a, h1, h2, h3, rfl⟩ | ⟨P, a, h1, h2, h3, h4, h5, rfl⟩
  · have l1 : (h.drop (h.length - a)).length = a := by rw [List.length_drop]; omega
    have l2 : (c ++ h.drop (h.length - a) ++ c).length = 2*c.length + a := by
      rw [List.length_append, List.length_append, l1]; ring
    rw [l2] at hp ⊢
    obtain ⟨cs, h4, h5⟩ := hE c.length (by omega) c rfl h3
    have := mem_form1 (M := M) (h := enc h) (rest := form2 M (enc h) h.length h.length []) h4 h5 h1
      hp h.length h2
    rw [enc_low, shl_eq, shl_eq] at this
    rw [enc_append, enc_append, l1]
    exact this
  · apply form1_sub
    have l1 : (h.drop (h.length - P)).length = P := by rw [List.length_drop]; omega
    have l2 : ((h.drop (h.length - P)).take (2*P-a)).length = P - (a-P) := by
      rw [List.length_take, l1]; omega
    rw [l2] at hp ⊢
    refine mem_form2 (P := P) (fun r => ?_) h1 h.length (by omega)
    have e : enc ((h.drop (h.length - P)).take (2*P-a)) = low (shr (enc h) (a-P)) (P-(a-P)) := by
      rw [enc_shr, enc_low, List.length_take, List.drop_take,
        show min (h.length - (a-P)) h.length - (P-(a-P)) = h.length - P by omega,
        show h.length - (a-P) - (h.length - P) = 2*P-a by omega]
    rw [e]
    apply mem_run2 (by omega) (by omega) _ hp _ (by omega)
    rw [enc_shr, enc_low, enc_low, ← h5, List.length_take, List.drop_take,
      show min (h.length - P) h.length - (a-P) = h.length - a by omega,
      show h.length - P - (h.length - a) = a-P by omega]

end LargeLists.Check
