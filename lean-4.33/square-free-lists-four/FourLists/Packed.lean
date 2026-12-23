module

public import FourLists.Check
public import FourLists.Complete
public import FourLists.Table

/-!
# Words as numbers, and the square test

A square reported by `sqIn` is one, so `noKill` excludes only words that are no kills.
-/

@[expose] public section

namespace LargeLists.Check

open LargeLists

/-! ## Words as numbers -/

theorem force_eq {α : Type} (x : ℕ) (f : ℕ → α) : force x f = f x := by cases x <;> rfl

theorem two_mul_pow (n : ℕ) : 2^(2*n) = 4^n := by rw [pow_mul]; norm_num

theorem shl_eq (x n : ℕ) : shl x n = x * 4^n := by
  show x <<< (2*n) = _; rw [Nat.shiftLeft_eq, two_mul_pow]

theorem shr_eq (x n : ℕ) : shr x n = x / 4^n := by
  show x >>> (2*n) = _; rw [Nat.shiftRight_eq_div_pow, two_mul_pow]

theorem low_eq (x n : ℕ) : low x n = x % 4^n := by
  show x % (1 <<< (2*n)) = _; rw [Nat.shiftLeft_eq, one_mul, two_mul_pow]

/-- The digits of a word, last letter first. -/
def code (w : List (Fin 4)) : List ℕ := (w.map Fin.val).reverse

def enc (w : List (Fin 4)) : ℕ := Nat.ofDigits 4 (code w)

theorem code_append (v w : List (Fin 4)) : code (v ++ w) = code w ++ code v := by simp [code]

theorem code_length (w : List (Fin 4)) : (code w).length = w.length := by simp [code]

theorem code_lt (w : List (Fin 4)) : ∀ x ∈ code w, x < 4 := by
  intro x hx
  unfold code at hx
  rw [List.mem_reverse, List.mem_map] at hx
  obtain ⟨a, _, rfl⟩ := hx
  exact a.isLt

theorem enc_append (v w : List (Fin 4)) : enc (v ++ w) = enc v * 4^w.length + enc w := by
  unfold enc
  rw [code_append, Nat.ofDigits_append, code_length]; ring

theorem code_drop (h : List (Fin 4)) (a : ℕ) : code (h.drop (h.length - a)) = (code h).take a := by
  unfold code
  rw [List.map_drop, List.take_reverse, List.length_map]

theorem code_take (h : List (Fin 4)) (a : ℕ) (ha : a ≤ h.length) :
    code (h.take a) = (code h).drop (h.length - a) := by
  unfold code
  rw [List.map_take, List.drop_reverse, List.length_map, Nat.sub_sub_self ha]

theorem enc_low (h : List (Fin 4)) (a : ℕ) : low (enc h) a = enc (h.drop (h.length - a)) := by
  rw [low_eq]; unfold enc
  rw [code_drop, Nat.ofDigits_mod_pow_eq_ofDigits_take a (by norm_num) _ (code_lt h)]

theorem enc_shr (h : List (Fin 4)) (a : ℕ) : shr (enc h) a = enc (h.take (h.length - a)) := by
  rw [shr_eq]; unfold enc
  rw [code_take _ _ (Nat.sub_le _ _), Nat.ofDigits_div_pow_eq_ofDigits_drop a (by norm_num) _
    (code_lt h)]
  rcases Nat.le_total a h.length with c | c
  · rw [Nat.sub_sub_self c]
  · rw [List.drop_of_length_le (by rw [code_length]; exact c),
      List.drop_of_length_le (by rw [code_length]; omega)]

theorem enc_digit (h : List (Fin 4)) (i : ℕ) : enc h / 4^i % 4 = (code h)[i]?.getD 0 := by
  unfold enc
  rw [Nat.ofDigits_div_pow_eq_ofDigits_drop i (by norm_num) _ (code_lt h)]
  have h1 := Nat.ofDigits_mod_pow_eq_ofDigits_take 1 (p := 4) (by norm_num) ((code h).drop i)
    (fun x hx => code_lt h x (List.mem_of_mem_drop hx))
  rw [pow_one] at h1
  rw [h1, ← List.head?_drop]
  cases (code h).drop i <;> simp

theorem code_inj {v w : List (Fin 4)} (h : code v = code w) : v = w :=
  List.map_injective_iff.mpr Fin.val_injective (List.reverse_injective h)

theorem good_reverse {w : List ℕ} (h : Good w.reverse) : Good w := by
  intro x u y hu hw
  apply h y.reverse u.reverse x.reverse (by simpa using hu)
  rw [hw]; simp

theorem good_code {w : List (Fin 4)} (h : Good w) : Good (code w) := by
  apply good_reverse
  unfold code
  rw [List.reverse_reverse]
  exact (good_map fun a _ b _ h => Fin.val_injective h).mpr h

/-! ## The square test -/

theorem mask_succ (m : ℕ) : mask (m+1) = 4 * mask m + 1 := by
  have h : ∀ m, mask m = (4^m - 1)/3 := fun m => by
    show (1 <<< (2*m) - 1)/3 = _; rw [Nat.shiftLeft_eq, one_mul, two_mul_pow]
  rw [h, h]
  have h1 : 4^m % 3 = 1 := by rw [Nat.pow_mod]; simp
  have h2 : 0 < 4^m := by positivity
  rw [pow_succ]; omega

theorem testBit_mask : ∀ m b, (mask m).testBit b = true → ∃ i, b = 2*i ∧ i < m
  | 0, b, h => by rw [show mask 0 = 0 from rfl, Nat.zero_testBit] at h; cases h
  | m+1, 0, _ => ⟨0, rfl, by omega⟩
  | m+1, 1, h => by
    rw [mask_succ, Nat.testBit_succ, Nat.testBit_zero] at h
    have := of_decide_eq_true h
    omega
  | m+1, b+2, h => by
    rw [mask_succ, Nat.testBit_succ, Nat.testBit_succ,
      show (4 * mask m + 1)/2/2 = mask m by omega] at h
    obtain ⟨i, rfl, hi⟩ := testBit_mask m b h
    exact ⟨i+1, by ring, by omega⟩

theorem agree_bit {x P m b : ℕ} (h : (agree x P (mask m)).testBit b = true) :
    ∃ i, b = 2*i ∧ i < m ∧ x / 4^i % 4 = x / 4^(i+P) % 4 := by
  unfold agree at h
  rw [force_eq] at h
  change (mask m ^^^ (mask m &&& ((x ^^^ shr x P) ||| ((x ^^^ shr x P) >>> 1)))).testBit b =
    true at h
  rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftRight, Nat.testBit_xor,
    Nat.testBit_xor] at h
  have h1 : (mask m).testBit b = true := by
    by_contra hc
    rw [Bool.not_eq_true] at hc
    rw [hc] at h; simp at h
  rw [h1] at h
  obtain ⟨i, rfl, hi⟩ := testBit_mask m b h1
  refine ⟨i, rfl, hi, ?_⟩
  have hs : ∀ j, (shr x P).testBit j = x.testBit (2*P+j) := fun j => by
    show (x >>> (2*P)).testBit j = _; rw [Nat.testBit_shiftRight]
  rw [hs, hs] at h
  have e : ∀ i j, (x / 4^i % 4).testBit j = (decide (j < 2) && x.testBit (2*i+j)) := fun i j => by
    rw [show x / 4^i % 4 = x / 2^(2*i) % 2^2 by rw [two_mul_pow]; norm_num, Nat.testBit_mod_two_pow,
      Nat.testBit_div_two_pow, Nat.add_comm]
  apply Nat.eq_of_testBit_eq
  intro j
  rw [e, e]
  rcases j with _ | _ | j
  · rw [show 2*(i+P)+0 = 2*P+2*i by ring]
    cases h2 : x.testBit (2*i) <;> cases h3 : x.testBit (2*P+2*i) <;> simp_all
  · rw [show 2*(i+P)+(0+1) = 2*P+(1+2*i) by ring, show 2*i+(0+1) = 1+2*i by ring]
    cases h2 : x.testBit (1+2*i) <;> cases h3 : x.testBit (2*P+(1+2*i)) <;> simp_all
  · simp

/-- The steps lead from runs of `k` to runs of `P`. -/
def Leads : ℕ → List ℕ → ℕ → Prop
  | k, [], P => k = P
  | k, d :: ds, P => d ≤ k ∧ Leads (k+d) ds P

theorem runs_spec {G : ℕ → Prop} {P : ℕ} : ∀ (ds : List ℕ) (k u : ℕ), Leads k ds P →
    (∀ b, u.testBit b = true → ∃ i, b = 2*i ∧ ∀ j < k, G (i+j)) → runs ds u ≠ 0 → ∃ i, ∀ j < P,
      G (i+j)
  | [], k, u, h1, h2, h3 => by
    obtain ⟨b, hb⟩ := Nat.exists_testBit_of_ne_zero h3
    obtain ⟨i, _, hi⟩ := h2 b hb
    cases h1
    exact ⟨i, hi⟩
  | d :: ds, k, u, ⟨h1, h1'⟩, h2, h3 => by
    unfold runs at h3
    rw [force_eq] at h3
    refine runs_spec ds (k+d) _ h1' ?_ h3
    intro b hb
    change (u &&& (u >>> (2*d))).testBit b = true at hb
    rw [Nat.testBit_and, Nat.testBit_shiftRight, Bool.and_eq_true] at hb
    obtain ⟨i, rfl, hi⟩ := h2 b hb.1
    obtain ⟨i', he, hi'⟩ := h2 _ hb.2
    refine ⟨i, rfl, fun j hj => ?_⟩
    rcases Nat.lt_or_ge j k with c | c
    · exact hi j c
    · have := hi' (j-d) (by omega)
      rwa [show i' + (j-d) = i+j by omega] at this

theorem steps_leads : ∀ s ∈ steps, 1 ≤ s.1 ∧ Leads 1 s.2 s.1 := by
  simp [steps, Leads]

theorem sqIn_spec {w : List (Fin 4)} : ∀ L : List (ℕ × List ℕ),
    (∀ s ∈ L, 1 ≤ s.1 ∧ Leads 1 s.2 s.1) →
    sqIn (enc w) w.length L = true → ¬ Good w
  | [], _, h => by simp [sqIn] at h
  | (P, ds) :: L, hL, h => by
    unfold sqIn at h
    split at h
    · cases h
    rename_i hP
    have hP : 2*P ≤ w.length := Nat.le_of_ble_eq_true hP
    split at h
    · exact sqIn_spec L (fun s hs => hL s (List.mem_cons_of_mem _ hs)) h
    rename_i hr
    rw [force_eq] at hr
    obtain ⟨h1, h2⟩ := hL _ List.mem_cons_self
    obtain ⟨i, hi⟩ := runs_spec (G := fun i => i < w.length - P ∧ enc w / 4^i % 4 =
      enc w / 4^(i+P) % 4)
      ds 1 _ h2 (fun b hb => by
        obtain ⟨i, e1, e2, e3⟩ := agree_bit hb
        exact ⟨i, e1, fun j hj => by obtain rfl : j = 0 := by omega
                                     exact ⟨e2, e3⟩⟩)
      (fun h0 => by
        rw [show agree (enc w) P (mask (w.length - P)) =
          agree (enc w) P (mask (Nat.sub w.length P)) from rfl] at h0
        rw [h0] at hr; cases hr)
    intro hg
    have h3 := (hi (P-1) (by simp only at h1; omega)).1
    simp only at h1
    apply (good_iff _).mp (good_code hg) i P
    refine ⟨h1, by rw [code_length]; omega, fun j hj => ?_⟩
    obtain ⟨h4, h5⟩ := hi j hj
    rw [enc_digit, enc_digit] at h5
    have l1 : i + j < (code w).length := by rw [code_length]; omega
    have l2 : i + j + P < (code w).length := by rw [code_length]; omega
    rw [show i + P + j = i + j +
      P by omega, List.getElem?_eq_getElem l1, List.getElem?_eq_getElem l2]
    rw [List.getElem?_eq_getElem l1, List.getElem?_eq_getElem l2] at h5
    simpa using h5

theorem sqIn_sound {w : List (Fin 4)} {x n : ℕ} (hx : x = enc w) (hn : n = w.length)
    (h : sqIn x n steps = true) : ¬ Good w := by
  subst hx hn
  exact sqIn_spec steps steps_leads h

theorem noKill_sound {h p : List (Fin 4)} (hk : noKill (enc h) h.length (enc p) p.length = true) :
    ¬ Kill h 0 p := by
  rintro ⟨h1, h2, _, h4⟩
  obtain ⟨p', a, rfl⟩ : ∃ p' a, p = p' ++ [a] :=
    ⟨p.dropLast, p.getLast h1, (List.dropLast_append_getLast h1).symm⟩
  rw [List.dropLast_concat] at h4
  unfold noKill at hk
  rw [force_eq] at hk
  split at hk
  · rename_i hs
    refine sqIn_sound ?_ ?_ hs h4
    · rw [enc_shr, enc_append, shl_eq]
      simp only [List.length_append, List.length_singleton, Nat.add_sub_cancel, List.take_left']
      rfl
    · simp only [List.length_append, List.length_singleton]; rfl
  · refine sqIn_sound (w := [0] ++ (p' ++ [a])) ?_ ?_ hk h2
    · rw [enc_append [0], show enc [0] = 0 from rfl, zero_mul, zero_add]
    · simp only [List.length_append, List.length_singleton]; omega

end LargeLists.Check
