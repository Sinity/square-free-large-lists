module

public import FourLists.Known

/-!
# Long words `S`

Lower bounds for the numbers of continuations of `S o c` for the words `c` that serve as gaps when
`S` has at least ten letters. Only the last letters of `S o c` enter; `F_known` bounds the rest.
-/

public section

namespace LargeLists

open Finset
open scoped Classical

variable {β : Type} [Fintype β] [Inhabited β]

omit [Fintype β] [Inhabited β] in
/-- A letter that occurs once is in no square. -/
theorem sq_single {w : List β} {L st p : ℕ} {o : β} (hw : w[L]? = some o)
    (h1 : ∀ i, i ≠ L → i < st + 2*p → w[i]? ≠ some o)
    (hs : Sq w st p) : st + 2*p ≤ L ∨ L < st := by
  by_contra hc
  push Not at hc
  obtain ⟨h2, _, h3⟩ := hs
  rcases Nat.lt_or_ge L (st+p) with c | c
  · have := h3 (L-st) (by omega)
    rw [show st + (L-st) = L by omega, hw] at this
    exact h1 _ (by omega) (by omega) this.symm
  · have := h3 (L-st-p) (by omega)
    rw [show st + p + (L-st-p) = L by omega, hw] at this
    exact h1 _ (by omega) (by omega) this

omit [Fintype β] [Inhabited β] in
theorem get_new {S : List β} {o : β} (ho : o ∉ S) (i : ℕ) : S[i]? ≠ some o := fun h =>
    ho (List.mem_of_getElem? h)

/-- `S` has at least ten letters, `S y` is square-free and `o` is new. The letters `S o S y o` end
in `V o`. -/
theorem F_long_one {S x V : List β} {y o : β} (ho : o ∉ S) (hyo : y ≠ o) (hSy : Good (S ++ [y]))
    (hS : 10 ≤ S.length)
    (hV : S ++ [o] ++ S ++ [y] = x ++ V) (k : ℕ) :
    F (V ++ [o]) k ≤ F (S ++ [o] ++ S ++ [y] ++ [o]) k +
      ∑ y ∈ pairs (V.length+2) (2*S.length+3) 0 k, W β (k - (y.1 + y.2)) +
        (if 11 ≤ k then W β (k-11) else 0) := by
  have hlen : (x ++ V).length = 2*S.length+2 := by
    rw [← hV]; simp only [List.length_append, List.length_singleton]; ring
  have := F_known (x := x) (V := V) (l := o) k {(S.length+2, 11)} ∅ (by
    intro v hv _ st p hsq h1 h2
    left
    rw [← hV] at hsq h2
    have hw : S ++ [o] ++ S ++ [y] ++ [o] ++ v = S ++ (o :: ((S ++ [y]) ++ (o :: v))) := by simp
    have hl : (S ++ [y]).length = S.length + 1 := by simp
    have hoy : o ∉ S ++ [y] := by simp [ho, hyo.symm]
    set L := S.length with hL
    set w := S ++ [o] ++ S ++ [y] ++ [o] ++ v with hwd
    have h2 : st + p < 2*L+3 := by
      have : (S ++ [o] ++ S ++ [y] ++ [o]).length = 2*L+3 := by
        simp only [List.length_append, List.length_singleton]; omega
      omega
    -- the letters of `w`
    have g0 : ∀ i < L, w[i]? = S[i]? := fun i hi => by rw [hw, List.getElem?_append_left hi]
    have g1 : w[L]? = some o := by rw [hw, List.getElem?_append_right le_rfl]; simp
    have g2 : ∀ i ≤ L, w[L+1+i]? = (S ++ [y])[i]? := fun i hi => by
      rw [hw, List.getElem?_append_right (by omega), show L+1+i - S.length =
        i+1 by omega, List.getElem?_cons_succ,
        List.getElem?_append_left (by omega)]
    have g3 : w[2*L+2]? = some o := by
      rw [hw, List.getElem?_append_right (by omega), show 2*L+2 - S.length =
        (L+1)+1 by omega, List.getElem?_cons_succ,
        List.getElem?_append_right (by omega), hl]
      simp
    have n0 : ∀ i, i ≠ L → i < 2*L+2 → w[i]? ≠ some o := by
      intro i h3 h4
      rcases Nat.lt_or_ge i L with c | c
      · rw [g0 i c]; exact get_new ho i
      · obtain ⟨i, rfl⟩ : ∃ i', i = L+1+i' := ⟨i-(L+1), by omega⟩
        rw [g2 i (by omega)]; exact get_new hoy i
    have hp := hsq.1
    have h3 := hsq.2.2
    rcases Nat.lt_or_ge (2*L+2) (st+2*p) with c | c
    · -- the last `o` lies in the second half
      have e1 := h3 (2*L+2-st-p) (by omega)
      rw [show st + p + (2*L+2-st-p) =
        2*L+2 by omega, g3, show st + (2*L+2-st-p) = 2*L+2-p by omega] at e1
      have e2 : 2*L+2-p = L := by
        by_contra hc
        exact n0 _ hc (by omega) e1
      have e3 : st = L := by
        by_contra hc
        have e4 := h3 (2*L+1-st-p) (by omega)
        rw [show st + p + (2*L+1-st-p) =
          L+1+L by omega, show st + (2*L+1-st-p) = L-1 by omega, g0 _ (by omega),
          g2 L le_rfl] at e4
        apply (good_iff _).mp hSy (L-1) 1
        refine ⟨by omega, by omega, fun i hi => ?_⟩
        obtain rfl : i = 0 := by omega
        rw [show L-1+1+0 = L by omega, Nat.add_zero, List.getElem?_append_left (by omega)]
        exact e4
      have e5 : (x ++ V ++ [o]).length = 2*L+3 := by rw [List.length_append, hlen]; simp
      exact ⟨11, by rw [mem_singleton]; ext <;> simp only; omega, by omega⟩
    · -- otherwise the square lies in `S` or in `S y`
      exfalso
      rcases sq_single g1 (fun i h4 h5 => n0 i h4 (by omega)) hsq with d | d
      · apply (good_iff _).mp hSy st p
        refine ⟨hp, by omega, fun i hi => ?_⟩
        rw [List.getElem?_append_left (by omega), List.getElem?_append_left (by omega),
          ← g0 _ (by omega), ← g0 _ (by omega)]
        exact h3 i hi
      · apply (good_iff _).mp hSy (st-(L+1)) p
        refine ⟨hp, by omega, fun i hi => ?_⟩
        have := h3 i hi
        rw [show st + i = L+1+(st-(L+1)+i) by omega, show st + p + i = L+1+(st-(L+1)+p+i) by omega,
          g2 _ (by omega), g2 _ (by omega)] at this
        exact this)
  rw [← hV] at this
  refine this.trans (le_of_eq ?_)
  rw [sum_empty, add_zero, hV, hlen, ← hV]
  congr 1
  rw [filter_singleton]
  split
  · rw [sum_singleton]
  · rw [sum_empty]

omit [Fintype β] [Inhabited β] in
/-- A letter of a block. -/
theorem get_mid (a b c : List β) {i : ℕ} (hi : i < b.length) : (a ++ b ++ c)[a.length + i]? =
    b[i]? := by
  rw [List.append_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
    List.getElem?_append_left hi]

omit [Fintype β] [Inhabited β] in
/-- A square inside a block. -/
theorem sq_block {w b : List β} {off st p : ℕ} (hb : ∀ i < b.length, w[off + i]? = b[i]?)
    (hs : Sq w st p) (h1 : off ≤ st)
    (h2 : st + 2*p ≤ off + b.length) : ¬ Good b := by
  intro hg
  apply (good_iff _).mp hg (st-off) p
  refine ⟨hs.1, by omega, fun i hi => ?_⟩
  have := hs.2.2 i hi
  rwa [show st + i = off + (st-off+i) by omega, show st + p + i = off + (st-off+p+i) by omega,
    hb _ (by omega), hb _ (by omega)] at this

/-- `S = C Z` has at least eleven letters and `Z` at most three. The word `S o C o` ends in `V o`,
`V` with eight letters. -/
theorem F_long_repeat {C Z x V : List β} {o : β} (ho : o ∉ C ++ Z) (hS : Good (C ++ Z))
    (hL : 11 ≤ (C ++ Z).length)
    (hZ : 1 ≤ Z.length) (hZ3 : Z.length ≤ 3) (hV : C ++ Z ++ [o] ++ C = x ++ V) (k : ℕ) :
    F (V ++ [o]) k ≤ F (C ++ Z ++ [o] ++ C ++ [o]) k +
      ∑ y ∈ pairs (V.length+2) ((C ++ Z).length + C.length + 2) 0 k, W β (k - (y.1 + y.2)) +
      (if 6 ≤ k then W β (k-6) else 0) := by
  have hlen : (x ++ V).length = (C ++ Z).length + C.length + 1 := by
    rw [← hV]; simp only [List.length_append, List.length_singleton]; ring
  have := F_known (x := x) (V := V) (l := o) k {(C.length+1, 6)} ∅ (by
    intro v hv _ st p hsq h1 h2
    left
    rw [← hV] at hsq h2
    have hCZ : (C ++ Z).length = C.length + Z.length := List.length_append
    set m := C.length with hm
    set z := Z.length with hz
    set w := C ++ Z ++ [o] ++ C ++ [o] ++ v with hwd
    have h2 : st + p < 2*m + z + 2 := by
      have : (C ++ Z ++ [o] ++ C ++ [o]).length = 2*m + z + 2 := by
        simp only [List.length_append, List.length_singleton]; omega
      omega
    have g0 : ∀ i < (C ++ Z).length, w[0+i]? = (C ++ Z)[i]? := fun i hi => by
      have := get_mid [] (C ++ Z) ([o] ++ C ++ [o] ++ v) hi
      simpa [hwd] using this
    have g1 : w[m+z]? = some o := by
      have := get_mid (C ++ Z) [o] (C ++ [o] ++ v) (i := 0) (by simp)
      rw [hCZ] at this
      simpa [hwd] using this
    have g2 : ∀ i < C.length, w[m+z+1+i]? = C[i]? := fun i hi => by
      have := get_mid (C ++ Z ++ [o]) C ([o] ++ v) hi
      rw [List.length_append, hCZ] at this
      simpa [hwd] using this
    have g3 : w[2*m+z+1]? = some o := by
      have := get_mid (C ++ Z ++ [o] ++ C) [o] v (i := 0) (by simp)
      rw [show (C ++ Z ++ [o] ++ C).length + 0 = 2*m+z+1 by
        simp only [List.length_append, List.length_singleton]; omega] at this
      simpa [hwd] using this
    have hoC : o ∉ C := fun h => ho (List.mem_append_left _ h)
    have n0 : ∀ i, i ≠ m+z → i < 2*m+z+1 → w[i]? ≠ some o := by
      intro i h3 h4
      rcases Nat.lt_or_ge i (m+z) with c | c
      · have := g0 i (by omega)
        rw [Nat.zero_add] at this
        rw [this]; exact get_new ho i
      · obtain ⟨i, rfl⟩ : ∃ i', i = m+z+1+i' := ⟨i-(m+z+1), by omega⟩
        rw [g2 i (by omega)]; exact get_new hoC i
    have hp := hsq.1
    have h3 := hsq.2.2
    rcases Nat.lt_or_ge (2*m+z+1) (st+2*p) with c | c
    · have e1 := h3 (2*m+z+1-st-p) (by omega)
      rw [show st + p + (2*m+z+1-st-p) =
        2*m+z+1 by omega, g3, show st + (2*m+z+1-st-p) = 2*m+z+1-p by omega] at e1
      have e2 : 2*m+z+1-p = m+z := by
        by_contra hc
        exact n0 _ hc (by omega) e1
      have e3 : 2*m+z+1-st-p < z := by
        by_contra hc
        -- `Z` would also be the end of `C`
        apply (good_iff _).mp hS (m-z) z
        refine ⟨hZ, by omega, fun i hi => ?_⟩
        have e4 := h3 (m+z-st-z+i) (by omega)
        rw [show st + (m+z-st-z+i) = 0+(m-z+z+i) by omega, g0 _ (by omega),
          show st + p + (m+z-st-z+i) = m+z+1+(m-z+i) by omega, g2 _ (by omega)] at e4
        rw [e4, List.getElem?_append_left (by omega)]
      have e5 : (x ++ V ++ [o]).length =
        2*m+z+2 := by rw [List.length_append, hlen, hCZ]; simp; omega
      exact ⟨6, by rw [mem_singleton]; ext <;> simp only; omega, by omega⟩
    · exfalso
      rcases sq_single g1 (fun i h4 h5 => n0 i h4 (by omega)) hsq with d | d
      · exact sq_block g0 hsq (Nat.zero_le _) (by omega) hS
      · exact sq_block g2 hsq (by omega) (by omega) hS.left)
  rw [← hV] at this
  refine this.trans (le_of_eq ?_)
  rw [sum_empty, add_zero, hV, hlen, ← hV]
  congr 1
  rw [filter_singleton]
  split
  · rw [sum_singleton]
  · rw [sum_empty]

/-- The word `S o E o S o E` ends in `V l`, where `V` holds nine letters of `S`, the letter `o` and
`E` without its last letter `l`. The continuations that begin with `o` are given up. -/
theorem F_long_dead {S E E' x V : List β} {o l : β} (hE : E = E' ++ [l]) (ho : o ∉ S) (hoE : o ∉ E)
    (hS : Good S)
    (hgE : Good E) (hL : 11 ≤ S.length) (hE3 : E.length ≤ 3) (h0 : E[0]? ≠ S[0]?) (hsuf : ¬ E <:+ S)
    (hV : S ++ [o] ++ E ++ [o] ++ S ++ [o] ++ E' = x ++ V) (hVl : V.length = 9 + E.length) (k : ℕ) :
    F (V ++ [l]) k ≤ F (S ++ [o] ++ E ++ [o] ++ S ++ [o] ++ E) k +
      ∑ y ∈ pairs (V.length+2) (2*S.length+2*E.length+3) 0 k, W β (k - (y.1 + y.2)) +
      ∑ y ∈ ((Icc 11 (2*S.length+2*E.length+3)).image fun P => (P, P - E.length)).filter (fun y =>
        y.2 ≤ k),
        W β (k - y.2) + Fp [l] [o] k := by
  have hh : S ++ [o] ++ E ++ [o] ++ S ++ [o] ++ E = x ++ V ++ [l] := by
    rw [← hV]; conv_lhs => rw [hE]
    conv_rhs => rw [hE]
    simp
  have hlen : (x ++ V).length + 1 = 2*S.length+2*E.length+3 := by
    have := congrArg List.length hh
    simp only [List.length_append, List.length_singleton] at this ⊢
    omega
  have := F_known (x := x) (V := V) (l := l) k
    ((Icc 11 (2*S.length+2*E.length+3)).image fun P => (P, P - E.length)) {[o]} (by
    intro v hv _ st p hsq h1 h2
    have hxV : (x ++ V ++ [l]).length =
      2*S.length+2*E.length+3 := by rw [List.length_append]; simpa using hlen
    rw [hxV] at h2 ⊢
    have hx : x.length = 2*S.length + E.length - 7 := by rw [List.length_append, hVl] at hlen; omega
    rw [hx] at h1
    rw [← hh] at hsq
    have he1 : 1 ≤ E.length := by rw [hE]; simp
    set L := S.length with hLd
    set e := E.length with hed
    set w := S ++ [o] ++ E ++ [o] ++ S ++ [o] ++ E ++ v with hwd
    have hwl : w.length = 2*L+2*e+3 + k := by
      simp only [hwd, List.length_append, List.length_singleton, hv]; omega
    -- the blocks
    have g0 : ∀ i < S.length, w[0+i]? = S[i]? := fun i hi => by
      have := get_mid [] S ([o] ++ E ++ [o] ++ S ++ [o] ++ E ++ v) hi
      simpa [hwd] using this
    have g1 : w[L]? = some o := by
      have h := get_mid S [o] (E ++ [o] ++ S ++ [o] ++ E ++ v) (i := 0) (by simp)
      have e1 : w = S ++ [o] ++ (E ++ [o] ++ S ++ [o] ++ E ++ v) := by simp [hwd]
      rw [e1]; exact h
    have g2 : ∀ i < E.length, w[L+1+i]? = E[i]? := fun i hi => by
      have := get_mid (S ++ [o]) E ([o] ++ S ++ [o] ++ E ++ v) hi
      rw [List.length_append] at this
      simpa [hwd] using this
    have g3 : w[L+1+e]? = some o := by
      have := get_mid (S ++ [o] ++ E) [o] (S ++ [o] ++ E ++ v) (i := 0) (by simp)
      rw [show (S ++ [o] ++ E).length + 0 =
        L+1+e by simp only [List.length_append, List.length_singleton]; omega] at this
      simpa [hwd] using this
    have g4 : ∀ i < S.length, w[L+e+2+i]? = S[i]? := fun i hi => by
      have := get_mid (S ++ [o] ++ E ++ [o]) S ([o] ++ E ++ v) hi
      rw [show (S ++ [o] ++ E ++ [o]).length = L+e+2 by
        simp only [List.length_append, List.length_singleton]; omega] at this
      simpa [hwd] using this
    have g5 : w[2*L+e+2]? = some o := by
      have := get_mid (S ++ [o] ++ E ++ [o] ++ S) [o] (E ++ v) (i := 0) (by simp)
      rw [show (S ++ [o] ++ E ++ [o] ++ S).length + 0 = 2*L+e+2 by
        simp only [List.length_append, List.length_singleton]; omega] at this
      simpa [hwd] using this
    have g6 : ∀ i < E.length, w[2*L+e+3+i]? = E[i]? := fun i hi => by
      have := get_mid (S ++ [o] ++ E ++ [o] ++ S ++ [o]) E v hi
      rw [show (S ++ [o] ++ E ++ [o] ++ S ++ [o]).length = 2*L+e+3 by
        simp only [List.length_append, List.length_singleton]; omega] at this
      simpa [hwd] using this
    have n0 : ∀ i, i ≠ L → i ≠ L+1+e → i < 2*L+e+2 → w[i]? ≠ some o := by
      intro i c1 c2 c3
      rcases Nat.lt_or_ge i L with c | c
      · have := g0 i c
        rw [Nat.zero_add] at this
        rw [this]; exact get_new ho i
      · rcases Nat.lt_or_ge i (L+1+e) with d | d
        · obtain ⟨i, rfl⟩ : ∃ i', i = L+1+i' := ⟨i-(L+1), by omega⟩
          rw [g2 i (by omega)]; exact get_new hoE i
        · obtain ⟨i, rfl⟩ : ∃ i', i = L+e+2+i' := ⟨i-(L+e+2), by omega⟩
          rw [g4 i (by omega)]; exact get_new ho i
    have hp := hsq.1
    have hen := hsq.2.1
    rw [hwl] at hen
    -- letters at distance `p`
    have h3 : ∀ i, st ≤ i → i < st + p → w[i]? = w[i+p]? := fun i c1 c2 => by
      have := hsq.2.2 (i-st) (by omega)
      rwa [show st + (i-st) = i by omega, show st + p + (i-st) = i+p by omega] at this
    have hSE : S[0]? ≠ E[0]? := fun h => h0 h.symm
    rcases Nat.lt_or_ge (2*L+e+2) (st+p) with b | b
    · -- the second half begins in the last `E`
      left
      exact ⟨p - e, mem_image.mpr ⟨p, mem_Icc.mpr ⟨by omega, by omega⟩, rfl⟩, by omega⟩
    rcases Nat.lt_or_ge (2*L+e+2) (st+2*p) with c | c
    · -- the last `o` lies in the second half
      have e1 := h3 (2*L+e+2-p) (by omega) (by omega)
      rw [show 2*L+e+2-p+p = 2*L+e+2 by omega, g5] at e1
      by_cases c1 : 2*L+e+2-p = L
      · right
        have e2 := h3 (L+1+e) (by omega) (by omega)
        rw [g3, show L+1+e+p = 2*L+2*e+3 by omega] at e2
        refine ⟨[o], mem_singleton_self _, ?_⟩
        have e3 := get_mid (S ++ [o] ++ E ++ [o] ++ S ++ [o] ++ E) v [] (i := 0) (by omega)
        rw [show (S ++ [o] ++ E ++ [o] ++ S ++ [o] ++ E).length + 0 = 2*L+2*e+3 by
          simp only [List.length_append, List.length_singleton]; omega, List.append_nil, ← hwd,
            ← e2] at e3
        cases v with
        | nil => simp at e3
        | cons a v =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at e3
          rw [e3]; exact ⟨v, rfl⟩
      · exfalso
        have c2 : 2*L+e+2-p = L+1+e := by
          by_contra hc
          exact n0 _ c1 hc (by omega) e1
        rcases Nat.lt_or_ge L st with d | d
        · have e2 := h3 (L+e+2+0) (by omega) (by omega)
          rw [g4 0 (by omega), show L+e+2+0+p = 2*L+e+3+0 by omega, g6 0 (by omega)] at e2
          exact hSE e2
        · have e2 := h3 L d (by omega)
          rw [g1] at e2
          exact n0 (L+p) (by omega) (by omega) (by omega) e2.symm
    · -- the square lies in `S o E o S`
      exfalso
      by_cases c1 : st ≤ L ∧ L < st + 2*p
      · have c2 : p = e+1 ∧ L < st+p := by
          rcases Nat.lt_or_ge L (st+p) with d | d
          · have e1 := h3 L c1.1 d
            rw [g1] at e1
            refine ⟨?_, d⟩
            by_contra hc
            exact n0 (L+p) (by omega) (by omega) (by omega) e1.symm
          · have e1 := h3 (L-p) (by omega) (by omega)
            rw [show L-p+p = L by omega, g1] at e1
            exact absurd e1 (n0 (L-p) (by omega) (by omega) (by omega))
        obtain ⟨rfl, c3⟩ := c2
        by_cases c4 : st + e = L
        · -- `E` ends `S`
          apply hsuf
          have : E = S.drop (L - e) := by
            apply List.ext_getElem?
            intro i
            rw [List.getElem?_drop]
            rcases Nat.lt_or_ge i e with d | d
            · have e1 := h3 (0+(L-e+i)) (by omega) (by omega)
              rw [g0 _ (by omega), show 0+(L-e+i)+(e+1) = L+1+i by omega, g2 i d] at e1
              exact e1.symm
            · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
          rw [this]; exact List.drop_suffix _ _
        · have e1 := h3 (L+1+0) (by omega) (by omega)
          rw [g2 0 (by omega), show L+1+0+(e+1) = L+e+2+0 by omega, g4 0 (by omega)] at e1
          exact h0 e1
      · rcases Nat.lt_or_ge L st with d | d
        · by_cases c2 : st ≤ L+1+e ∧ L+1+e < st + 2*p
          · rcases Nat.lt_or_ge (L+1+e) (st+p) with d' | d'
            · have e1 := h3 (L+1+e) c2.1 d'
              rw [g3] at e1
              exact n0 (L+1+e+p) (by omega) (by omega) (by omega) e1.symm
            · have e1 := h3 (L+1+e-p) (by omega) (by omega)
              rw [show L+1+e-p+p = L+1+e by omega, g3] at e1
              exact n0 (L+1+e-p) (by omega) (by omega) (by omega) e1
          · rcases Nat.lt_or_ge (L+1+e) st with d' | d'
            · exact sq_block g4 hsq (by omega) (by omega) hS
            · exact sq_block g2 hsq (by omega) (by omega) hgE
        · exact sq_block g0 hsq (Nat.zero_le _) (by omega) hS)
  rw [← hh, hlen, sum_singleton] at this
  exact this

end LargeLists
