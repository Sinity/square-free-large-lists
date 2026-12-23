module

public import FourLists.CheckExchange
public import FourLists.UpperStep

/-!
# The list of pairs is complete

Name the letters of a word `S` without 0 as `1, 2, 3` in order of appearance from the last letter
on. `pair_mem`: if `keysOk` returns `true`, then for each `S` with at most nine letters and each `y`
in `S` with `S y` square-free the renamed pair is in the list.
-/

@[expose] public section

namespace LargeLists.Check

open LargeLists
open scoped Classical

/-- 0 keeps its name, the letters of `seen` are named `1, 2, 3`. -/
def nm (seen : List (Fin 4)) (a : Fin 4) : Fin 4 := if a =
    0 then 0 else Fin.ofNat 4 (seen.idxOf a + 1)

/-- `seen` lists the letters of `S`, none twice. -/
structure Seen (S seen : List (Fin 4)) : Prop where
  nodup : seen.Nodup
  zero : (0 : Fin 4) ∉ seen
  mem : ∀ a, a ∈ seen ↔ a ∈ S

theorem Seen.length_le {S seen : List (Fin 4)} (h : Seen S seen) : seen.length ≤ 3 := by
  have h1 : (0 :: seen).Nodup := List.nodup_cons.mpr ⟨h.zero, h.nodup⟩
  have := h1.length_le_card
  simp at this; omega

theorem nm_val {S seen : List (Fin 4)} (h : Seen S seen) {a : Fin 4} (ha : a ∈ S) :
    (nm seen a).val = seen.idxOf a + 1 ∧ seen.idxOf a < seen.length := by
  have h1 := (h.mem a).mpr ha
  have h2 := List.idxOf_lt_length_of_mem h1
  have h3 := h.length_le
  have h0 : a ≠ 0 := by rintro rfl; exact h.zero h1
  refine ⟨?_, h2⟩
  unfold nm
  rw [if_neg h0]
  exact Nat.mod_eq_of_lt (by omega)

theorem nm_inj {S seen : List (Fin 4)} (h : Seen S seen) : ∀ a ∈ 0 :: S, ∀ b ∈ 0 :: S, nm seen a =
    nm seen b → a = b := by
  have z : nm seen 0 = 0 := by unfold nm; rw [if_pos rfl]
  intro a ha b hb hab
  have hv := congrArg Fin.val hab
  rcases List.mem_cons.mp ha with rfl | ha <;> rcases List.mem_cons.mp hb with rfl | hb
  · rfl
  · rw [z, (nm_val h hb).1] at hv; simp at hv
  · rw [z, (nm_val h ha).1] at hv; simp at hv
  · rw [(nm_val h ha).1, (nm_val h hb).1] at hv
    have e : seen.idxOf a = seen.idxOf b := by omega
    have l1 := (nm_val h ha).2
    have l2 := (nm_val h hb).2
    have g1 : seen[seen.idxOf a] = a := List.getElem_idxOf l1
    have g2 : seen[seen.idxOf b] = b := List.getElem_idxOf l2
    rw [← g1, ← g2]; congr 1

theorem enc_cons (a : Fin 4) (w : List (Fin 4)) : enc (a :: w) = enc w + a.val * 4^w.length := by
  have := enc_append [a] w
  rw [List.singleton_append] at this
  rw [this, show enc [a] = a.val by simp [enc, code]]; ring

/-- The list contains the renamed words of length `n`. -/
def HasWords (n : ℕ) (ws : Words) : Prop := ∀ S : List (Fin 4), S.length = n → Good S → 0 ∉ S →
  ∃ seen, Seen S seen ∧ (enc (S.map (nm seen)), seen.length + 1) ∈ ws

theorem hasWords_one : HasWords 1 [(1, 2)] := by
  intro S hl _ h0
  obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp hl
  have ha : a ≠ 0 := by rintro rfl; exact h0 (by simp)
  refine ⟨[a], ⟨by simp, by simpa using ha.symm, by simp⟩, ?_⟩
  simp [nm, ha, enc, code]

theorem mem_keepWord {n x m : ℕ} {rest : Words} (z : ℕ × ℕ) :
    z ∈ keepWord n x m rest ↔ (z = (x, m) ∧ sqIn x n steps = false) ∨ z ∈ rest := by
  unfold keepWord
  rw [force_eq]
  split <;> rename_i h <;> simp [h]

theorem mem_longer {n x m a : ℕ} (h1 : 1 ≤ a) (h3 : a ≤ 3) (hm : a ≤ m)
    (hs : sqIn (x + a * 4^n) (n+1) steps = false) : ∀ ws : Words, (x, m) ∈ ws →
      (x + a * 4^n, if a = m then m+1 else m) ∈ longer n ws
  | [], h => by simp at h
  | (x', m') :: ws, h => by
    have key : ∀ b (rest : Words) z, z ∈ rest → z ∈ (match Nat.ble b m' with
        | true => keepWord (Nat.succ n) (Nat.add x' (shl b n)) (match Nat.beq b m' with
          | true => Nat.succ m'
          | false => m') rest
        | false => rest) := by
      intro b rest z hz
      split
      · exact (mem_keepWord z).mpr (Or.inr hz)
      · exact hz
    unfold longer
    simp only
    rcases List.mem_cons.mp h with h | h
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      have hit : ∀ rest : Words, (x + a * 4^n, if a = m then m+1 else m) ∈ (match Nat.ble a m with
          | true => keepWord (Nat.succ n) (Nat.add x (shl a n)) (match Nat.beq a m with
            | true => Nat.succ m
            | false => m) rest
          | false => rest) := by
        intro rest
        rw [show Nat.ble a m = true from Nat.ble_eq_true_of_le hm]
        refine (mem_keepWord _).mpr (Or.inl ⟨?_, by rw [shl_eq]; exact hs⟩)
        rw [shl_eq]
        by_cases e : a = m
        · subst e; rw [if_pos rfl, Nat.beq_refl]; rfl
        · rw [if_neg e, show Nat.beq a m = false by
            rw [← Bool.not_eq_true]; exact fun hc => e (Nat.eq_of_beq_eq_true hc)]; rfl
      interval_cases a
      · exact hit _
      · exact key 1 _ _ (hit _)
      · exact key 1 _ _ (key 2 _ _ (hit _))
    · exact key 1 _ _ (key 2 _ _ (key 3 _ _ (mem_longer h1 h3 hm hs ws h)))

theorem hasWords_succ {n : ℕ} {ws : Words} (h : HasWords n ws) : HasWords (n+1) (longer n ws) := by
  intro S hl hg h0
  obtain ⟨a, S, rfl⟩ := List.exists_cons_of_length_eq_add_one hl
  have hl : S.length = n := by simpa using hl
  have ha : a ≠ 0 := by rintro rfl; exact h0 (by simp)
  have hg' : Good S := Good.right (x := [a]) hg
  obtain ⟨seen, h1, h2⟩ := h S hl hg' fun h => h0 (List.mem_cons_of_mem _ h)
  have hlen := h1.length_le
  -- the new list of letters
  obtain ⟨seen', h3, h4, h5, h6⟩ : ∃ seen', Seen (a :: S) seen' ∧
    (∀ b ∈ S, nm seen' b = nm seen b) ∧
      (nm seen' a).val ≤ seen.length + 1 ∧
      seen'.length + 1 = if (nm seen' a).val = seen.length + 1 then seen.length + 1 +
        1 else seen.length + 1 := by
    by_cases hS : a ∈ S
    · have hs : Seen (a :: S) seen := ⟨h1.nodup, h1.zero, fun b => by
        rw [h1.mem, List.mem_cons]
        exact ⟨Or.inr, fun h => h.elim (by rintro rfl; exact hS) id⟩⟩
      obtain ⟨v1, v2⟩ := nm_val h1 hS
      exact ⟨seen, hs, fun _ _ => rfl, by omega, by rw [if_neg (by omega)]⟩
    · have ha' : a ∉ seen := fun h => hS ((h1.mem a).mp h)
      have hs : Seen (a :: S) (seen ++ [a]) := by
        refine ⟨?_, ?_, fun b => ?_⟩
        · exact List.Nodup.append h1.nodup (by simp) (by simpa using ha')
        · rw [List.mem_append]; rintro (h | h)
          · exact h1.zero h
          · exact ha (List.mem_singleton.mp h).symm
        · rw [List.mem_append, h1.mem, List.mem_singleton, List.mem_cons]; tauto
      have v : (nm (seen ++ [a]) a).val = seen.length + 1 := by
        rw [(nm_val hs List.mem_cons_self).1, List.idxOf_append_of_notMem ha']; simp
      refine ⟨seen ++ [a], hs, fun b hb => ?_, by omega, by rw [if_pos v]; simp⟩
      unfold nm
      rw [List.idxOf_append_of_mem ((h1.mem b).mpr hb)]
  refine ⟨seen', h3, ?_⟩
  have e : enc ((a :: S).map (nm seen')) = enc (S.map (nm seen)) + (nm seen' a).val * 4^n := by
    rw [List.map_cons, enc_cons, List.length_map, hl, List.map_congr_left h4]
  have v1 := (nm_val h3 (a := a) List.mem_cons_self).1
  rw [e, h6]
  refine mem_longer (by omega) (by have := (nm seen' a).isLt; omega) h5 ?_ ws h2
  rw [← e, ← Bool.not_eq_true]
  intro hc
  refine sqIn_sound rfl (by simp [hl]) hc ?_
  exact (good_map fun b hb c hc => nm_inj h3 b (List.mem_cons_of_mem _ hb) c
    (List.mem_cons_of_mem _ hc)).mpr hg

theorem mem_keysOf {n x m y : ℕ} (h1 : 1 ≤ y) (h3 : y ≤ 3) (hm : y < m)
    (hs : sqIn (4 * x + y) (n+1) steps = false) (rest : List (ℕ × ℕ × ℕ)) :
      (n, x, y) ∈ keysOf n x m rest := by
  have key : ∀ b (rest : List (ℕ × ℕ × ℕ)) z, z ∈ rest → z ∈ (match Nat.blt b m with
      | true => match sqIn (Nat.add (Nat.mul 4 x) b) (Nat.succ n) steps with
        | true => rest
        | false => (n, x, b) :: rest
      | false => rest) := by
    intro b rest z hz
    split
    · split
      · exact hz
      · exact List.mem_cons_of_mem _ hz
    · exact hz
  have hit : ∀ rest : List (ℕ × ℕ × ℕ), (n, x, y) ∈ (match Nat.blt y m with
      | true => match sqIn (Nat.add (Nat.mul 4 x) y) (Nat.succ n) steps with
        | true => rest
        | false => (n, x, y) :: rest
      | false => rest) := by
    intro rest
    rw [show Nat.blt y m = true from Nat.blt_eq.mpr hm,
      show sqIn (Nat.add (Nat.mul 4 x) y) (Nat.succ n) steps = false from hs]
    exact List.mem_cons_self
  unfold keysOf
  simp only
  interval_cases y
  · exact hit _
  · exact key 1 _ _ (hit _)
  · exact key 1 _ _ (key 2 _ _ (hit _))

theorem keysOf_rest {n x m : ℕ} {rest : List (ℕ × ℕ × ℕ)} {z : ℕ × ℕ × ℕ} (hz : z ∈ rest) :
    z ∈ keysOf n x m rest := by
  unfold keysOf
  simp only
  repeat' split
  all_goals simp [hz]

theorem mem_keysOfAll {n x m y : ℕ} (h1 : 1 ≤ y) (h3 : y ≤ 3) (hm : y < m)
    (hs : sqIn (4 * x + y) (n+1) steps = false) (rest : List (ℕ × ℕ × ℕ)) : ∀ ws : Words,
      (x, m) ∈ ws →
      (n, x, y) ∈ keysOfAll n ws rest
  | [], h => by simp at h
  | (x', m') :: ws, h => by
    unfold keysOfAll
    rcases List.mem_cons.mp h with h | h
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      exact mem_keysOf h1 h3 hm hs _
    · exact keysOf_rest (mem_keysOfAll h1 h3 hm hs rest ws h)

theorem sameKeys_spec : ∀ (ks : List (ℕ × ℕ × ℕ)) (l : List Entry) (f : List Entry → Bool),
    keysOk.sameKeys ks l f = true → (∀ z ∈ ks, ∃ K gs, (z.1, z.2.1, z.2.2, K, gs) ∈ l) ∧ ∃ l',
      l' <:+ l ∧ f l' = true
  | [], l, f, h => ⟨by simp, l, List.suffix_rfl, h⟩
  | _ :: _, [], _, h => by simp [keysOk.sameKeys] at h
  | (n, x, y) :: ks, (n', x', y', K, gs) :: l, f, h => by
    unfold keysOk.sameKeys at h
    split at h
    · rename_i h1
      simp only [Bool.and_eq_true] at h1
      obtain ⟨⟨c1, c2⟩, c3⟩ := h1
      obtain ⟨h2, l', h3, h4⟩ := sameKeys_spec ks l f h
      refine ⟨fun z hz => ?_, l', h3.trans (List.suffix_cons _ _), h4⟩
      rcases List.mem_cons.mp hz with rfl | hz
      · refine ⟨K, gs, ?_⟩
        rw [Nat.eq_of_beq_eq_true c1, Nat.eq_of_beq_eq_true c2, Nat.eq_of_beq_eq_true c3]
        exact List.mem_cons_self
      · obtain ⟨K', gs', h5⟩ := h2 z hz
        exact ⟨K', gs', List.mem_cons_of_mem _ h5⟩
    · cases h

theorem keysOk_spec : ∀ (k n : ℕ) (ws : Words) (l : List Entry), HasWords n ws → keysOk k n ws l =
    true →
    ∀ S : List (Fin 4), n ≤ S.length → S.length ≤ n + k → Good S → 0 ∉ S → ∀ y ∈ S,
      Good (S ++ [y]) →
      ∃ seen, Seen S seen ∧ ∃ K gs, (S.length, enc (S.map (nm seen)), (nm seen y).val, K,
        gs) ∈ l := by
  have now : ∀ (n : ℕ) (ws : Words) (l : List Entry) (f : List Entry → Bool), HasWords n ws →
      keysOk.sameKeys (keysOfAll n ws []) l f = true → ∀ S : List (Fin 4), S.length = n → Good S →
        0 ∉ S →
        ∀ y ∈ S, Good (S ++ [y]) →
          ∃ seen, Seen S seen ∧ ∃ K gs, (S.length, enc (S.map (nm seen)), (nm seen y).val, K,
            gs) ∈ l := by
    intro n ws l f hw h S hl hg h0 y hy hgy
    obtain ⟨seen, h1, h2⟩ := hw S hl hg h0
    obtain ⟨v1, v2⟩ := nm_val h1 hy
    refine ⟨seen, h1, ?_⟩
    rw [hl]
    refine (sameKeys_spec _ _ _ h).1 (n, enc (S.map (nm seen)), (nm seen y).val)
      (mem_keysOfAll (by omega) (by have := (nm seen y).isLt; omega) (by omega) ?_ _ ws h2)
    rw [← enc_snoc, ← Bool.not_eq_true]
    intro hc
    refine sqIn_sound rfl (by simp [hl]) hc ?_
    have e : S.map (nm seen) ++ [nm seen y] = (S ++ [y]).map (nm seen) := by simp
    rw [e]
    refine (good_map fun b hb c hc => nm_inj h1 b ?_ c ?_).mpr hgy
    · rcases List.mem_append.mp hb with hb | hb
      · exact List.mem_cons_of_mem _ hb
      · rw [List.mem_singleton.mp hb]; exact List.mem_cons_of_mem _ hy
    · rcases List.mem_append.mp hc with hb | hb
      · exact List.mem_cons_of_mem _ hb
      · rw [List.mem_singleton.mp hb]; exact List.mem_cons_of_mem _ hy
  intro k
  induction k with
  | zero =>
    intro n ws l hw h S h1 h2
    unfold keysOk at h
    exact now n ws l _ hw h S (by omega)
  | succ k ih =>
    intro n ws l hw h S h1 h2 hg h0 y hy hgy
    unfold keysOk at h
    rcases Nat.eq_or_lt_of_le h1 with h3 | h3
    · exact now n ws l _ hw h S h3.symm hg h0 y hy hgy
    · obtain ⟨_, l', h4, h5⟩ := sameKeys_spec _ _ _ h
      obtain ⟨seen, a1, K, gs, a2⟩ := ih (n+1) (longer n ws) l' (hasWords_succ hw) h5 S h3
        (by omega) hg h0 y hy hgy
      exact ⟨seen, a1, K, gs, h4.subset a2⟩

/-- Every pair is in the list, after renaming. -/
theorem pair_mem {l : List Entry} (h : keysOk 8 1 [(1, 2)] l = true) {S : List (Fin 4)}
    (hl : S.length ≤ 9)
    (hg : Good S) (h0 : 0 ∉ S) {y : Fin 4} (hy : y ∈ S) (hgy : Good (S ++ [y])) :
    ∃ seen, Seen S seen ∧ ∃ K gs, (S.length, enc (S.map (nm seen)), (nm seen y).val, K, gs) ∈ l :=
  keysOk_spec 8 1 _ l hasWords_one h S (List.length_pos_of_mem hy) (by omega) hg h0 y hy hgy

end LargeLists.Check
