module

public import LargeLists.Basic

@[expose] public section

/-!
# The constant tree does not embed into every other tree

For every `q ≥ 3` there are lists of `q` letters such that no map preserves prefixes and sends
the square-free words over a fixed alphabet injectively to square-free words from the lists,
already for length six (`no_embedding`).

After a word `ab` the lists offer `q` letters without `a`. After every other word they offer its
first three letters again. So the word `010` must go to a word `abc` with three different letters.

* `010` has the `q - 2` children `010p`, and each of them has `q - 1` children. Below `abc` the
  letters `a`, `b` and `q - 3` others can follow, but `abcb` has at most `q - 2` children. So
  some `010p` goes to `abca`.
* `010p` has `q - 2` children `010px` with `x ≠ 0`, and each has `q - 1` children. But
  `abcab` and `abcac` have at most `q - 2` children, so only `q - 3` places are left below `abca`.
-/

namespace LargeLists

open Finset

variable {α : Type} {q n : ℕ} {choices : List α → Finset α} {f : List (Fin q) → List α}

/-- `f` maps the square-free words of length at most `n` over `q` letters injectively to
square-free words from the lists, and preserves length and prefixes. -/
structure Embedding (n : ℕ) (choices : List α → Finset α) (f : List (Fin q) → List α) : Prop where
  length : ∀ w, Good w → w.length ≤ n → (f w).length = w.length
  mem : ∀ w, Good w → w.length ≤ n → ∀ u a v, f w = u ++ a :: v → a ∈ choices u
  good : ∀ w, Good w → w.length ≤ n → Good (f w)
  pre : ∀ v w, Good w → w.length ≤ n → v <+: w → f v <+: f w
  inj : ∀ v w, Good v → Good w → v.length ≤ n → w.length ≤ n → f v = f w → v = w

theorem Embedding.child (h : Embedding n choices f) {w : List (Fin q)} {x : Fin q}
    (hw : Good (w ++ [x])) (hl : w.length < n) :
    ∃ y, f (w ++ [x]) = f w ++ [y] ∧ y ∈ choices (f w) ∧ Good (f w ++ [y]) := by
  have hl' : (w ++ [x]).length ≤ n := by simpa using hl
  obtain ⟨t, ht⟩ := h.pre w _ hw hl' (List.prefix_append w [x])
  have h1 := h.length _ hw hl'
  rw [← ht, List.length_append, h.length w hw.left hl.le, List.length_append,
    Nat.add_left_cancel_iff] at h1
  obtain ⟨y, rfl⟩ := List.length_eq_one_iff.mp h1
  exact ⟨y, ht.symm, h.mem _ hw hl' _ y [] ht.symm, ht ▸ h.good _ hw hl'⟩

/-- Different children of `w` go to different children of `f w`. -/
theorem Embedding.count (h : Embedding n choices f) {w : List (Fin q)} (hl : w.length < n)
    {X : Finset (Fin q)} {Y : Finset α} (hX : ∀ x ∈ X, Good (w ++ [x]))
    (hY : ∀ x ∈ X, ∀ y ∈ choices (f w), f (w ++ [x]) = f w ++ [y] → Good (f w ++ [y]) → y ∈ Y) :
    X.card ≤ Y.card := by
  rcases X.eq_empty_or_nonempty with rfl | ⟨x₀, h₀⟩
  · simp
  have : Nonempty α := ⟨(h.child (hX x₀ h₀) hl).choose⟩
  choose! g hg using fun x (hx : x ∈ X) => h.child (hX x hx) hl
  refine card_le_card_of_injOn g (fun x hx => hY x hx _ (hg x hx).2.1 (hg x hx).1 (hg x hx).2.2) ?_
  intro x hx x' hx' e
  have hl' (x) : (w ++ [x]).length ≤ n := by simpa using hl
  have := h.inj _ _ (hX x hx) (hX x' hx') (hl' _) (hl' _)
    (by rw [(hg x hx).1, (hg x' hx').1, e])
  simpa using this

theorem card_sdiff_of_mem [DecidableEq α] {S T : Finset α} (h : T ⊆ S) :
    (S \ T).card + T.card = S.card := by
  rw [card_sdiff_of_subset h, Nat.sub_add_cancel (card_le_card h)]

/-- If two of the letters offered after `f w` make a square, `w` has at most `q - 2` children. -/
theorem Embedding.low (h : Embedding n choices f) (hc : ∀ u, (choices u).card = q)
    {w : List (Fin q)} (hl : w.length < n) {z : Fin q} (hX : ∀ x, x ≠ z → Good (w ++ [x]))
    {s : List α} (hs : f w = s) {a b : α} (hab : a ≠ b) (ha : a ∈ choices s) (hb : b ∈ choices s)
    (ha' : ¬ Good (s ++ [a])) (hb' : ¬ Good (s ++ [b])) : False := by
  classical
  subst hs
  have h1 := h.count hl (X := {z}ᶜ) (Y := choices (f w) \ {a, b})
    (fun x hx => hX x (by simpa using hx)) fun x _ y hy _ hg => by
      simp only [mem_sdiff, mem_insert, mem_singleton, hy, true_and]
      rintro (rfl | rfl)
      · exact ha' hg
      · exact hb' hg
  have h2 := card_sdiff_of_mem (S := choices (f w)) (T := {a, b}) (by
    simp [insert_subset_iff, ha, hb])
  rw [card_pair hab, hc] at h2
  rw [card_compl, card_singleton, Fintype.card_fin] at h1
  omega

theorem good_six {β : Type} {a b p x y : β} (hab : a ≠ b) (hp : p ≠ a) (hp' : p ≠ b)
    (hx : x ≠ a) (hx' : x ≠ p) (hy : y ≠ x) : Good [a, b, a, p, x, y] := by
  rw [good_iff]
  rintro s t ⟨h1, h2, h3⟩
  have h4 := h3 0 h1
  have h5 := h3 1
  simp only [List.length_cons, List.length_nil] at h2
  have h6 : t ≤ 3 := by omega
  have h7 : s ≤ 4 := by omega
  interval_cases t <;> interval_cases s <;> simp_all

theorem good_five {β : Type} {a b p x : β} (hab : a ≠ b) (hp : p ≠ a) (hp' : p ≠ b)
    (hx : x ≠ p) : Good [a, b, a, p, x] := by
  rw [good_iff]
  rintro s t ⟨h1, h2, h3⟩
  have h4 := h3 0 h1
  have h5 := h3 1
  simp only [List.length_cons, List.length_nil] at h2
  have h6 : t ≤ 2 := by omega
  have h7 : s ≤ 3 := by omega
  interval_cases t <;> interval_cases s <;> simp_all

/-- The lists described above do not admit an embedding. -/
theorem no_embedding_of (hq : 3 ≤ q) (hn : 6 ≤ n) (hc : ∀ u, (choices u).card = q)
    (h2 : ∀ a b, a ∉ choices [a, b])
    (h3 : ∀ a b c v, a ∈ choices (a :: b :: c :: v) ∧ b ∈ choices (a :: b :: c :: v) ∧
      c ∈ choices (a :: b :: c :: v)) : ¬ Embedding n choices f := by
  classical
  intro h
  obtain ⟨m, rfl⟩ : ∃ m, q = m + 3 := ⟨q - 3, by omega⟩
  have h01 : (0 : Fin (m + 3)) ≠ 1 := by simp
  have g6 {p x y : Fin (m + 3)} (hp : p ≠ 0) (hp' : p ≠ 1) (hx : x ≠ 0) (hx' : x ≠ p)
      (hy : y ≠ x) : Good [0, 1, 0, p, x, y] := good_six h01 hp hp' hx hx' hy
  have g5 {p x : Fin (m + 3)} (hp : p ≠ 0) (hp' : p ≠ 1) (hx : x ≠ p) :
      Good [0, 1, 0, p, x] := good_five h01 hp hp' hx
  have g4 {p : Fin (m + 3)} (hp : p ≠ 0) (hp' : p ≠ 1) : Good [0, 1, 0, p] :=
    (g5 hp hp' hp.symm).left (y := [0])
  -- the word `010` goes to `abc`
  obtain ⟨p₀, hp₀, hp₀'⟩ : ∃ p : Fin (m + 3), p ≠ 0 ∧ p ≠ 1 :=
    ⟨⟨2, by omega⟩, by simp [Fin.ext_iff], by simp [Fin.ext_iff]⟩
  have g3 : Good [(0 : Fin (m + 3)), 1, 0] := (g4 hp₀ hp₀').left (y := [p₀])
  have g2 : Good [(0 : Fin (m + 3)), 1] := g3.left (y := [0])
  have g1 : Good [(0 : Fin (m + 3))] := g2.left (y := [1])
  have g0 : Good ([] : List (Fin (m + 3))) := g1.left (y := [0])
  have e0 : f [] = [] := List.length_eq_zero_iff.mp (h.length [] g0 (Nat.zero_le _))
  obtain ⟨a, ea, -, -⟩ := h.child (w := []) (x := 0) g1 (by simp; omega)
  obtain ⟨b, eb, -, -⟩ := h.child (w := [0]) (x := 1) g2 (by simp; omega)
  obtain ⟨c, ec, hcm, hcg⟩ := h.child (w := [0, 1]) (x := 0) g3 (by simp; omega)
  simp only [List.nil_append, List.cons_append, e0] at ea eb ec hcm hcg
  rw [ea] at eb
  simp only [List.nil_append, List.cons_append] at eb
  rw [eb] at ec hcm hcg
  simp only [List.nil_append, List.cons_append] at ec hcg
  have hac : a ≠ c := by
    rintro rfl
    exact h2 _ _ hcm
  have hab : a ≠ b := by
    rintro rfl
    exact hcg [] [a] [c] (by simp) rfl
  have hbc : b ≠ c := by
    rintro rfl
    exact hcg [a] [b] [] (by simp) rfl
  have three (v : List α) : (choices (a :: b :: c :: v) \ {a, b, c}).card = m := by
    have h1 := card_sdiff_of_mem (S := choices (a :: b :: c :: v)) (T := {a, b, c}) (by
      simp [insert_subset_iff, h3 a b c v])
    rw [card_eq_three.mpr ⟨a, b, c, hab, hac, hbc, rfl⟩, hc] at h1
    omega
  have two {z : Fin (m + 3)} (hz : z ≠ 0) : ({0, z}ᶜ : Finset (Fin (m + 3))).card = m + 1 := by
    rw [card_compl, card_pair hz.symm, Fintype.card_fin]
    omega
  -- some `010p` goes to `abca`
  obtain ⟨p, hp, hp', ep⟩ : ∃ p, p ≠ 0 ∧ p ≠ 1 ∧ f [0, 1, 0, p] = [a, b, c, a] := by
    by_contra! hne
    have h1 := h.count (w := [0, 1, 0]) (by simp; omega) (X := {0, 1}ᶜ)
      (Y := choices [a, b, c] \ {a, b, c}) (fun x hx => by
        simp only [mem_compl, mem_insert, mem_singleton, not_or] at hx
        exact g4 hx.1 hx.2) fun x hx y hy e hg => by
        simp only [mem_compl, mem_insert, mem_singleton, not_or] at hx
        simp only [ec, List.cons_append, List.nil_append] at hy e hg
        simp only [mem_sdiff, mem_insert, mem_singleton, hy, true_and]
        rintro (rfl | rfl | rfl)
        · exact hne x hx.1 hx.2 e
        · obtain ⟨-, k2, k3⟩ := h3 a y c [y]
          exact h.low hc (by simp; omega) (z := x) (fun x' hx' => g5 hx.1 hx.2 hx') e hbc k2 k3
            (fun g => g [a, y, c] [y] [] (by simp) rfl) fun g => g [a] [y, c] [] (by simp) rfl
        · exact hg [a, b] [y] [] (by simp) rfl
    rw [three [], two h01.symm] at h1
    omega
  -- there is not enough room below `abca`
  have h1 := h.count (w := [0, 1, 0, p]) (by simp; omega) (X := {0, p}ᶜ)
    (Y := choices [a, b, c, a] \ {a, b, c}) (fun x hx => by
      simp only [mem_compl, mem_insert, mem_singleton, not_or] at hx
      exact g5 hp hp' hx.2) fun x hx y hy e hg => by
      simp only [mem_compl, mem_insert, mem_singleton, not_or] at hx
      simp only [ep, List.cons_append, List.nil_append] at hy e hg
      simp only [mem_sdiff, mem_insert, mem_singleton, hy, true_and]
      rintro (rfl | rfl | rfl)
      · exact hg [y, b, c] [y] [] (by simp) rfl
      · obtain ⟨-, k2, k3⟩ := h3 a y c [a, y]
        exact h.low hc (by simp; omega) (z := x) (fun x' hx' => g6 hp hp' hx.1 hx.2 hx') e
          hbc k2 k3 (fun g => g [a, y, c, a] [y] [] (by simp) rfl)
          fun g => g [] [a, y, c] [] (by simp) rfl
      · obtain ⟨k1, -, k3⟩ := h3 a b y [a, y]
        exact h.low hc (by simp; omega) (z := x) (fun x' hx' => g6 hp hp' hx.1 hx.2 hx') e
          hac k1 k3 (fun g => g [a, b] [y, a] [] (by simp) rfl)
          fun g => g [a, b, y, a] [y] [] (by simp) rfl
  rw [three [a], two hp] at h1
  omega

/-- **For every `q ≥ 3` some lists of `q` letters admit no embedding of the constant tree**, if
the words have length at least six. -/
theorem no_embedding (hq : 3 ≤ q) (hn : 6 ≤ n) (α : Type) [Infinite α] :
    ∃ choices : List α → Finset α, (∀ u, (choices u).card = q) ∧
      ∀ f : List (Fin q) → List α, ¬ Embedding n choices f := by
  classical
  have avoid (a : α) : ∃ S : Finset α, S.card = q ∧ a ∉ S := by
    obtain ⟨S, h1, h2⟩ := Infinite.exists_superset_card_eq {a} (q + 1) (by simp)
    exact ⟨S.erase a, by rw [card_erase_of_mem (h1 (mem_singleton_self a)), h2]; rfl,
      notMem_erase a S⟩
  have include3 (u : List α) : ∃ S : Finset α, (u.take 3).toFinset ⊆ S ∧ S.card = q :=
    Infinite.exists_superset_card_eq _ q
      ((List.toFinset_card_le _).trans ((List.length_take_le 3 u).trans hq))
  choose A hA hA' using avoid
  choose B hB hB' using include3
  refine ⟨fun u => match u with
    | [a, _] => A a
    | u => B u, fun u => ?_, fun f => no_embedding_of hq hn (fun u => ?_) (fun a b => hA' a) ?_⟩
  · dsimp only
    split
    · exact hA _
    · exact hB' _
  · split
    · exact hA _
    · exact hB' _
  · intro a b c v
    refine ⟨hB _ ?_, hB _ ?_, hB _ ?_⟩ <;> simp

end LargeLists
