module

public import FourLists.FeeCtx
public import FourLists.Fees
public import FourLists.GapAll

/-!
# Lists of four letters

`fee_ineq` is inequality (1) at every fresh edge, for the payers and shares of `Payers.lean` and
`Split.lean`. `countFrom_four`: a tree in which each inner node has four children with different
letters has at least as many square-free words as the tree with the same four letters everywhere.
`adaptive_four` and `lists_four` add the theorem for `q ≥ 5`.
-/

@[expose] public section

namespace LargeLists

open Finset Check Check.Data
open scoped Classical

/-! ## Names -/

/-- The permutation that names four different letters 0, 1, 2, 3. -/
def nameFour (p q r w : Fin 4) : Fin 4 := if w = p then 0 else if w = q then 1 else if w =
    r then 2 else 3

theorem nameFour_inj : ∀ p q r : Fin 4, p ≠ q → p ≠ r → q ≠ r → ∀ v w, nameFour p q r v =
    nameFour p q r w → v = w := by
  decide

theorem nameFour_spec {p q r s : Fin 4} (h1 : p ≠ q) (h2 : p ≠ r) (h3 : p ≠ s) (h4 : q ≠ r)
    (h5 : q ≠ s) (h6 : r ≠ s) :
    nameFour p q r p = 0 ∧ nameFour p q r q = 1 ∧ nameFour p q r r = 2 ∧ nameFour p q r s = 3 := by
  unfold nameFour
  simp [h1.symm, h2.symm, h3.symm, h4.symm, h5.symm, h6.symm]

theorem seven_ne {α : Type} {a b d : α} (h : ([a, b, a, d, a, b, a] : List α).toFinset.card = 3) :
    a ≠ b ∧ a ≠ d ∧ b ≠ d := by
  have two : ∀ x y : α, (∀ z ∈ ([a, b, a, d, a, b, a] : List α), z = x ∨ z = y) → False := by
    intro x y hz
    have h1 : ([a, b, a, d, a, b, a] : List α).toFinset ⊆ {x, y} := fun z h => by
      rw [mem_insert, mem_singleton]; exact hz z (List.mem_toFinset.mp h)
    have h2 := (card_le_card h1).trans card_le_two
    omega
  refine ⟨?_, ?_, ?_⟩ <;> rintro rfl
  · exact two a d (by simp)
  · exact two a b (by simp)
  · exact two a b (by simp)

/-! ## The keys of the tables -/

theorem keys_name : ∀ k ∈ loses.map Prod.fst, (names k []).map Nat.succ = k ∧ (∀ a ∈ k, a < 4) ∧
    (k.length ≤ 8 → k ∈ keptRows.map Prod.fst) := by decide +kernel

theorem ctx_keys : ∀ k ∈ ctxRows.map Prod.fst, k ∈ losesSeven.map Prod.fst := by decide +kernel

/-- An edge that completes a square has no fee. -/
theorem feeOf_bad {α : Type} {choices : List α → Finset α} {n : ℕ} {P : List α → Finset (List α)}
    {wt : List α → List α → ℝ} {charge : List α → ℝ}
    (hP : ∀ w ∈ Err (Fin 4) choices n, ∀ v ∈ P w, v ≠ [] ∧ ∃ r, r ≠ [] ∧ w = v ++ r) {v : List α}
    (h : ¬ Good v) : feeOf (Fin 4) choices n P wt charge v = 0 := by
  unfold feeOf
  rw [filter_false_of_mem, sum_empty]
  intro w hw hv
  obtain ⟨-, r, h1, h2⟩ := hP w hw v hv
  exact h (good_of_parent (mem_Err.mp hw).2.2.1 h2 h1)

theorem ctx_unique : ∀ x ∈ ctxRows, ∀ y ∈ ctxRows, x.1 = y.1 → x.2 = y.2 := by decide +kernel

theorem fits_add {j n : ℕ} {x y : ℝ} {row row' : List ℕ} (h : Fits j n x row) (h' : Fits j n y row')
    (hj : n ≤ j) :
    (x + y) * D ≤ (row.getD (min (j-n) 44) 0 + row'.getD (min (j-n) 44) 0 : ℕ) *
      W (Fin 4) (j-n) := by
  have := h.1 hj
  have := h'.1 hj
  push_cast
  linarith

section Edge
variable {α : Type} [Nonempty α] {choices : List α → Finset α} {n : ℕ}

set_option maxHeartbeats 1000000 in -- eight cases in one proof
/-- Inequality (1) at a fresh edge. -/
theorem fee_ineq {u : List α} {c : α} (hu : Good u) (hf : Fresh 4 u c)
    (hbad : ¬ Good (u ++ [c]) →
      kept (Fin 4) choices n (u ++ [c]) + received (Fin 4) choices n (u ++ [c]) ≤ 0) :
    FeeIneq (Fin 4) u (n - (u.length+1)) (kept (Fin 4) choices n (u ++ [c]) +
      received (Fin 4) choices n (u ++ [c])) := by
  have hq : Fintype.card (Fin 4) = 4 := Fintype.card_fin 4
  unfold FeeIneq
  rw [hq]
  intro G o k1 k2 k3 e he y
  rw [show 4 - 1 = 3 from rfl] at k1 k2 k3 ⊢
  set S := suf 3 u with hSdef
  set j := n - (u.length+1) with hj
  set f := kept (Fin 4) choices n (u ++ [c]) + received (Fin 4) choices n (u ++ [c]) with hfdef
  rw [k1] at he ⊢
  -- letters
  have hcS : c ∉ S := fun h => hf.2 (by rw [k1]; simp [h])
  have hgS : Good S := by obtain ⟨t, ht⟩ := suf_suffix 3 u; rw [← ht] at hu; exact hu.right
  have mS : ∀ a ∈ S, a ∈ G ++ o :: S := fun a ha => by simp [ha]
  have mo : o ∈ G ++ o :: S := by simp
  -- names
  have red : ∀ π : Fin 4 → Fin 4, Function.Injective π → π (e o) = 0 →
      Covers (S.map (π ∘ e)) (G.map (π ∘ e)) f j (π y) →
        (F ((G ++ o :: S).map e ++ [y]) j : ℝ) + f ≤ F (S.map e ++ [e o]) j := by
    intro π h1 h2 h3
    unfold Covers at h3
    rw [← F_map h1 ((G ++ o :: S).map e ++ [y]), ← F_map h1 (S.map e ++ [e o])]
    simpa [h2] using h3
  have inj : ∀ π : Fin 4 → Fin 4, Function.Injective π → ∀ a ∈ G ++ o :: S, ∀ b ∈ G ++ o :: S,
      (π ∘ e) a = (π ∘ e) b → a = b := fun π h a ha b hb hab => he a ha b hb (h hab)
  have good : ∀ π : Fin 4 → Fin 4, Function.Injective π → ∀ v, (∀ a ∈ v, a ∈ G ++ o :: S) →
      (Good (v.map (π ∘ e)) ↔ Good v) := fun π h v hv =>
    good_map fun a ha b hb => inj π h a (hv a ha) b (hv b hb)
  have zero : ∀ π : Fin 4 → Fin 4, Function.Injective π → π (e o) = 0 → 0 ∉ S.map (π ∘ e) := by
    intro π h1 h2 h
    obtain ⟨a, ha, h3⟩ := List.mem_map.mp h
    exact k2 (inj π h1 a (mS a ha) o mo (h3.trans h2.symm) ▸ ha)
  have card : ∀ π : Fin 4 → Fin 4, Function.Injective π → (S.map (π ∘ e)).toFinset.card = 3 := by
    intro π h1
    rw [show (S.map (π ∘ e)).toFinset = S.toFinset.image
      (π ∘ e) by ext a; simp, card_image_of_injOn, k3]
    intro a ha b hb
    exact inj π h1 a (mS a (List.mem_toFinset.mp ha)) b (mS b (List.mem_toFinset.mp hb))
  have all : ∀ π : Fin 4 → Fin 4, Function.Injective π → π (e o) = 0 → ∀ w, w ≠ 0 →
    w ∈ S.map (π ∘ e) := by
    intro π h1 h2 w hw
    have h3 : insert 0 (S.map (π ∘ e)).toFinset = univ := by
      apply eq_univ_of_card
      rw [card_insert_of_notMem (by rw [List.mem_toFinset]; exact zero π h1 h2), card π h1,
        Fintype.card_fin]
    have h4 := h3 ▸ mem_univ w
    exact List.mem_toFinset.mp ((mem_insert.mp h4).resolve_left hw)
  -- one permutation with the new letter 0
  let π₀ : Fin 4 → Fin 4 := Equiv.swap (e o) 0
  have hπ₀ : Function.Injective π₀ := (Equiv.swap (e o) 0).injective
  have hπo : π₀ (e o) = 0 := Equiv.swap_apply_left _ _
  have hlen : ∀ π : Fin 4 → Fin 4, (S.map (π ∘ e)).length = S.length := fun π => List.length_map _
  -- letters that can follow
  have follow : ∀ π : Fin 4 → Fin 4, Function.Injective π → ∀ a ∈ S,
      (Good (S.map (π ∘ e) ++ [(π ∘ e) a]) ↔ Good (S ++ [a])) := by
    intro π h1 a ha
    rw [← good π h1 (S ++ [a]) (by
      intro b hb
      rcases List.mem_append.mp hb with hb | hb
      · exact mS b hb
      · rw [List.mem_singleton.mp hb]; exact mS a ha)]
    simp
  have dead : ∀ π : Fin 4 → Fin 4, Function.Injective π → π (e o) = 0 → Dead S →
      ∀ w, w ≠ 0 → ¬ Good (S.map (π ∘ e) ++ [w]) := by
    intro π h1 h2 hD w hw
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp (all π h1 h2 w hw)
    rw [follow π h1 a ha]; exact hD a ha
  have small : f ≤ 0 → (F ((G ++ o :: S).map e ++ [y]) j : ℝ) + f ≤ F (S.map e ++ [e o]) j :=
    fun h =>
    red π₀ hπ₀ hπo (covers_short ((good π₀ hπ₀ S mS).mpr hgS) (zero π₀ hπ₀ hπo) h j _)
  by_cases hg : Good (u ++ [c])
  swap
  · exact small (hbad hg)
  have none : 9 ≤ S.length ∨ Dead S → f = kept (Fin 4) choices n (u ++ [c]) := fun h => by
    rw [hfdef, received_eq_zero hq h, add_zero]
  have hgc : Good (S ++ [c]) := good_snoc_new hgS hcS
  by_cases hD : Dead S
  · have hf0 := none (Or.inr hD)
    rcases Nat.lt_or_ge 10 S.length with hl | hl
    · -- at least eleven letters
      have h1 := dead_fits (choices := choices) (n := n) feeInput (u := u) (z := c) (fun r _ =>
        good_insert hgS (by
          have h2 : Good (S.drop (S.length - 3)) := by
            rw [← List.take_append_drop (S.length - 3) S] at hgS; exact hgS.right
          rw [← List.take_append_drop r (S.drop (S.length - 3))] at h2
          exact h2.left) hcS (fun h => hcS (List.mem_of_mem_drop (List.mem_of_mem_take h)))) hD hl
      rcases Nat.lt_or_ge j S.length with hjS | hjS
      · exact small (by rw [hf0]; exact h1.1.2 hjS)
      by_cases hZ : ∀ r < 3, ¬ ∃ t, (S.drop (S.length - 3)).drop r ++ t :: S <:+ suf 4 u
      · refine red π₀ hπ₀ hπo (covers_dead (by rwa [hlen]) (zero π₀ hπ₀ hπo)
          ((good π₀ hπ₀ S mS).mpr hgS)
          (dead π₀ hπ₀ hπo hD) _ (by rwa [hlen]) ?_ _)
        rw [hlen, hf0]; exact (h1.2 hZ).1 hjS
      · push Not at hZ
        obtain ⟨r, hr, t, ht⟩ := hZ
        set Z := (S.drop (S.length - 3)).drop r with hZdef
        have hZl : Z.length = 3 - r := by rw [hZdef, List.length_drop, List.length_drop]; omega
        have hCZ : S = S.take (S.length - 3 + r) ++ Z := by
          rw [hZdef, List.drop_drop]; exact (List.take_append_drop _ _).symm
        set C := S.take (S.length - 3 + r)
        obtain ⟨x, hx⟩ := ht
        rw [k1] at hx
        obtain ⟨hG, -⟩ := List.append_inj' (s₁ := x ++ Z) (t₁ := t :: S) (s₂ := G) (t₂ := o ::
          S) (by simpa using hx) (by simp)
        refine red π₀ hπ₀ hπo ?_
        have hm : S.map (π₀ ∘ e) = C.map (π₀ ∘ e) ++ Z.map (π₀ ∘ e) := by
          conv_lhs => rw [hCZ]
          exact List.map_append
        have hSm := hlen π₀
        have c1 := zero π₀ hπ₀ hπo
        have c2 := (good π₀ hπ₀ S mS).mpr hgS
        have c3 := dead π₀ hπ₀ hπo hD
        rw [hm] at hSm c1 c2 c3 ⊢
        rw [← hG, List.map_append]
        refine covers_repeat (by omega) c1 c2 (by rw [List.length_map]; omega)
          (by rw [List.length_map]; omega) c3 _
          (by omega) ?_ _
        rw [hSm, hf0]; exact h1.1.1 hjS
    · -- the type 0102010
      obtain ⟨a, b, d, hS⟩ := seven_of_dead hgS k3 hD hl
      have hd : a ≠ b ∧ a ≠ d ∧ b ≠ d := by
        rw [hS] at k3; exact seven_ne k3
      have ma : a ∈ G ++ o :: S := mS a (by simp [hS])
      have mb : b ∈ G ++ o :: S := mS b (by simp [hS])
      have md : d ∈ G ++ o :: S := mS d (by simp [hS])
      have ne : ∀ x ∈ S, e o ≠ e x := fun x hx h => k2 (he o mo x (mS x hx) h ▸ hx)
      have e1 : e a ≠ e b := fun h => hd.1 (he a ma b mb h)
      have e2 : e a ≠ e d := fun h => hd.2.1 (he a ma d md h)
      have e3 : e b ≠ e d := fun h => hd.2.2 (he b mb d md h)
      have oa := ne a (by simp [hS])
      have ob := ne b (by simp [hS])
      have od := ne d (by simp [hS])
      set π := nameFour (e o) (e a) (e b) with hπ
      have hi : Function.Injective π := fun v w h => nameFour_inj _ _ _ oa ob e1 v w h
      obtain ⟨p0, p1, p2, p3⟩ := nameFour_spec oa ob od e1 e2 e3
      have hSm : (S.map (π ∘ e)).map Fin.val = [1,2,1,3,1,2,1] := by
        rw [hS]
        simp only [List.map_cons, List.map_nil, Function.comp, hπ, p1, p2, p3]
        rfl
      obtain ⟨row, h1, h2⟩ := seven_fits (choices := choices) (n := n) feeInput (u := u) (z := c) hg
        hf.2 k1 k2
        (E := fun x => (π (e x)).val) (by
          intro x hx y hy h
          rw [k1] at hx hy
          exact inj π hi x hx y hy (Fin.ext h))
        (by rw [← hSm, List.map_map]; rfl) (by simp only [hπ, p0]; rfl)
      have hS7 : S.length = 7 := by rw [hS]; rfl
      rcases Nat.lt_or_ge j S.length with hjS | hjS
      · exact small (by rw [hf0]; exact h2.2 (by omega))
      refine red π hi p0 ?_
      rw [← List.take_append_drop (G.length - 4) G, List.map_append]
      have hk : ((G.drop (G.length - 4)).map (π ∘ e)).map Fin.val =
        (G.drop (G.length - 4)).map fun x => (π (e x)).val := by
        rw [List.map_map]; rfl
      refine covers_seven hSm ?_ _ (by rwa [hlen]) ?_ _
      · rw [hk]; exact ctx_keys _ (List.mem_map_of_mem (f := Prod.fst) h1)
      · rw [hk, hlen, hf0]
        have h3 : rowAt ctxRows ((G.drop (G.length - 4)).map fun x => (π (e x)).val) (j - S.length)
          =
            row.getD (min (j - S.length) 44) 0 := by
          obtain ⟨row', h4, h5⟩ := rowAt_spec (List.mem_map_of_mem (f := Prod.fst) h1)
            (j - S.length)
          rw [h5, show row' = row from ctx_unique _ h4 _ h1 rfl]
        rw [h3, hS7]
        exact h2.1 (by omega)
  · -- some letter can follow
    obtain ⟨w, hwS, hw⟩ : ∃ w ∈ S, Good (S ++ [w]) := by
      unfold Dead at hD; push Not at hD; exact hD
    rcases Nat.lt_or_ge 9 S.length with hl | hl
    · -- at least ten letters
      have hf0 := none (Or.inl (by omega))
      set Y := S.toFinset.filter fun a => Good (S ++ [a]) with hY
      set Y' := Y.image (π₀ ∘ e) with hY'
      have hYc : Y'.card = Y.card := by
        apply card_image_of_injOn
        intro a ha b hb
        exact inj π₀ hπ₀ a (mS a (List.mem_toFinset.mp (mem_filter.mp ha).1)) b
          (mS b (List.mem_toFinset.mp (mem_filter.mp hb).1))
      have hYg : ∀ a ∈ Y', a ≠ 0 ∧ Good (S.map (π₀ ∘ e) ++ [a]) := by
        intro a ha
        obtain ⟨b, hb, rfl⟩ := mem_image.mp ha
        obtain ⟨hb1, hb2⟩ := mem_filter.mp hb
        have hb1 := List.mem_toFinset.mp hb1
        exact ⟨fun h => zero π₀ hπ₀ hπo (h ▸ List.mem_map_of_mem hb1),
          (follow π₀ hπ₀ b hb1).mpr hb2⟩
      have hY1 : 1 ≤ Y.card := card_pos.mpr ⟨w, mem_filter.mpr ⟨List.mem_toFinset.mpr hwS, hw⟩⟩
      have long : ∀ row : List ℕ, Fits j S.length f row → (∀ i < 45, row.getD i 0 ≤ 400000000) →
          (∀ i < 45, D * row.getD i 0 ≤ if 2 ≤ i then Y.card *
            (fld (gapRows.getD i 0) 6 * nineGap) else 0) →
          (F ((G ++ o :: S).map e ++ [y]) j : ℝ) + f ≤ F (S.map e ++ [e o]) j := by
        intro row h1 h2 h3
        rcases Nat.lt_or_ge j S.length with hjS | hjS
        · exact small (h1.2 hjS)
        refine red π₀ hπ₀ hπo (covers_live (by rwa [hlen]) ((good π₀ hπ₀ S mS).mpr hgS)
          (zero π₀ hπ₀ hπo)
          (all π₀ hπ₀ hπo) _ Y' hYg (by rwa [hlen]) (h2 (min (j - S.length) 44) (by omega)) ?_ ?_ _)
        · rw [hlen, hYc]; exact h3 _ (by omega)
        · rw [hlen]; exact h1.1 hjS
      rcases Nat.eq_or_lt_of_le hY1 with h1 | h1
      · refine long oneRow (hf0 ▸ one_fits feeInput hgc hD hl h1.symm) oneRow_le fun i hi => ?_
        rw [← h1, one_mul]; exact (one_fee i hi).1
      · refine long liveRow (hf0 ▸ live_fits feeInput hgc hD (show 5 ≤ S.length by omega))
          live_small fun i hi => ?_
        refine (one_fee i hi).2.trans ?_
        split
        · exact Nat.mul_le_mul_right _ h1
        · exact le_rfl
    · -- at most nine letters
      obtain ⟨e₂, a1, a2, a3⟩ := cover loses_cover (fun k hk => (keys_name k hk).2.1) (S :=
        S.map (π₀ ∘ e)) (by rwa [hlen])
        ((good π₀ hπ₀ S mS).mpr hgS) (zero π₀ hπ₀ hπo) (card π₀ hπ₀) (List.mem_map_of_mem hwS)
        ((follow π₀ hπ₀ w hwS).mpr hw)
      have hin : ∀ w, w ∈ 0 :: S.map (π₀ ∘ e) := fun w => by
        by_cases h : w = 0
        · simp [h]
        · exact List.mem_cons_of_mem _ (all π₀ hπ₀ hπo w h)
      set π := e₂ ∘ π₀ with hπ
      have hi : Function.Injective π := fun v w h => hπ₀ (a2 _ (hin _) _ (hin _) h)
      have hp0 : π (e o) = 0 := by show e₂ (π₀ (e o)) = 0; rw [hπo, a1]
      rw [show (S.map (π₀ ∘ e)).map e₂ = S.map (π ∘ e) by rw [List.map_map]; rfl] at a3
      obtain ⟨b1, -, b3⟩ := keys_name _ a3
      have hkey : key S.length (enc (S.map (π ∘ e))) = (S.map (π ∘ e)).map Fin.val := by
        conv_lhs => rw [← hlen π]
        rw [key_eq, b1]
      have fin : (j < S.length → f ≤ 0) → (S.length ≤ j → f * D ≤
        feeAt S.length (enc (S.map (π ∘ e))) (j - S.length) *
          W (Fin 4) (j - S.length)) → (F ((G ++ o :: S).map e ++ [y]) j : ℝ) + f ≤
            F (S.map e ++ [e o]) j := by
        intro h1 h2
        rcases Nat.lt_or_ge j S.length with hjS | hjS
        · exact small (h1 hjS)
        refine red π hi hp0 (covers_listed a3 (by rwa [hlen]) ((good π hi S mS).mpr hgS)
          (zero π hi hp0)
          (all π hi hp0) _ (by rwa [hlen]) ?_ _)
        rw [hlen]; exact h2 hjS
      rcases Nat.lt_or_ge S.length 9 with h8 | h8
      · have hk := b3 (by rw [List.length_map, hlen]; omega)
        have hk' := hk
        rw [← keys_eq] at hk'
        rw [List.map_map] at hk hk'
        have hE : ∀ a ∈ S, ∀ b ∈ S, (Fin.val ∘ (π ∘ e)) a = (Fin.val ∘ (π ∘ e)) b → a = b :=
          fun a ha b hb h =>
          inj π hi a (mS a ha) b (mS b hb) (Fin.ext h)
        have at8 : ∀ i, feeAt S.length (enc (S.map (π ∘ e))) i =
          feeRow (S.map (Fin.val ∘ (π ∘ e))) i := by
          intro i
          unfold feeAt
          rw [show Nat.ble S.length 8 = true from Nat.ble_eq_true_of_le (by omega)]
          simp only
          rw [hkey, List.map_map]
        obtain ⟨r1, h1, h2⟩ := rowAt_spec hk (j - S.length)
        obtain ⟨r2, h3, h4⟩ := rowAt_spec hk' (j - S.length)
        have h5 := kept_fits (choices := choices) (n := n) feeInput (u := u) (z := c) hcS hD hE h1
        have h6 := received_fits feeInput (received_cases (choices := choices) (n := n) hq u c) hE
          h3
        refine fin (fun h => add_nonpos (h5.2 h) (h6.2 h)) fun h => ?_
        rw [at8]
        unfold feeRow
        rw [h2, h4]
        exact fits_add h5 h6 h
      · have hf0 := none (Or.inl h8)
        have h1 := live_fits (choices := choices) (n := n) feeInput hgc hD (show 5 ≤
          S.length by omega)
        rw [← hf0] at h1
        refine fin h1.2 fun h => ?_
        have at9 : feeAt S.length (enc (S.map (π ∘ e))) (j - S.length) =
          liveRow.getD (min (j - S.length) 44) 0 := by
          unfold feeAt
          cases hb : Nat.ble S.length 8 with
          | true => have := Nat.le_of_ble_eq_true hb; omega
          | false => rfl
        rw [at9]; exact h1.1 h

end Edge

/-- **Four letters.** -/
theorem countFrom_four {α : Type} {choices : List α → Finset α} {n : ℕ}
    (hc : ∀ u : List α, u.length < n → (choices u).card = 4) :
    F ([] : List (Fin 4)) n ≤ countFrom choices [] n := by
  have hq : Fintype.card (Fin 4) = 4 := Fintype.card_fin 4
  rcases isEmpty_or_nonempty α with hα | hα
  · obtain rfl : n = 0 := by
      by_contra hn
      have h1 := hc [] (by simp; omega)
      have h2 : choices [] = ∅ := eq_empty_of_isEmpty _
      rw [h2, card_empty] at h1; omega
    have hgn : ∀ γ : Type, Good ([] : List γ) := fun γ => by
      rw [good_iff]; rintro s p ⟨h, h', -⟩; simp at h'; omega
    rw [F_zero, if_pos (hgn _)]
    unfold countFrom
    apply card_pos.mpr
    exact ⟨[], mem_filter.mpr ⟨mem_continuations.mpr
      ⟨rfl, by intro u a v h; simp at h⟩, by simpa using hgn α⟩⟩
  refine countFrom_of_weights (β := Fin 4) (by omega) (by simpa [hq] using hc) (payers theta)
    (share theta)
    (fun w => (Pot (Fin 4) (n - w.length) w : ℝ)) (fun _ _ => le_rfl) (payers_prefix hq theta)
    (fun w _ v _ => share_nonneg theta_mem w v) (fun w _ => (sum_share theta w).ge) ?_ ?_ ?_
  · intro u _ _ _ c _ h
    exact (feeOf_not_fresh (payers_fresh hq theta) h).le
  · intro u _ hu _ c _ h
    rw [fee_eq]
    refine fee_ineq hu (by rwa [hq] at h) fun hb => ?_
    rw [← fee_eq, feeOf_bad (payers_prefix hq theta) hb]
  · intro u _ hu _
    exact exchange_of_words hu fun S hS _ y _ o ho => exchange_all hS ho y _

/-! ## Statements for `q ≥ 4` -/

variable {α : Type}

/-- **Lists that depend on the whole past**, with `q ≥ 4` letters each. -/
theorem adaptive_four (q : ℕ) (hq : 4 ≤ q) (n : ℕ) (choices : List α → Finset α)
    (h : ∀ u : List α, u.length < n → (choices u).card = q) :
    wordCount q n ≤ countFrom choices [] n := by
  rcases Nat.eq_or_lt_of_le hq with rfl | hq
  · rw [wordCount_eq]; exact countFrom_four h
  · exact adaptive q hq n choices h

/-- **Fixed lists**, with `q ≥ 4` letters each. -/
theorem lists_four (q : ℕ) (hq : 4 ≤ q) (n : ℕ) (L : Fin n → Finset α) (hL : ∀ i, (L i).card = q) :
    wordCount q n ≤ listCount L := by
  let choices : List α → Finset α := fun u => if h : u.length < n then L ⟨u.length, h⟩ else ∅
  refine (adaptive_four q hq n choices
    (fun u hu => by simp only [choices, dif_pos hu]; exact hL _)).trans ?_
  unfold countFrom listCount
  refine le_trans (card_le_card (t := (univ.filter
    (fun w : (i : Fin n) → ↥(L i) => SquareFree (fun i => (w i).val))).image
      (fun w => List.ofFn (fun i => (w i).val))) ?_) card_image_le
  intro v hv
  obtain ⟨h1, h2⟩ := mem_filter.mp hv
  obtain ⟨rfl, h4⟩ := mem_continuations.mp h1
  have h5 : ∀ i : Fin v.length, v.get i ∈ L i := by
    intro i
    have := h4 (v.take i) (v.get i) (v.drop (i+1)) (by simp)
    simpa [choices] using this
  rw [mem_image]
  refine ⟨fun i => ⟨v.get i, h5 i⟩, mem_filter.mpr ⟨mem_univ _, (squareFree_iff _).mpr ?_⟩,
    List.ofFn_get v⟩
  simp only
  rw [List.ofFn_get]; simpa using h2

end LargeLists
