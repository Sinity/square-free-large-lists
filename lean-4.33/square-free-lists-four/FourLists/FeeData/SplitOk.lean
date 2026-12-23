module

public import FourLists.CheckFee

/-! # The fee rows cover the shares after `0102010`, checked by the kernel in eight parts -/

@[expose] public section

namespace LargeLists.Check.Data

set_option maxRecDepth 100000
set_option Elab.async false -- one computation at a time, to save memory

/-- The check for the entries `11 i` to `11 i + 10` of the table. -/
def partOk (i : Nat) : Bool :=
  ((Split.table.drop (11*i)).take 11).all fun x => splitOk recvRows x.1 x.2

theorem part_ok0 : partOk 0 = true := by decide +kernel

theorem part_ok1 : partOk 1 = true := by decide +kernel

theorem part_ok2 : partOk 2 = true := by decide +kernel

theorem part_ok3 : partOk 3 = true := by decide +kernel

theorem part_ok4 : partOk 4 = true := by decide +kernel

theorem part_ok5 : partOk 5 = true := by decide +kernel

theorem part_ok6 : partOk 6 = true := by decide +kernel

theorem part_ok7 : partOk 7 = true := by decide +kernel

theorem table_length : Split.table.length = 88 := by decide +kernel

theorem split_ok : (Split.table.all fun x => splitOk recvRows x.1 x.2) = true := by
  have h : ∀ i < 8, partOk i = true
    | 0, _ => part_ok0
    | 1, _ => part_ok1
    | 2, _ => part_ok2
    | 3, _ => part_ok3
    | 4, _ => part_ok4
    | 5, _ => part_ok5
    | 6, _ => part_ok6
    | 7, _ => part_ok7
  rw [List.all_eq_true]
  intro x hx
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
  have hj' : j < 88 := table_length ▸ hj
  refine List.all_eq_true.mp (h (j/11) (by omega)) _ (List.mem_iff_getElem?.mpr ⟨j%11, ?_⟩)
  rw [List.getElem?_take_of_lt (Nat.mod_lt _ (by decide)), List.getElem?_drop, Nat.div_add_mod,
    List.getElem?_eq_getElem hj]

end LargeLists.Check.Data
