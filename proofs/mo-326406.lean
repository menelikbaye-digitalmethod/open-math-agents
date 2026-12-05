import OMAStatements.S_mo_326406
import Mathlib

open DihedralGroup in
theorem OMA.solution : type_of% @OMA.S_mo_326406.main := by
  refine ⟨DihedralGroup 4 × Multiplicative (ZMod 2), inferInstance, inferInstance, inferInstance,
    {(r 0, Multiplicative.ofAdd 0), (r 0, Multiplicative.ofAdd 1), (r 1, Multiplicative.ofAdd 0),
      (r 3, Multiplicative.ofAdd 0), (sr 0, Multiplicative.ofAdd 0), (sr 2, Multiplicative.ofAdd 1)},
    2, by norm_num, ?_, by decide, by decide, by decide, ?_⟩
  · rw [Fintype.card_prod, DihedralGroup.card]; rfl
  · exact ⟨(r 1, 1), (sr 0, 1), by decide⟩

