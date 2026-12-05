import OMAStatements.S_mo_397175
import Mathlib

namespace OMA.P_mo_397175

open OMA.S_mo_397175

lemma continuous_tensorPower (d k : ℕ) :
    Continuous fun V : unitaries d => tensorPower k V.val := by
  refine continuous_pi fun a => continuous_pi fun b => ?_
  simp only [tensorPower]
  exact continuous_finset_prod _ fun r _ =>
    (continuous_apply _).comp ((continuous_apply _).comp continuous_subtype_val)

end OMA.P_mo_397175

open OMA.P_mo_397175 in
theorem OMA.solution : type_of% @OMA.S_mo_397175.main := by
  intro d k A D hD hSW
  constructor
  · intro h
    apply hSW.1
    intro V
    have hc := continuous_tensorPower d k
    have hcl : IsClosed {V : OMA.S_mo_397175.unitaries d |
        A * OMA.S_mo_397175.tensorPower k V.val = OMA.S_mo_397175.tensorPower k V.val * A} :=
      isClosed_eq (continuous_const.matrix_mul hc) (hc.matrix_mul continuous_const)
    have hsub : closure D ⊆ _ := hcl.closure_subset_iff.2 fun W hW => (h W hW : _)
    exact hsub (hD.closure_eq ▸ Set.mem_univ V)
  · intro h V _
    exact hSW.2 h V
