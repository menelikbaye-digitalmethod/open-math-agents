import OMAStatements.S_mo_255273
import Mathlib
open MeasureTheory
open OMA.S_mo_255273
theorem OMA.solution : type_of% @OMA.S_mo_255273.main := by
  intro σ hmass hsupp h
  obtain ⟨C, hC, hbound⟩ := h
  have hn : nodes.card = 24 := by decide
  have hb : hessianBound (fun _ : E => (1 : ℝ)) = 0 := by
    simp [hessianBound]
  have he := hbound (fun _ : E => (1 : ℝ)) contDiff_const
  simp only [integral_const, smul_eq_mul, mul_one, Finset.sum_const,
    nsmul_eq_mul, hn, hb, mul_zero, hmass] at he
  norm_num at he
  linarith [Real.pi_lt_four]
