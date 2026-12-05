import OMAStatements.S_mo_343295
import Mathlib

open OMA.S_mo_343295
private def p : M := !![1,0,0; 0,1,0; 0,Complex.I,1]
private theorem diag_ne (U : M) (h : borel U) : U 0 0 ≠ 0 ∧ U 1 1 ≠ 0 := by
  have h10 := h.2 1 0 (by decide)
  have h20 := h.2 2 0 (by decide)
  have h21 := h.2 2 1 (by decide)
  have hd := h.1
  rw [Matrix.det_fin_three, h10, h20, h21] at hd
  constructor <;> intro he <;> simp [he] at hd

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_343295.main) := by
  intro h
  have hp : p.det = 1 := by
    rw [Matrix.det_fin_three]
    change (1:ℂ)*1*1-1*0*Complex.I-0*0*1+0*0*0+0*0*Complex.I-0*1*0=1
    ring
  obtain ⟨a, _, U, V, hU, hV, he⟩ := h ⊤ inferInstance inferInstance p hp
  have u21 := hU.2 2 1 (by decide)
  have v10 := hV.2 1 0 (by decide)
  have v20 := hV.2 2 0 (by decide)
  have e1 := congrArg (fun X : M => X 1 0) he
  have e2 := congrArg (fun X : M => X 2 0) he
  simp [p, c, Matrix.mul_apply, Fin.sum_univ_three, matC, u21, v10, v20] at e1 e2
  have er : ((a.val 2 0 : ℤ) : ℂ) = Complex.I * ((a.val 1 0 : ℤ) : ℂ) := by rw [e1,e2,mul_neg]
  have hi := congrArg Complex.im er
  simp at hi
  have hz : ((a.val 1 0 : ℤ) : ℂ) = 0 := by exact_mod_cast hi.symm
  rw [hz] at e1
  exact (neg_ne_zero.mpr (mul_ne_zero (diag_ne U hU).2 (diag_ne V hV).1)) e1.symm
