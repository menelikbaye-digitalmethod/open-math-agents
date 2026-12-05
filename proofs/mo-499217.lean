import OMAStatements.S_mo_499217
import Mathlib

namespace OMA.P_mo_499217

open OMA.S_mo_499217
open Matrix
open scoped BigOperators

theorem circulant_smul {n : ℕ} {B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (h : Circulant B) (c : ℝ) : Circulant (c • B) := by
  obtain ⟨row, hrow⟩ := h
  exact ⟨fun i => c * row i, fun i j => by simp [Matrix.smul_apply, hrow, smul_eq_mul]⟩

theorem skewCirculant_smul {n : ℕ} {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (h : SkewCirculant A) (c : ℝ) : SkewCirculant (c • A) := by
  obtain ⟨row, hrow⟩ := h
  refine ⟨fun i => c * row i, fun i j => ?_⟩
  by_cases hij : i ≤ j <;> simp [Matrix.smul_apply, hrow, smul_eq_mul, hij]

theorem objective_pos {n : ℕ} {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hA : A.PosDef) : 0 < objective A := by
  have hone : (fun _ : Fin (n + 1) => (1 : ℝ)) ≠ 0 := by
    intro h
    have he := congrFun h (0 : Fin (n + 1))
    norm_num at he
  have hsum : 0 < ∑ i, ∑ j, A i j := by
    simpa [dotProduct, Matrix.mulVec] using hA.dotProduct_mulVec_pos hone
  exact div_pos hsum (by positivity)

theorem objective_smul {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (c : ℝ) : objective (c • A) = c * objective A := by
  unfold objective
  rw [← mul_div_assoc]
  simp only [Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]

theorem saturation {n : ℕ} (A B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (h : Feasible A B)
    (optimal : ∀ A' B' : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ, Feasible A' B' → objective A ≤ objective A') :
    (B⁻¹).trace = (n + 1 : ℕ) := by
  obtain ⟨hA, hB, hAB, hpos, htrace⟩ := h
  apply le_antisymm htrace
  by_contra! hlt
  have hdim : 0 < ((n + 1 : ℕ) : ℝ) := by positivity
  have ht : 0 < (B⁻¹).trace := hpos.inv.trace_pos
  let c : ℝ := (B⁻¹).trace / (n + 1 : ℕ)
  have hc : 0 < c := div_pos ht hdim
  have hc_lt : c < 1 := (div_lt_one hdim).2 hlt
  let _ : Invertible c := invertibleOfNonzero hc.ne'
  have hscaled : ((c • B)⁻¹).trace = (n + 1 : ℕ) := by
    rw [Matrix.inv_smul B c (B.isUnit_iff_isUnit_det.mp hpos.isUnit),
      Matrix.trace_smul, invOf_eq_inv, smul_eq_mul]
    change ((B⁻¹).trace / ((n + 1 : ℕ) : ℝ))⁻¹ * (B⁻¹).trace = _
    field_simp [ht.ne', hdim.ne']
  have hnew : Feasible (c • A) (c • B) :=
    ⟨skewCirculant_smul hA c, circulant_smul hB c,
      by rw [← smul_sub]; exact hAB.smul hc.le, hpos.smul hc, hscaled.le⟩
  have hApos : A.PosDef := by
    simpa [add_comm B (A - B)] using hpos.add_posSemidef hAB
  have himproved : objective (c • A) < objective A := by
    rw [objective_smul]
    simpa using mul_lt_mul_of_pos_right hc_lt (objective_pos hApos)
  exact (not_lt_of_ge (optimal _ _ hnew)) himproved

end OMA.P_mo_499217

theorem OMA.solution : type_of% @OMA.S_mo_499217.main := by
  exact OMA.P_mo_499217.saturation
