import OMAStatements.S_arxiv_2609_13346
import Mathlib

open OMA.S_arxiv_2609_13346 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2609_13346.main := by
  intro d _ L A γ ξ _ _
  simp only [measurementDerivative, measurementAdjoint, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_sub,
    Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
  have h1 : (A * (ξ * L.conjTranspose)).trace = (L.conjTranspose * A * ξ).trace := by
    rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
  have h2 : (A * (L * ξ)).trace = (A * L * ξ).trace := by
    rw [Matrix.mul_assoc]
  rw [h1, h2]
  ring
