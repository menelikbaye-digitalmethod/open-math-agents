import OMAStatements.S_mo_259828
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
The range condition added to MathOverflow question259828 still permits a
counterexample. Use the three columns (1,0), (0,1), (1,1), the scalar
positive weights 1,1,6, and Q = [[2,1],[1,2]]. The common range witness is
the one-by-one identity matrix. The equation forces any solution to be
[[1,2],[2,1]], which is not positive definite.

Noah Stein gave the source answer for the earlier version without the
range condition. The present example satisfies that added condition.
Source: https://mathoverflow.net/questions/259828/on-the-solvability-of-a-matrix-equation
-/

open scoped MatrixOrder

namespace OMA.S_mo_259828

private lemma inverse_sqrt_entry_sq (M : Matrix (Fin 1) (Fin 1) ℝ)
    (hM : M.PosSemidef) : ((CFC.sqrt M)⁻¹ 0 0) ^ 2 = (M 0 0)⁻¹ := by
  have hs : (CFC.sqrt M) ^ 2 = M := CFC.sq_sqrt M hM.nonneg
  have hi : ((CFC.sqrt M)⁻¹) ^ 2 = M⁻¹ := by rw [Matrix.inv_pow', hs]
  have he := congrArg (fun A : Matrix (Fin 1) (Fin 1) ℝ => A 0 0) hi
  simpa [pow_two, Matrix.mul_apply, Fin.sum_univ_one, Ring.inverse_eq_inv] using he

private lemma summand_entry {n : ℕ} (C : Matrix (Fin n) (Fin 1) ℝ)
    (p : ℝ) (X : Matrix (Fin n) (Fin n) ℝ) (hX : X.PosSemidef)
    (i j : Fin n) :
    summand C (Matrix.diagonal (fun _ => p)) X i j =
      C i 0 * C j 0 * (p * ((C.transpose * X * C) 0 0)⁻¹) := by
  have hM : (C.transpose * X * C).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hX.conjTranspose_mul_mul_same C
  have hs := inverse_sqrt_entry_sq _ hM
  conv_lhs => simp only [summand, Matrix.mul_apply, Fin.sum_univ_one,
    Matrix.transpose_apply, Matrix.diagonal_apply, ite_true]
  rw [← hs]
  ring

private def columns : Fin 3 → Matrix (Fin 2) (Fin 1) ℝ :=
  ![!![1; 0], !![0; 1], !![1; 1]]

private def weights : Fin 3 → Matrix (Fin 1) (Fin 1) ℝ :=
  fun i => Matrix.diagonal (fun _ => (![1, 1, 6] : Fin 3 → ℝ) i)

private def rhs : Matrix (Fin 2) (Fin 2) ℝ := !![2, 1; 1, 2]

private lemma columns_injective : ∀ i, Function.Injective (columns i).mulVec := by
  intro i v w h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  ext j
  fin_cases j
  fin_cases i <;>
    simp [columns, Matrix.mulVec, dotProduct] at h0 h1 ⊢ <;> assumption

private lemma columns_surjective :
    Function.Surjective (fun v : Fin 3 → Fin 1 → ℝ => ∑ i, (columns i).mulVec (v i)) := by
  intro v
  refine ⟨fun i _ => (![v 0, v 1, 0] : Fin 3 → ℝ) i, ?_⟩
  ext j
  fin_cases j <;>
    simp [columns, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

private lemma weights_posDef : ∀ i, (weights i).PosDef := by
  intro i
  apply Matrix.PosDef.diagonal
  intro j
  fin_cases i <;> norm_num [weights]

private lemma rhs_posDef : rhs.PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [rhs, Matrix.conjTranspose_apply]
  · intro v hv
    simp only [rhs, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
    simp
    by_cases h0 : v 0 = 0
    · have h1 : v 1 ≠ 0 := by
        intro h1
        apply hv
        ext i
        fin_cases i <;> simp [h0, h1]
      simp only [h0, mul_zero, zero_add, zero_mul]
      nlinarith [sq_pos_of_ne_zero h1]
    · nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (v 0 + v 1), sq_nonneg (v 1)]

private lemma rhs_in_range :
    ∃ A : Matrix (Fin 1) (Fin 1) ℝ,
      ∑ i, columns i * A * (columns i).transpose = rhs := by
  refine ⟨1, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [columns, rhs, Matrix.mul_apply, Matrix.vecMul, Matrix.vecHead,
      Matrix.vecTail, dotProduct, Fin.sum_univ_succ]

private lemma no_solution (X : Matrix (Fin 2) (Fin 2) ℝ) (hX : X.PosDef) :
    ∑ i, summand (columns i) (weights i) X ≠ rhs := by
  intro heq
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 0) heq
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 1) heq
  have h11 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 1 1) heq
  simp only [weights, Matrix.sum_apply, summand_entry _ _ _ hX.posSemidef,
    Fin.sum_univ_succ] at h00 h01 h11
  simp [columns, rhs, Matrix.mul_apply, Fin.sum_univ_succ] at h00 h01 h11
  have hx : X 0 0 = 1 := by
    have hne : X 0 0 ≠ 0 := ne_of_gt hX.diag_pos
    have hh := mul_inv_cancel₀ hne
    nlinarith
  have hy : X 1 1 = 1 := by
    have hne : X 1 1 ≠ 0 := ne_of_gt hX.diag_pos
    have hh := mul_inv_cancel₀ hne
    nlinarith
  have hsum : X 0 0 + X 1 0 + (X 0 1 + X 1 1) = 6 := by
    have hsne : X 0 0 + X 1 0 + (X 0 1 + X 1 1) ≠ 0 := by
      intro hz
      simp [hz] at h01
    have hh := mul_inv_cancel₀ hsne
    nlinarith
  have hneg := hX.dotProduct_mulVec_pos (x := ![1, -1]) (by
    intro h
    have hh := congrFun h 0
    norm_num at hh)
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ] at hneg
  linarith

end OMA.S_mo_259828

open OMA.S_mo_259828

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_259828.main) := by
  intro h
  obtain ⟨X, hX, hEq⟩ := h 3 2 1 (by decide) (by decide) (by decide)
    columns weights rhs columns_injective columns_surjective weights_posDef rhs_posDef rhs_in_range
  exact no_solution X hX hEq
