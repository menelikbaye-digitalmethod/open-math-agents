import OMAStatements.S_mo_289985
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

open OMA.S_mo_289985 Mathlib.Tactic Polynomial Complex

/-!
# Counterexample to MO289985's main general implication

Source: https://mathoverflow.net/questions/289985
Question and separate special-case answer by Ludwig (2018, CC BY-SA 3.0).

Take G = A = I₂, B = [[0, 1], [-1, 0]], and
P(e^(iθ)) = diag(1 + cos θ / 2, 1 - cos θ / 2).
The corresponding rational entries are 1 ± (z + z⁻¹) / 4.
Both eigenvalues of P are at least 1/2. Its commutator with B is
cos θ times [[0, 1], [1, 0]], so every constant matrix test has integral
zero, although this matrix is nonzero at θ = 0.

The source's affirmative answer for P = p M concerns a separate restricted
case, and is not contradicted. This submission addresses the main general
question. No claim of first-ever mathematical or Lean priority is made.
-/

namespace OMA.S_mo_289985

open scoped ComplexOrder

private def identityFamily : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun _ => 1

private noncomputable def positiveFamily (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal ![((1 + Real.cos θ / 2 : ℝ) : ℂ), ((1 - Real.cos θ / 2 : ℝ) : ℂ)]

private def skewMatrix : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; -1, 0]

private def swapMatrix : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

private theorem rational_affine_cos (a b : ℂ) :
    ∃ p q : Polynomial ℂ,
      (∀ θ : ℝ, q.eval (circlePoint θ) ≠ 0) ∧
      ∀ θ : ℝ, a + b * (Real.cos θ : ℂ) =
        p.eval (circlePoint θ) / q.eval (circlePoint θ) := by
  refine ⟨C (2 * a) * X +
    C b * (X ^ 2 + 1), C 2 * X, ?_, ?_⟩
  · intro θ
    simp [circlePoint, exp_ne_zero]
  · intro θ
    have hz : circlePoint θ ≠ 0 := exp_ne_zero _
    have hc : 2 * (Real.cos θ : ℂ) = circlePoint θ + (circlePoint θ)⁻¹ := by
      simpa only [circlePoint, ofReal_cos, neg_mul, exp_neg]
        using two_cos (θ : ℂ)
    simp only [eval_add, eval_mul, eval_C,
      eval_X, eval_pow, eval_one]
    apply (eq_div_iff (mul_ne_zero (by norm_num) hz)).mpr
    have hcz := congrArg (fun z : ℂ => z * circlePoint θ) hc
    rw [add_mul, inv_mul_cancel₀ hz] at hcz
    linear_combination b * hcz

private theorem identity_rational : RationalOnCircle identityFamily := by
  intro i j
  refine ⟨C ((1 : Matrix (Fin 2) (Fin 2) ℂ) i j), 1, ?_, ?_⟩
  · intro θ
    simp
  · intro θ
    simp [identityFamily]

private theorem positive_rational : RationalOnCircle positiveFamily := by
  intro i j
  by_cases hij : i = j
  · subst j
    fin_cases i
    · obtain ⟨p, q, hq, h⟩ := rational_affine_cos 1 (1 / 2)
      refine ⟨p, q, hq, fun θ => ?_⟩
      simpa [positiveFamily, div_eq_mul_inv, mul_comm] using h θ
    · obtain ⟨p, q, hq, h⟩ := rational_affine_cos 1 (-(1 / 2))
      refine ⟨p, q, hq, fun θ => ?_⟩
      simpa [positiveFamily, sub_eq_add_neg, div_eq_mul_inv, mul_comm] using h θ
  · refine ⟨0, 1, ?_, ?_⟩
    · intro θ
      simp
    · intro θ
      simp [positiveFamily, hij]

private theorem positive_posDef (θ : ℝ) : (positiveFamily θ).PosDef := by
  apply Matrix.PosDef.diagonal
  intro i
  have hlow := Real.neg_one_le_cos θ
  have hupp := Real.cos_le_one θ
  fin_cases i
  · change (0 : ℂ) < ((1 + Real.cos θ / 2 : ℝ) : ℂ)
    exact zero_lt_real.mpr (by linarith)
  · change (0 : ℂ) < ((1 - Real.cos θ / 2 : ℝ) : ℂ)
    exact zero_lt_real.mpr (by linarith)

private theorem delta_eq (θ : ℝ) :
    delta positiveFamily 1 skewMatrix θ = (Real.cos θ : ℂ) • swapMatrix := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [delta, positiveFamily, skewMatrix, swapMatrix, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.conjTranspose_apply] <;> ring

private theorem pairing_zero (X : Matrix (Fin 2) (Fin 2) ℂ) :
    pairing identityFamily positiveFamily 1 skewMatrix X = 0 := by
  have hi : (∫ θ in (-Real.pi)..Real.pi, (Real.cos θ : ℂ)) = 0 := by
    rw [intervalIntegral.integral_ofReal, integral_cos]
    simp
  unfold pairing
  simp only [identityFamily, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one,
    delta_eq, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  rw [intervalIntegral.integral_mul_const, hi]
  simp

end OMA.S_mo_289985

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_289985.main) := by
  intro h
  have hz := h 2 2 (by decide) (by decide)
    identityFamily positiveFamily 1
    skewMatrix identity_rational
    positive_rational (fun _ => by
      intro v w h
      simpa [identityFamily] using h)
    positive_posDef (fun X _ => pairing_zero X) 0
  have he := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 1) hz
  simp [identityFamily, delta_eq,
    swapMatrix] at he
