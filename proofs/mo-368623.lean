import OMAStatements.S_mo_368623
import Mathlib

/-!
# MO 368623: nonnegative matrices with large norm ratio (claim is true)

Statement. For every real C > 0 there is a 4 x 4 real matrix A with nonnegative entries such that
||A^2|| = 1 and C * ||A^2||^(1/2) < ||A^3||^(1/3). Here ||.|| is the operator norm for the vector
sup norm, so ||M|| is the largest absolute row sum of M.

Proof. Fix C > 0 and put t = C^3 + 1 > 0. Let A be the block matrix that swaps the first two
coordinates with weights t and 1/t and fixes the last two coordinates:

    A = [[0, t, 0, 0], [1/t, 0, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]].

1. Nonnegativity: every entry of A is 0, 1 or a positive number (t or 1/t), so all entries are nonnegative.
2. A^2 = I: on the first two coordinates [[0, t], [1/t, 0]]^2 = [[1, 0], [0, 1]], since t * (1/t) = 1,
   and the last two coordinates are identity blocks. So ||A^2|| = ||I|| = 1.
3. A^3 = A^2 A = A, so ||A^3|| = ||A||.
4. Lower bound for ||A||: the largest absolute row sum is at least the absolute value of the
   entry (0, 1), which is t. So ||A|| >= t = C^3 + 1 > C^3.
5. The inequality: with ||A^2|| = 1 the left side is C * 1 = C, and the right side is ||A||^(1/3).
   Since C > 0, C < ||A||^(1/3) is equivalent to C^3 < ||A||, which holds by step 4.
-/

namespace OMA.S_mo_368623

open scoped Matrix.Norms.Operator

/-- Each entry is bounded by its row sum and hence by the operator norm. -/
lemma entry_le (A : Matrix (Fin 4) (Fin 4) ℝ) (i j : Fin 4) : ‖A i j‖ ≤ ‖A‖ := by
  change (‖A i j‖₊ : ℝ) ≤ (‖A‖₊ : ℝ)
  apply NNReal.coe_le_coe.mpr
  rw [Matrix.linfty_opNNNorm_def]
  exact (Finset.single_le_sum (fun _ _ => bot_le) (Finset.mem_univ j)).trans
    (Finset.le_sup (f := fun l => ∑ k, ‖A l k‖₊) (Finset.mem_univ i))

/-- The witness matrix of steps 1 to 3: swap the first two coordinates with weights t and 1/t,
and fix the last two coordinates. -/
noncomputable def witness (t : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, t, 0, 0; t⁻¹, 0, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]

/-- Step 1: for t > 0 all entries of the witness matrix are nonnegative. -/
lemma witness_nonneg {t : ℝ} (ht : 0 < t) : ∀ i j, 0 ≤ witness t i j := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [witness, ht.le]

/-- Step 2: for t > 0 the square of the witness matrix is the identity, since t * t⁻¹ = 1
on the swapped block and the other block is already the identity. -/
lemma witness_sq {t : ℝ} (ht : 0 < t) : witness t ^ 2 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [witness, sq, Matrix.mul_apply, Fin.sum_univ_succ, ht.ne']

end OMA.S_mo_368623

open scoped Matrix.Norms.Operator in
open OMA.S_mo_368623 in
/-- Steps 3 to 5: the witness matrix with t = C^3 + 1 satisfies the inequality. -/
theorem OMA.solution : type_of% @OMA.S_mo_368623.main := by
  intro C hC
  -- Step 0: choose t = C^3 + 1, which is positive.
  let t := C^3 + 1
  have ht : 0 < t := by dsimp [t]; positivity
  -- The witness matrix has nonnegative entries and ||A^2|| = ||I|| = 1 (steps 1 and 2).
  refine ⟨witness t, witness_nonneg ht, by rw [witness_sq ht, norm_one], ?_⟩
  -- Step 3: A^3 = A^2 A = A, so the right side is ||A||^(1/3).
  -- Simplify the inequality to C < ||A||^(1/3), which is C^3 < ||A|| since C > 0.
  rw [pow_succ (witness t) 2, witness_sq ht, one_mul, norm_one, Real.one_rpow, mul_one, one_div,
    Real.lt_rpow_inv_iff_of_pos hC.le (norm_nonneg _) (by norm_num)]
  -- Step 4: the entry (0, 1) of the witness matrix is t, and it is bounded by the norm.
  have bound := entry_le (witness t) 0 1
  change ‖t‖ ≤ ‖witness t‖ at bound
  rw [Real.norm_eq_abs, abs_of_pos ht] at bound
  -- Step 5: t = C^3 + 1 > C^3, so C^3 < ||A||.
  norm_num at *
  linarith [show C^3 < t by dsimp [t]; linarith]
