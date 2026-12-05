import Mathlib

/-! # An entry-wise matrix 1/2-norm
https://mathoverflow.net/questions/498613
-/
namespace OMA.S_mo_498613

noncomputable def Z {n : ℕ} {K : Type*} [Norm K] (A : Matrix (Fin n) (Fin n) K) : ℝ :=
  ∑ i, ∑ j, Real.sqrt ‖A i j‖

noncomputable def entryLp {n : ℕ} {K : Type*} [Norm K] (p : ℝ) (A : Matrix (Fin n) (Fin n) K) : ℝ :=
  (∑ i, ∑ j, ‖A i j‖ ^ p) ^ (1 / p)

theorem main : ∀ (K : Type*) [RCLike K] (n : ℕ) [NeZero n]
    (A B : Matrix (Fin n) (Fin n) K) (c : K),
    Z A = Real.sqrt (entryLp (1 / 2) A) ∧
    Z (A + B) ≤ Z A + Z B ∧
    Z (c • A) = Real.sqrt ‖c‖ * Z A ∧
    Z (A * B) ≤ Z A * Z B ∧
    (IsUnit A.det → (n : ℝ) ≤ Z A * Z A⁻¹) := by sorry

end OMA.S_mo_498613
