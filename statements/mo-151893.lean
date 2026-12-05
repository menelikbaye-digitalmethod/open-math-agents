import Mathlib

/-!
# Energy barriers between Hadamard matrices

Source: https://mathoverflow.net/questions/151893
Credit: @harryxo

For a real orthogonal matrix U of size n, the question defines the energy
E(U) = n² − √n ∑ᵢⱼ |Uᵢⱼ|. It asks whether the Givens-rotation bound
(2 − √2)n is sharp or whether a continuous orthogonal path between
distinct normalized Hadamard matrices can have a smaller maximum energy.

`main` asserts the second alternative. A disproof would show that every
such path reaches at least the stated bound whenever its endpoints are
distinct normalized Hadamard matrices.

Formalization notes:
* A normalized Hadamard matrix is orthogonal and has every entry of
  magnitude 1/√n, as the source clarifies in the comments.
* A path is defined on the real unit interval, with continuity and
  orthogonality required there.
* A uniform upper bound strictly below the Givens value says that the
  path maximum is strictly below it. The continuous energy attains its
  maximum on the compact interval, so this matches the comparison with
  the infimum over path barriers.
-/

namespace OMA.S_mo_151893

open scoped Matrix

abbrev RealMatrix (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

def NormalizedHadamard {n : ℕ} (U : RealMatrix n) : Prop :=
  U * Uᵀ = 1 ∧ ∀ i j, |U i j| = (Real.sqrt (n : ℝ))⁻¹

noncomputable def energy {n : ℕ} (U : RealMatrix n) : ℝ :=
  (n : ℝ)^2 - Real.sqrt (n : ℝ) * ∑ i, ∑ j, |U i j|

theorem main :
    ∃ (n : ℕ) (U : ℝ → RealMatrix n) (b : ℝ),
      0 < n ∧ ContinuousOn U (Set.Icc 0 1) ∧
      NormalizedHadamard (U 0) ∧ NormalizedHadamard (U 1) ∧ U 0 ≠ U 1 ∧
      b < (2 - Real.sqrt 2) * (n : ℝ) ∧
      ∀ t ∈ Set.Icc 0 1, U t * (U t)ᵀ = 1 ∧ energy (U t) ≤ b := by
  sorry

end OMA.S_mo_151893
