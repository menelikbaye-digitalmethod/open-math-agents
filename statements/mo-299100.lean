import Mathlib

/-!
# Eigenvalues of a special sum of Hermitian matrices

Source: https://mathoverflow.net/questions/299100
Credit: @harryxo

For a positive definite matrix `A` and a positive real diagonal matrix `D`, the question
asks how the eigenvalues of `A + ADA` depend on those of `A` and on the entries of `D`.

`main` gives a bound at each position in the decreasing eigenvalue list. If `λ` is the
corresponding eigenvalue of `A`, the lower and upper endpoints are `λ + d_min * λ²`
and `λ + d_max * λ²`. A disproof would give data violating this bound.

Formalization notes:
* The matrices are complex Hermitian matrices of every positive size. The diagonal of `D`
  is supplied as a real vector with strictly positive entries.
* `orderedEigenvalues` uses Mathlib's decreasing eigenvalue list, with multiplicities.
* The two extremal entries of `D` are the infimum and supremum of the finite nonempty
  family of diagonal entries.
-/

namespace OMA.S_mo_299100

open scoped ComplexOrder

noncomputable def augmented {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (d : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℂ :=
  A + A * Matrix.diagonal (fun i => (d i : ℂ)) * A

noncomputable def orderedEigenvalues {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) : Fin n → ℝ :=
  (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA).eigenvalues (by simp)

theorem main : ∀ (n : ℕ) [NeZero n] (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.PosDef)
    (d : Fin n → ℝ) (_hd : ∀ i, 0 < d i),
    ∃ hB : (augmented A d).IsHermitian, ∀ i : Fin n,
      let a := orderedEigenvalues hA.isHermitian i
      let b := orderedEigenvalues hB i
      let dMin := Finset.univ.inf' Finset.univ_nonempty d
      let dMax := Finset.univ.sup' Finset.univ_nonempty d
      a + dMin * a ^ 2 ≤ b ∧ b ≤ a + dMax * a ^ 2 := by
  sorry

end OMA.S_mo_299100
