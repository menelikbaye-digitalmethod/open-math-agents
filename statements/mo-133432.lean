import Mathlib

/-!
# Differential of the characteristic polynomial

Source: https://mathoverflow.net/questions/133432

Let `χ : GL_n(ℂ) → ℂ^n` be the map given by the coefficients of the characteristic polynomial.
For any matrix `A : Matrix (Fin n) (Fin n) ℂ` (and in particular any regular semisimple matrix
`A ∈ GL_n(ℂ)`), we state the explicit differential formulas for `M ↦ M.charpoly.eval t` and
`χ = charpolyCoeffs n`, together with surjectivity of the differential at a regular semisimple
matrix.

Conventions:
* `Matrix (Fin n) (Fin n) ℂ` carries the elementwise norm (`Matrix.Norms.Elementwise`).
* `charpolyCoeffs n M k` is the `k`-th coefficient `M.charpoly.coeff k` for `k : Fin n`.
* Since `{M : Matrix (Fin n) (Fin n) ℂ | IsUnit M.det}` is open in `Matrix (Fin n) (Fin n) ℂ`,
  the differential on `GL_n(ℂ)` agrees with `fderiv ℂ` on `Matrix (Fin n) (Fin n) ℂ`.
-/

namespace OMA.S_mo_133432

open scoped Matrix.Norms.Elementwise

/-- The characteristic-polynomial coefficient map `χ : M_n(ℂ) → (Fin n → ℂ)` sending `M` to the
coefficients of `M.charpoly` in degrees `0, ..., n - 1`. -/
noncomputable def charpolyCoeffs (n : ℕ) (M : Matrix (Fin n) (Fin n) ℂ) (k : Fin n) : ℂ :=
  M.charpoly.coeff k

/-- `A` is regular semisimple with eigenbasis matrix `P` and distinct eigenvalues `d` if
`P` is invertible (`IsUnit P.det`), `d` is injective, and `A = P * Matrix.diagonal d * P⁻¹`. -/
def IsRegularSemisimple {n : ℕ} (A P : Matrix (Fin n) (Fin n) ℂ) (d : Fin n → ℂ) : Prop :=
  IsUnit P.det ∧ Function.Injective d ∧ A = P * Matrix.diagonal d * P⁻¹

theorem main :
    ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ),
      DifferentiableAt ℂ (charpolyCoeffs n) A ∧
      (∀ t : ℂ, DifferentiableAt ℂ (fun M : Matrix (Fin n) (Fin n) ℂ => M.charpoly.eval t) A ∧
        ∀ H : Matrix (Fin n) (Fin n) ℂ,
          fderiv ℂ (fun M : Matrix (Fin n) (Fin n) ℂ => M.charpoly.eval t) A H =
            -Matrix.trace (Matrix.adjugate (t • (1 : Matrix (Fin n) (Fin n) ℂ) - A) * H) ∧
          ∑ k : Fin n, fderiv ℂ (charpolyCoeffs n) A H k * t ^ (k : ℕ) =
            -Matrix.trace (Matrix.adjugate (t • (1 : Matrix (Fin n) (Fin n) ℂ) - A) * H)) ∧
      (∀ (P : Matrix (Fin n) (Fin n) ℂ) (d : Fin n → ℂ),
        IsRegularSemisimple A P d →
          (∀ (H : Matrix (Fin n) (Fin n) ℂ) (t : ℂ),
            fderiv ℂ (fun M : Matrix (Fin n) (Fin n) ℂ => M.charpoly.eval t) A H =
              -∑ i : Fin n, (P⁻¹ * H * P) i i * ∏ j ∈ Finset.univ.erase i, (t - d j)) ∧
          (∀ (H : Matrix (Fin n) (Fin n) ℂ) (k : Fin n),
            fderiv ℂ (charpolyCoeffs n) A H k =
              -∑ i : Fin n, (P⁻¹ * H * P) i i *
                (∏ j ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (d j))).coeff k) ∧
          Function.Surjective (fderiv ℂ (charpolyCoeffs n) A)) := by
  sorry

end OMA.S_mo_133432
