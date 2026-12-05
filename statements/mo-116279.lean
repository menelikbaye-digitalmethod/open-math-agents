import Mathlib

/-!
# Entries of a fat standard Gaussian matrix's Moore–Penrose inverse

Source: https://mathoverflow.net/questions/116279/distribution-of-inverse-of-a-random-matrix

The input has k rows and d columns with 1 ≤ k < d. The full-row-rank formula for its
Moore–Penrose inverse is Rᵀ (RRᵀ)⁻¹. We use that expression everywhere, with its value on
the singular event immaterial to the law. The first conclusion explicitly asserts that this
exceptional event has probability zero. The product measure models independent N(0,1) entries.
Each entry of the inverse is measurable and has a non-Gaussian law, including comparison with
variance-zero Gaussians (point masses). We state integrability to make the zero mean meaningful
and use extended variance to include the infinite-variance boundary case d=k+1.
-/

namespace OMA.S_mo_116279

open MeasureTheory ProbabilityTheory
open scoped Matrix NNReal ENNReal

noncomputable def matrixLaw (k d : ℕ) : Measure (Fin k → Fin d → ℝ) :=
  Measure.pi fun _ : Fin k => Measure.pi fun _ : Fin d => gaussianReal 0 1

noncomputable def pseudoEntry {k d : ℕ} (i : Fin d) (j : Fin k)
    (x : Fin k → Fin d → ℝ) : ℝ :=
  let R := Matrix.of x
  (R.transpose * (R * R.transpose)⁻¹) i j

theorem main :
    ∀ (k d : ℕ), 0 < k → k < d →
      (∀ᵐ x ∂matrixLaw k d, (Matrix.of x * (Matrix.of x).transpose).det ≠ 0) ∧
      ∀ (i : Fin d) (j : Fin k),
        Measurable (pseudoEntry i j) ∧
        (∀ (m : ℝ) (v : ℝ≥0), (matrixLaw k d).map (pseudoEntry i j) ≠ gaussianReal m v) ∧
        Integrable (pseudoEntry i j) (matrixLaw k d) ∧
        (∫ R, pseudoEntry i j R ∂matrixLaw k d) = 0 ∧
        evariance (pseudoEntry i j) (matrixLaw k d) =
          if d = k + 1 then ⊤ else ENNReal.ofReal (1 / ((d : ℝ) * (d - k - 1))) := by
  sorry

end OMA.S_mo_116279
