import Mathlib

/-!
# Expectation of a random matrix containing a Wishart form

Question: compute the expectation of the random `p × m` matrix `A = W X (Xᵀ W X)⁻¹`,
where `W ~ W_p(n, I_p)` is a `p × p` Wishart matrix with `n` degrees of freedom and
identity scale matrix, `X` is a fixed `p × m` matrix of full column rank, and `n > p > m`.

Formalized here:
- `wishartDataMeasure n p` is the law of an `n × p` random matrix `Z` with i.i.d. standard
  normal (`gaussianReal 0 1`) entries.
- `wishartMatrix Z = Zᵀ * Z` has the Wishart distribution `W_p(n, I_p)`.
- `main` asserts that for all `1 ≤ m < p < n` and every full-column-rank `p × m` matrix `X`:
  1. `Xᵀ * W * X` is almost surely invertible;
  2. every entry of `W * X * (Xᵀ * W * X)⁻¹` is integrable;
  3. `E[W * X * (Xᵀ * W * X)⁻¹] = X * (Xᵀ * X)⁻¹` entrywise.

Source: https://mathoverflow.net/questions/325992
-/

namespace OMA.S_mo_325992

open MeasureTheory ProbabilityTheory Matrix

/-- The law of an `n × p` real random matrix with i.i.d. standard normal entries. -/
noncomputable def wishartDataMeasure (n p : ℕ) : Measure (Fin n → Fin p → ℝ) :=
  Measure.pi (fun _ : Fin n => Measure.pi (fun _ : Fin p => ProbabilityTheory.gaussianReal 0 1))

/-- The Wishart matrix `Zᵀ * Z` associated to a data matrix `Z`. -/
def wishartMatrix {n p : ℕ} (Z : Fin n → Fin p → ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  (Matrix.of Z)ᵀ * Matrix.of Z

/-- For `1 ≤ m < p < n`, full-column-rank `X : Matrix (Fin p) (Fin m) ℝ`, and `W ~ W_p(n, I_p)`,
`Xᵀ W X` is a.s. invertible and `E[W X (Xᵀ W X)⁻¹] = X (Xᵀ X)⁻¹`. -/
theorem main :
    ∀ (n p m : ℕ), 1 ≤ m → m < p → p < n →
      ∀ (X : Matrix (Fin p) (Fin m) ℝ),
        Function.Injective X.mulVec →
        (∀ᵐ Z ∂(wishartDataMeasure n p), IsUnit (Xᵀ * wishartMatrix Z * X).det) ∧
        (∀ (i : Fin p) (j : Fin m),
          Integrable
            (fun Z : Fin n → Fin p → ℝ =>
              (wishartMatrix Z * X * (Xᵀ * wishartMatrix Z * X)⁻¹) i j)
            (wishartDataMeasure n p)) ∧
        (∀ (i : Fin p) (j : Fin m),
          ∫ Z : Fin n → Fin p → ℝ,
            (wishartMatrix Z * X * (Xᵀ * wishartMatrix Z * X)⁻¹) i j
              ∂(wishartDataMeasure n p) =
          (X * (Xᵀ * X)⁻¹) i j) := by
  sorry

end OMA.S_mo_325992
