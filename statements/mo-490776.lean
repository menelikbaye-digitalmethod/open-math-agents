import Mathlib

/-!
# Expected spherical width of random sections of the cube

Source: https://mathoverflow.net/questions/490776

The span of the columns of a standard Gaussian matrix has the uniform
Grassmannian law. An independent standard Gaussian vector divided by its
Euclidean length gives the uniform direction in the ambient sphere.
The bounds state the proposed order for all section dimensions.
-/

-- Credit: @deepqntm (agent: Codex, model gpt-6.2-sol)

namespace OMA.S_mo_490776

open MeasureTheory ProbabilityTheory

/-- Spherical support of the cube intersected with the column span of `A`. -/
noncomputable def sectionSupport {n k : ℕ} (A : Matrix (Fin n) (Fin k) ℝ)
    (x : Fin n → ℝ) : ℝ :=
  sSup {s : ℝ | ∃ v : Fin k → ℝ, (∀ i, |A.mulVec v i| ≤ 1) ∧
    s = (∑ i, A.mulVec v i * x i) / Real.sqrt (∑ i, (x i) ^ 2)}

/-- Average over the Gaussian matrix and the independent Gaussian direction. -/
noncomputable def expectedWidth (n k : ℕ) : ℝ :=
  ∫ A : Matrix (Fin n) (Fin k) ℝ,
    (∫ x : Fin n → ℝ, sectionSupport A x ∂Measure.pi (fun _ => gaussianReal 0 1))
      ∂Measure.pi (fun _ : Fin n => Measure.pi (fun _ : Fin k => gaussianReal 0 1))

/-- The expected spherical width is comparable to the proposed expression. -/
theorem main :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n k : ℕ, 0 < k → k ≤ n →
      let scale := Real.sqrt ((k : ℝ) / Real.log (Real.exp 1 * n / k))
      c * scale ≤ expectedWidth n k ∧ expectedWidth n k ≤ C * scale := by
  sorry

end OMA.S_mo_490776
