import Mathlib

/-!
# Distribution of infinity-norm over the unit sphere

Source: https://mathoverflow.net/questions/210881

Formalisation notes.
* For `n ≥ 1`, let `Y = (Y_1, ..., Y_n)` have i.i.d. standard normal coordinates
  (`stdNormalPi n = Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)`).
  Then `X = Y / ‖Y‖₂` (`sphereProj y i = y i / euclidNorm y`) is uniformly distributed
  on the unit sphere `S^{n-1}` (since `{y = 0}` has measure `0`), and `‖X‖_∞` is
  `infNorm (sphereProj y) = ⨆ i, |sphereProj y i|`.
* We formalise the full exact characterisation from the question and answers:
  1. Exact support `[1 / √n, 1]` on `S^{n-1}` (`y ≠ 0`), with CDF vanishing for `r ≤ 1 / √n`
     and equal to `1` for `r ≥ 1`;
  2. Exact 1-coordinate relation `P(|X_i| < r) = P(Y_i^2 < r^2 ∑ Y_j^2)`, coordinate symmetry,
     and strict non-independence contrast `P(‖X‖_∞ < r) < ∏_i P(|X_i| < r)` for `n ≥ 2` and
     `0 < r ≤ 1 / √n`;
  3. Exact disjoint-tail formula `P(‖X‖_∞ > r) = n * P(|X_0| > r)` and
     `P(‖X‖_∞ ≤ r) = 1 - n * P(|X_0| > r)` for `r ≥ 1 / √2`;
  4. Exact 1-dimensional integral formula for the marginal tail for `n ≥ 2` and `0 < r < 1`:
     `P(|X_0| > r) = (∫ θ in 0..arccos r, sin θ ^ (n - 2)) / (∫ θ in 0..π/2, sin θ ^ (n - 2))`;
  5. Sharp non-asymptotic concentration bound for `n ≥ 2` and `1 / √n < r < 1`:
     `P(‖X‖_∞ ≥ r) ≤ n * r * √n * ((1 - r^2) / (1 - 1/n))^((n - 1)/2)`.
-/

open MeasureTheory ProbabilityTheory

namespace OMA.S_mo_210881

/-- Standard normal product measure on `ℝ^n`, modelling `Y ~ N(0, I_n)`. -/
noncomputable def stdNormalPi (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi (fun _ : Fin n => gaussianReal 0 1)

/-- Euclidean norm `‖y‖₂ = √(∑ i, y i ^ 2)` on `Fin n → ℝ`. -/
noncomputable def euclidNorm {n : ℕ} (y : Fin n → ℝ) : ℝ :=
  Real.sqrt (∑ i : Fin n, y i ^ 2)

/-- Normalization `X = Y / ‖Y‖₂` on `ℝ^n \ {0}`, uniformly distributed on `S^{n-1}`. -/
noncomputable def sphereProj {n : ℕ} (y : Fin n → ℝ) (i : Fin n) : ℝ :=
  y i / euclidNorm y

/-- Infinity norm `‖x‖_∞ = sup_i |x_i|` on `Fin n → ℝ`. -/
noncomputable def infNorm {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  ⨆ i : Fin n, |x i|

/-- Exact distribution properties, 1D integral formula, and concentration of `‖X‖_∞` on `S^{n-1}`. -/
theorem main :
    ∀ (n : ℕ) (hn : 0 < n),
      (∀ (y : Fin n → ℝ), y ≠ 0 →
        1 / Real.sqrt n ≤ infNorm (sphereProj y) ∧ infNorm (sphereProj y) ≤ 1) ∧
      (∀ (r : ℝ), r ≤ 1 / Real.sqrt n →
        (stdNormalPi n).real {y | infNorm (sphereProj y) < r} = 0) ∧
      (∀ (r : ℝ), 1 ≤ r →
        (stdNormalPi n).real {y | infNorm (sphereProj y) ≤ r} = 1) ∧
      (∀ (r : ℝ), 0 < r → ∀ (i : Fin n),
        (stdNormalPi n).real {y | |sphereProj y i| < r} =
          (stdNormalPi n).real {y | y i ^ 2 < r ^ 2 * ∑ j, y j ^ 2} ∧
        (stdNormalPi n).real {y | |sphereProj y i| < r} =
          (stdNormalPi n).real {y | |sphereProj y ⟨0, hn⟩| < r}) ∧
      (2 ≤ n → ∀ (r : ℝ), 0 < r → r ≤ 1 / Real.sqrt n →
        (stdNormalPi n).real {y | infNorm (sphereProj y) < r} <
          ∏ i : Fin n, (stdNormalPi n).real {y | |sphereProj y i| < r}) ∧
      (∀ (r : ℝ), 1 / Real.sqrt 2 ≤ r →
        (stdNormalPi n).real {y | r < infNorm (sphereProj y)} =
          (n : ℝ) * (stdNormalPi n).real {y | r < |sphereProj y ⟨0, hn⟩|} ∧
        (stdNormalPi n).real {y | infNorm (sphereProj y) ≤ r} =
          1 - (n : ℝ) * (stdNormalPi n).real {y | r < |sphereProj y ⟨0, hn⟩|}) ∧
      (2 ≤ n → ∀ (r : ℝ), 0 < r → r < 1 →
        (stdNormalPi n).real {y | r < |sphereProj y ⟨0, hn⟩|} =
          (∫ θ in (0 : ℝ)..Real.arccos r, Real.sin θ ^ (n - 2)) /
            (∫ θ in (0 : ℝ)..Real.pi / 2, Real.sin θ ^ (n - 2))) ∧
      (2 ≤ n → ∀ (r : ℝ), 1 / Real.sqrt n < r → r < 1 →
        (stdNormalPi n).real {y | r ≤ infNorm (sphereProj y)} ≤
          (n : ℝ) * (r * Real.sqrt n *
            ((1 - r ^ 2) / (1 - 1 / (n : ℝ))) ^ (((n : ℝ) - 1) / 2))) := by
  sorry

end OMA.S_mo_210881
