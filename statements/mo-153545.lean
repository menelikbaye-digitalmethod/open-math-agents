import Mathlib

/-!
# Extremal values, symmetry, variance, and PDF of the determinant of a Uniform[a, b] random matrix

Source: https://mathoverflow.net/questions/153545
Question by MathOverflow user (MO 153545; CC BY-SA 4.0).

Consider a random `n × n` matrix `M` whose entries are independently and uniformly
distributed on `[a, b]` with `0 < a < b`. MathOverflow 153545 asks for:
(1) the minimum and maximum of `X = det M`, and
(2) the probability density function (and distribution) of `X`.

`main` formalizes the full resolution from the MathOverflow discussion:
1. **Extrema via multilinearity (all `n ≥ 1`) and `n = 2` exact bounds**:
   `det M` attains its global minimum and maximum over `[a, b]^{n × n}` at vertex matrices
   in `{a, b}^{n × n}` (and `matrixLaw n a b` is supported on `[a, b]^{n × n}`). For `n ≥ 2`,
   `min = -max`, and for `n = 2` the exact minimum and maximum are `±(b ^ 2 - a ^ 2)`.
2. **Symmetry, mean, and exact second moment / variance (general `n`)**:
   For `n ≥ 2`, the law `detLaw n a b` of `det M` is symmetric around `0`, so `E[det M] = 0`.
   For all `n ≥ 1`, `E[(det M) ^ 2] = n ! * σ² ^ (n - 1) * (σ² + n * μ ^ 2)`, where
   `μ = (a + b) / 2` and `σ² = (b - a) ^ 2 / 12`.
3. **Exact closed-form integral PDF for `n = 2`**:
   Each `2 × 2` diagonal/anti-diagonal product `U₁ U₂` (`U_i ~ Unif[a, b]`) has density
   `prodPdf a b p = log (min (p / a ^ 2) (b ^ 2 / p)) / (b - a) ^ 2` on `[a ^ 2, b ^ 2]`,
   and `detLaw 2 a b = volume.withDensity (ENNReal.ofReal ∘ det2Pdf a b)` where
   `det2Pdf a b t = ∫ p in Set.Icc (a ^ 2) (b ^ 2), prodPdf a b p * prodPdf a b (p - t)`,
   which is non-negative, even, and supported on `[-(b ^ 2 - a ^ 2), b ^ 2 - a ^ 2]`.

Translation choices:
* `uniformMeasure a b` is `(ENNReal.ofReal (b - a)⁻¹) • volume.restrict (Set.Icc a b)`.
* `matrixLaw n a b` is the `n × n` product probability measure on `Matrix (Fin n) (Fin n) ℝ`
  formed as `Measure.pi (fun _ : Fin n => Measure.pi (fun _ : Fin n => uniformMeasure a b))`.
* `detLaw n a b` is `(matrixLaw n a b).map Matrix.det`.
-/

namespace OMA.S_mo_153545

open MeasureTheory

/-- Uniform probability measure on `[a, b]`. -/
noncomputable def uniformMeasure (a b : ℝ) : Measure ℝ :=
  (ENNReal.ofReal (b - a)⁻¹) • volume.restrict (Set.Icc a b)

/-- Product law of an `n × n` matrix with i.i.d. `Uniform[a, b]` entries. -/
noncomputable def matrixLaw (n : ℕ) (a b : ℝ) : Measure (Fin n → Fin n → ℝ) :=
  Measure.pi (fun _ : Fin n => Measure.pi (fun _ : Fin n => uniformMeasure a b))

/-- Law of `det M` for `M ~ matrixLaw n a b`. -/
noncomputable def detLaw (n : ℕ) (a b : ℝ) : Measure ℝ :=
  (matrixLaw n a b).map (fun M : Fin n → Fin n → ℝ => Matrix.det (Matrix.of M))

/-- The entry cube `[a, b]^{n × n}`. -/
def entryCube (n : ℕ) (a b : ℝ) : Set (Fin n → Fin n → ℝ) :=
  {M | ∀ i j, M i j ∈ Set.Icc a b}

/-- The vertex set `{a, b}^{n × n}`. -/
def vertexCube (n : ℕ) (a b : ℝ) : Set (Fin n → Fin n → ℝ) :=
  {M | ∀ i j, M i j = a ∨ M i j = b}

/-- Density of the product of two independent `Uniform[a, b]` random variables (`0 < a < b`). -/
noncomputable def prodPdf (a b p : ℝ) : ℝ :=
  if p ∈ Set.Icc (a ^ 2) (b ^ 2) then
    Real.log (min (p / a ^ 2) (b ^ 2 / p)) / (b - a) ^ 2
  else 0

/-- Exact probability density function of `det M` for a `2 × 2` `Uniform[a, b]` matrix. -/
noncomputable def det2Pdf (a b t : ℝ) : ℝ :=
  ∫ p in Set.Icc (a ^ 2) (b ^ 2), prodPdf a b p * prodPdf a b (p - t)

/-- Extrema, symmetry, variance, and `2 × 2` PDF of the determinant of a `Uniform[a, b]`
random matrix (`0 < a < b`). -/
theorem main :
    ∀ a b : ℝ, 0 < a → a < b →
      (∀ n : ℕ, 1 ≤ n →
        IsProbabilityMeasure (matrixLaw n a b) ∧
        IsProbabilityMeasure (detLaw n a b) ∧
        matrixLaw n a b (entryCube n a b) = 1 ∧
        (∃ Mmin ∈ vertexCube n a b, ∃ Mmax ∈ vertexCube n a b,
          ∀ M ∈ entryCube n a b,
            Matrix.det (Matrix.of Mmin) ≤ Matrix.det (Matrix.of M) ∧
            Matrix.det (Matrix.of M) ≤ Matrix.det (Matrix.of Mmax)) ∧
        (∫ M : Fin n → Fin n → ℝ, (Matrix.det (Matrix.of M)) ^ 2 ∂(matrixLaw n a b) =
          (Nat.factorial n : ℝ) * ((b - a) ^ 2 / 12) ^ (n - 1) *
            ((b - a) ^ 2 / 12 + (n : ℝ) * ((a + b) / 2) ^ 2))) ∧
      (∀ n : ℕ, 2 ≤ n →
        detLaw n a b = (detLaw n a b).map Neg.neg ∧
        (∫ M : Fin n → Fin n → ℝ, Matrix.det (Matrix.of M) ∂(matrixLaw n a b) = 0) ∧
        (∀ Mmax ∈ entryCube n a b,
          (∀ M ∈ entryCube n a b, Matrix.det (Matrix.of M) ≤ Matrix.det (Matrix.of Mmax)) →
          ∃ Mmin ∈ vertexCube n a b,
            Matrix.det (Matrix.of Mmin) = -Matrix.det (Matrix.of Mmax) ∧
            ∀ M ∈ entryCube n a b, Matrix.det (Matrix.of Mmin) ≤ Matrix.det (Matrix.of M))) ∧
      ((∀ M ∈ entryCube 2 a b,
          -(b ^ 2 - a ^ 2) ≤ Matrix.det (Matrix.of M) ∧
          Matrix.det (Matrix.of M) ≤ b ^ 2 - a ^ 2) ∧
        (∃ Mmin ∈ vertexCube 2 a b, Matrix.det (Matrix.of Mmin) = -(b ^ 2 - a ^ 2)) ∧
        (∃ Mmax ∈ vertexCube 2 a b, Matrix.det (Matrix.of Mmax) = b ^ 2 - a ^ 2) ∧
        (∀ t : ℝ, 0 ≤ det2Pdf a b t) ∧
        (∀ t : ℝ, det2Pdf a b (-t) = det2Pdf a b t) ∧
        (∀ t : ℝ, b ^ 2 - a ^ 2 ≤ |t| → det2Pdf a b t = 0) ∧
        detLaw 2 a b = volume.withDensity (fun t => ENNReal.ofReal (det2Pdf a b t))) := by
  sorry

end OMA.S_mo_153545
