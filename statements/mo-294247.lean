import Mathlib

/-!
# Joint density of sums of two powers of uniform variables

Source: https://mathoverflow.net/questions/294247
Credit: @romechenko

The d = 12, p = 3 density is given by Fourier inversion. For 0 < a < 1 the
conditional law of the normalized coordinates Xᵢ^p/a is Dirichlet with all
parameters 1/p. This gives the density normalization and the Gaussian
centering and variance. The approximation is uniform in absolute error
after that normalization.
-/

namespace OMA.S_mo_294247

open MeasureTheory
open scoped ENNReal

noncomputable def jointLaw (p : ℝ) (d : ℕ) : Measure (ℝ × ℝ) :=
  Measure.map (fun x : Fin d → ℝ =>
    (∑ i : Fin d, x i ^ p, ∑ i : Fin d, x i ^ (2 * p - 2)))
    (Measure.pi fun _ : Fin d => volume.restrict (Set.Ioo (0 : ℝ) 1))

def IsDensity (p : ℝ) (d : ℕ) (f : ℝ → ℝ → ℝ) : Prop :=
  (∀ a b : ℝ, 0 ≤ f a b) ∧ Measurable (fun x : ℝ × ℝ => f x.1 x.2) ∧
  jointLaw p d = (volume : Measure (ℝ × ℝ)).withDensity
    (fun x => ENNReal.ofReal (f x.1 x.2))

noncomputable def cubeFourthTransform (s t : ℝ) : ℂ :=
  ∫ x in (0 : ℝ)..1, Complex.exp (Complex.I * ((s : ℂ) * (x : ℂ) ^ 3 + (t : ℂ) * (x : ℂ) ^ 4))

noncomputable def cubeFourthDensity (a b : ℝ) : ℝ :=
  (∫ z : ℝ × ℝ,
    Complex.exp (-Complex.I * ((z.1 * a + z.2 * b : ℝ) : ℂ)) *
      cubeFourthTransform z.1 z.2 ^ 12).re / (2 * Real.pi) ^ 2

/-- The β-th moment of a Gamma(α,1) variable. -/
noncomputable def gammaMoment (α β : ℝ) : ℝ :=
  Real.Gamma (α + β) / Real.Gamma α

noncomputable def shape (p : ℝ) : ℝ := 1 / p
noncomputable def powerRatio (p : ℝ) : ℝ := 2 - 2 / p

noncomputable def center (α β : ℝ) : ℝ :=
  gammaMoment α β / α ^ β

/-- The Gaussian residual variance after conditioning on the sum of the
Gamma variables, rescaled by α^(2β). -/
noncomputable def residualVariance (α β : ℝ) : ℝ :=
  let m := gammaMoment α β
  (gammaMoment α (2 * β) - m ^ 2 - (β * m) ^ 2 / α) / α ^ (2 * β)

noncomputable def gaussianDensity (v w : ℝ) : ℝ :=
  Real.exp (-(w ^ 2) / (2 * v)) / Real.sqrt (2 * Real.pi * v)

noncomputable def scale (α β : ℝ) (d : ℕ) (a : ℝ) : ℝ :=
  Real.Gamma (α + 1) ^ d / Real.Gamma ((d : ℝ) * α) *
    a ^ ((d : ℝ) * α - 1 - β) * (d : ℝ) ^ (β - 1 / 2)

noncomputable def centeredValue (α β : ℝ) (d : ℕ) (a b : ℝ) : ℝ :=
  Real.sqrt d * ((d : ℝ) ^ (β - 1) * (b / a ^ β) - center α β)

noncomputable def lowerSupport (β : ℝ) (d : ℕ) (a : ℝ) : ℝ :=
  a ^ β * min 1 ((d : ℝ) ^ (1 - β))

noncomputable def upperSupport (β : ℝ) (d : ℕ) (a : ℝ) : ℝ :=
  a ^ β * max 1 ((d : ℝ) ^ (1 - β))

/-- A joint density for the warm-up and a uniform local limit for all fixed
p > 1 with p ≠ 2, on the stated support for a and b. -/
theorem main :
    IsDensity 3 12 cubeFourthDensity ∧
    (∀ p : ℝ, 1 < p → p ≠ 2 →
      let α := shape p
      let β := powerRatio p
      0 < residualVariance α β ∧
      ∃ f : ℕ → ℝ → ℝ → ℝ,
        (∀ d : ℕ, 2 ≤ d → IsDensity p d (f d)) ∧
        ∀ ε : ℝ, 0 < ε → ∃ D : ℕ, 2 ≤ D ∧
          ∀ d : ℕ, D ≤ d → ∀ a : ℝ, 0 < a → a < 1 →
            ∀ b : ℝ, lowerSupport β d a < b → b < upperSupport β d a →
              |f d a b / scale α β d a -
                gaussianDensity (residualVariance α β) (centeredValue α β d a b)| < ε) := by
  sorry

end OMA.S_mo_294247
