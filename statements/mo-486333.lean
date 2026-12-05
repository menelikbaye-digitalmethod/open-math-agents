import Mathlib

/-!
# An explicit probability density solving a trivariate integral equation

Source: https://mathoverflow.net/questions/486333
Credit: @darylmartis

The given density g is arbitrary on the tetrahedron. The comparison with a
Dirichlet law in the question illustrates its shape. Densities and their
defining equation are taken up to Lebesgue almost-everywhere equality,
so boundary values do not enter. Nonnegative extended values allow
integrable densities with singularities.
-/

namespace OMA.S_mo_486333

open MeasureTheory Set
open scoped ENNReal

abbrev Point := ℝ × ℝ × ℝ

def simplex : Set Point :=
  {p | 0 ≤ p.1 ∧ 0 ≤ p.2.1 ∧ 0 ≤ p.2.2 ∧ p.1 + p.2.1 + p.2.2 ≤ 1}

noncomputable def μ : Measure Point := volume.restrict simplex

def IsDensity (f : Point → ℝ≥0∞) : Prop :=
  AEMeasurable f μ ∧ (∫⁻ p, f p ∂μ) = 1

noncomputable def pullback (t : ℝ) (p : Point) : Point :=
  ((p.1 - t) / (1-t), p.2.1 / (1-t), p.2.2 / (1-t))

noncomputable def J (a : ℝ) (f : Point → ℝ≥0∞) (p : Point) : ℝ≥0∞ :=
  ∫⁻ t in Ioo 0 p.1, ENNReal.ofReal ((1-t) ^ (-a)) * f (pullback t p)

def IsSolution (g f : Point → ℝ≥0∞) : Prop :=
  IsDensity f ∧ ∀ᵐ p ∂μ, f p = (2/3 : ℝ≥0∞) * J (7/3) f p + (3/5 : ℝ≥0∞) * g p

noncomputable def explicitSolution (g : Point → ℝ≥0∞) (p : Point) : ℝ≥0∞ :=
  (3/5 : ℝ≥0∞) * g p + (2/5 : ℝ≥0∞) * J 3 g p

theorem main : ∀ g : Point → ℝ≥0∞, IsDensity g →
    IsSolution g (explicitSolution g) ∧
    ∀ f : Point → ℝ≥0∞, IsSolution g f → f =ᵐ[μ] explicitSolution g := by
  sorry

end OMA.S_mo_486333
