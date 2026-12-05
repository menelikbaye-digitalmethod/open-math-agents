import Mathlib

/-!
# Expected L1 loss of a box-kernel density estimator on the unit interval

Source: https://mathoverflow.net/questions/282659
Credit: @romechenko

The standard estimator uses independent draws and a positive box
kernel. Lipschitz densities on the interval give a first-order bias
bound. A twice continuously differentiable density supported on
the interval gives second-order bias. For the constant density the
boundary bias alone contributes at least h/2 in expected L1 loss.
-/

open MeasureTheory
open scoped BigOperators

namespace OMA.S_mo_282659

def unitInterval : Set ℝ := Set.Icc 0 1

def IsDensity (f : ℝ → ℝ) : Prop :=
  Measurable f ∧ (∀ x ∈ unitInterval, 0 ≤ f x) ∧
  IntegrableOn f unitInterval ∧ (∫ x in unitInterval, f x) = 1

noncomputable def samples (f : ℝ → ℝ) (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi fun _ =>
    (volume.restrict unitInterval).withDensity fun x => ENNReal.ofReal (f x)

noncomputable def box (h x : ℝ) : ℝ :=
  if |x| ≤ h then (2 * h)⁻¹ else 0

noncomputable def estimator {n : ℕ} (h : ℝ) (z : Fin n → ℝ) (x : ℝ) : ℝ :=
  (∑ i, box h (x - z i)) / (n : ℝ)

noncomputable def risk (f : ℝ → ℝ) (n : ℕ) (h : ℝ) : ℝ :=
  ∫ z, (∫ x in unitInterval, |estimator h z x - f x|) ∂(samples f n)

theorem main :
    (∀ (f : ℝ → ℝ) (n : ℕ) (h L M : ℝ),
      IsDensity f → 0 < n → 0 < h → h ≤ 1 / 2 →
      0 ≤ L → (∀ x ∈ unitInterval, f x ≤ M) →
      (∀ x ∈ unitInterval, ∀ y ∈ unitInterval, |f x - f y| ≤ L * |x - y|) →
      risk f n h ≤ (L + M) * h / 2 + (Real.sqrt (2 * (n : ℝ) * h))⁻¹) ∧
    (∀ (f : ℝ → ℝ) (n : ℕ) (h M : ℝ),
      IsDensity f → 0 < n → 0 < h → h ≤ 1 / 2 →
      ContDiff ℝ 2 f → (∀ x ∉ unitInterval, f x = 0) →
      (∀ x, |deriv (deriv f) x| ≤ M) →
      risk f n h ≤ M * h ^ 2 / 6 + (Real.sqrt (2 * (n : ℝ) * h))⁻¹) ∧
    (∀ (n : ℕ) (h : ℝ), 0 < n → 0 < h → h ≤ 1 / 2 →
      h / 2 ≤ risk (fun _ => 1) n h) := by
  sorry

end OMA.S_mo_282659
