import Mathlib.Analysis.Fourier.AddCircle

/-!
# Lᵖ estimate of a multiplier operator

Source: https://mathoverflow.net/questions/390335

We use the circle ℝ/ℤ with Haar probability measure, so the (n)-th Fourier character
is (x mapsto e^{2pi i n x}). The finitely supported complex coefficient vectors
parametrize all trigonometric polynomials. The constant depends only on the exponent.
It bounds both the polynomial multiplier and its continuous complex-linear extension to
all of (L^p). On arbitrary (L^p) functions the extension multiplies each Fourier
coefficient by the corresponding multiplier, and agrees with the finite sum on polynomials.
-/

namespace OMA.S_mo_390335

open MeasureTheory Filter
open scoped ENNReal Topology

instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

abbrev Torus := AddCircle (1 : ℝ)

noncomputable abbrev haar : Measure Torus := AddCircle.haarAddCircle

/-- The trigonometric polynomial with coefficients `a`, after multiplication by `m`. -/
noncomputable def polynomial (m : ℤ → ℂ) (a : ℤ →₀ ℂ) :
    ContinuousMap Torus ℂ :=
  a.sum fun n c => (m n * c) • fourier n

theorem main :
    ∀ (p : ℝ≥0∞) (hp : 1 < p), p < ⊤ →
      letI : Fact (1 ≤ p) := ⟨hp.le⟩
      ∃ C : ℝ, 0 < C ∧
        ∀ (m : ℤ → ℂ) (B : ℝ), 0 < B →
          Summable (fun n : ℤ => ‖m n - m (n - 1)‖) →
          (∑' n : ℤ, ‖m n - m (n - 1)‖) ≤ B →
          Tendsto m atBot (𝓝 0) →
          (∀ a : ℤ →₀ ℂ,
            ‖ContinuousMap.toLp p haar ℂ (polynomial m a)‖ ≤
              C * B * ‖ContinuousMap.toLp p haar ℂ (polynomial (fun _ => 1) a)‖) ∧
          ∃ T : Lp ℂ p haar →L[ℂ] Lp ℂ p haar,
            ‖T‖ ≤ C * B ∧
            (∀ a : ℤ →₀ ℂ, T (ContinuousMap.toLp p haar ℂ (polynomial (fun _ => 1) a)) =
              ContinuousMap.toLp p haar ℂ (polynomial m a)) ∧
            ∀ (f : Lp ℂ p haar) (n : ℤ), fourierCoeff (T f) n = m n * fourierCoeff f n := by
  sorry

end OMA.S_mo_390335
