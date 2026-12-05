import Mathlib

/-!
# Evenness of real-line dispersion-managed optimizers

Source: https://arxiv.org/abs/2609.07535, Conjecture 1.5 and equation (1.10).

We use the unitary L² Fourier transform with frequency convention
exp(-2π i x ξ). The free Schrödinger flow is the multiplier
exp(-4π² i t ξ²). The objective is its fourth-power spacetime norm over
the time interval [0,1] and all of space.

Evenness up to symmetries is expressed by translating the center to a
point a and removing a linear phase b x. A global constant phase has no
effect on evenness. Equality is almost everywhere.
-/

namespace OMA.S_arxiv_2609_07535

open MeasureTheory
open scoped ENNReal

noncomputable abbrev Data := Lp (α := ℝ) ℂ 2 volume

noncomputable def phase (θ : ℝ) : ℂ := Complex.exp ((θ : ℂ) * Complex.I)

noncomputable def multiplier (t : ℝ) (v : Data) : ℝ → ℂ :=
  fun ξ => phase (-4 * Real.pi ^ 2 * t * ξ ^ 2) * v ξ

noncomputable def evolve (t : ℝ) (u : Data) : Data := by
  let F := Lp.fourierTransformₗᵢ ℝ ℂ
  let v := F u
  have hphase : Continuous (fun ξ : ℝ => phase (-4 * Real.pi ^ 2 * t * ξ ^ 2)) := by
    unfold phase
    fun_prop
  have hv : MemLp (multiplier t v) 2 volume :=
    (Lp.memLp v).congr_norm (hphase.aestronglyMeasurable.mul (Lp.memLp v).aestronglyMeasurable)
      (Filter.Eventually.of_forall (fun ξ => by
        simp only [multiplier, phase, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]))
  exact F.symm (hv.toLp (multiplier t v))

noncomputable def objective (u : Data) : ℝ≥0∞ :=
  ∫⁻ t in Set.Icc (0 : ℝ) 1, ∫⁻ x : ℝ, (‖evolve t u x‖ₑ : ℝ≥0∞) ^ 4

def EvenUpToTranslationAndModulation (u : Data) : Prop :=
  ∃ a b : ℝ, ∀ᵐ x ∂(volume : Measure ℝ),
    u (a + x) = phase (2 * b * x) * u (a - x)

theorem main : ∀ u : Data, ‖u‖ = 1 →
    (∀ v : Data, ‖v‖ = 1 → objective v ≤ objective u) →
    EvenUpToTranslationAndModulation u := by
  sorry

end OMA.S_arxiv_2609_07535
