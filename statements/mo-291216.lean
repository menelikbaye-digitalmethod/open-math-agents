import Mathlib

open MeasureTheory Set
open scoped ENNReal NNReal ContDiff

namespace OMA.S_mo_291216

/-- The time coordinate comes first so the spatial seminorm is taken along the second coordinate. -/
abbrev SpaceTime (n : ℕ) := ℝ × EuclideanSpace ℝ (Fin n)

/-- The open strip corresponding to the time interval `(0, T)`. -/
def strip (n : ℕ) (T : ℝ) : Set (SpaceTime n) :=
  Ioo 0 T ×ˢ univ

/-- Lebesgue measure in time restricted to the interval of the question. -/
noncomputable def timeMeasure (T : ℝ) : Measure ℝ :=
  volume.restrict (Ioo 0 T)

/-- The mixed norm is the time `L^q` seminorm of the spatial `L^p` seminorm. -/
noncomputable def mixedNorm {n : ℕ} (T : ℝ) (p q : ℝ≥0) (f : SpaceTime n → ℝ) :
    ℝ≥0∞ :=
  eLpNorm (fun t => eLpNorm (fun x => f (t, x)) (p : ℝ≥0∞) volume)
    (q : ℝ≥0∞) (timeMeasure T)

/-- MathOverflow 291216 asks for density of continuous and smooth compactly supported functions
in the mixed-norm space. Functions on the strip are represented by ambient functions with
the time measure restricted to the strip. Smooth compactly supported functions on the strip
are represented by their smooth zero extensions, whose topological supports lie in the strip.
Almost-everywhere measurability for the product measure allows Lebesgue measurable functions. -/
theorem main :
    ∀ (n : ℕ) (T : ℝ) (p q : ℝ≥0), 1 ≤ p → 1 ≤ q →
    ∀ f : SpaceTime n → ℝ, AEMeasurable f ((timeMeasure T).prod volume) →
    mixedNorm T p q f < ⊤ → ∀ ε : ℝ, 0 < ε →
    (∃ g : SpaceTime n → ℝ, ContinuousOn g (strip n T) ∧
      mixedNorm T p q g < ⊤ ∧ mixedNorm T p q (f - g) < ENNReal.ofReal ε) ∧
    (∃ g : SpaceTime n → ℝ, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧
      tsupport g ⊆ strip n T ∧ mixedNorm T p q g < ⊤ ∧
      mixedNorm T p q (f - g) < ENNReal.ofReal ε) := by
  sorry

end OMA.S_mo_291216
