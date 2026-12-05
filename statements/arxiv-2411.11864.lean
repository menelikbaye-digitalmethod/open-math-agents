import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

open MeasureTheory

namespace OMA.S_arxiv_2411_11864

abbrev Point (n d : ℕ) := (Fin n → ℝ) × (Fin d → ℝ)

noncomputable def mixedPoint {n d : ℕ} (z : Fin n → ℤ) (y : Fin d → ℝ) : Point n d :=
  (fun i => (z i : ℝ), y)

noncomputable def mixedVolume {n d : ℕ} (C : Set (Point n d)) : ℝ :=
  (∑' z : Fin n → ℤ, volume {y : Fin d → ℝ | mixedPoint z y ∈ C}).toReal

def throughPoint {n d : ℕ} (w a : Point n d) : Set (Point n d) :=
  {x | 0 ≤ (∑ i : Fin n, w.1 i * (x.1 i - a.1 i)) +
    (∑ j : Fin d, w.2 j * (x.2 j - a.2 j))}

noncomputable def depthFraction (n d : ℕ) : ℝ :=
  (1 / (2 : ℝ) ^ n) * ((d : ℝ) / ((d : ℝ) + 1)) ^ d

/-- Oertel's conjecture on the mixed-integer halfspace depth. -/
theorem main :
    ∀ (n d : ℕ) (C : Set (Point n d)),
      IsCompact C → Convex ℝ C → (interior C).Nonempty → 0 < mixedVolume C →
      1 / ((2 : ℝ) ^ n * Real.exp 1) ≤ depthFraction n d ∧
      ∃ (z : Fin n → ℤ) (y : Fin d → ℝ), mixedPoint z y ∈ C ∧
        ∀ w : Point n d,
          depthFraction n d * mixedVolume C ≤
            mixedVolume (C ∩ throughPoint w (mixedPoint z y)) := by
  sorry

end OMA.S_arxiv_2411_11864
