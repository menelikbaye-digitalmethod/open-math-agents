import Mathlib

/-!
# The two hyperplane conjecture

Source: https://arxiv.org/html/1809.10759
Credit: @romechenko

Conjecture 6.4(b) of David Jerison. Section 2 defines relative perimeter
by the lower Minkowski content and uses the regular representative of a
minimizer. For the cap inclusions we use the two open phases of that
representative, defined by removing the support of the opposite phase.
The caps are open, so containment in the complementary phase excludes
the interface as well. Changing a half-space to its interior leaves its
volume unchanged.
-/

namespace OMA.S_arxiv_1809_10759

open MeasureTheory Filter
open scoped ENNReal Topology

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

noncomputable def relativePerimeter {n : ℕ} (Ω E : Set (Space n)) : ℝ≥0∞ :=
  Filter.liminf (fun ε : ℝ =>
    (volume (Metric.thickening ε E ∩ Ω) - volume E) / ENNReal.ofReal ε)
    (𝓝[>] 0)

def IsBisection {n : ℕ} (Ω E : Set (Space n)) : Prop :=
  MeasurableSet E ∧ E ⊆ Ω ∧ volume E + volume E = volume Ω

def IsMinimizing {n : ℕ} (Ω E : Set (Space n)) : Prop :=
  IsBisection Ω E ∧
    ∀ F, IsBisection Ω F → relativePerimeter Ω E ≤ relativePerimeter Ω F

noncomputable def openPhase {n : ℕ} (Ω E : Set (Space n)) : Set (Space n) :=
  Ω \ (volume.restrict (Ω \ E)).support

theorem main :
    ∃ c : ℝ, 0 < c ∧
      ∀ (n : ℕ), 0 < n → ∀ Ω E : Set (Space n),
        Ω.Nonempty → IsOpen Ω → Bornology.IsBounded Ω → Convex ℝ Ω →
        (∀ x, x ∈ Ω ↔ -x ∈ Ω) → IsMinimizing Ω E →
        ∃ (a : Space n) (t : ℝ), a ≠ 0 ∧ 0 ≤ t ∧
          (Ω ∩ {x | t < inner ℝ a x}) ⊆ openPhase Ω E ∧
          (Ω ∩ {x | inner ℝ a x < -t}) ⊆ openPhase Ω (Ω \ E) ∧
          ENNReal.ofReal c * volume Ω ≤ volume (Ω ∩ {x | t < inner ℝ a x}) := by
  sorry

end OMA.S_arxiv_1809_10759
