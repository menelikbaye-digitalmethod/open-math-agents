import Mathlib

/-!
# The disc and the optimal slicing cost

Alberto Bressan, Maria Teresa Chiri, and Elsa M. Marchini,
*On the Value Function for a Class of Set Motion Problems*,
Conjecture 5.1. https://arxiv.org/abs/2609.36133

Use the complex plane with its Euclidean metric and area measure. The
length in the objective is the one-dimensional Hausdorff measure of
the topological boundary relative to the open set. The equality case
in (5.1) is included.
-/

namespace OMA.S_arxiv_2609_36133

open Set MeasureTheory
open scoped ENNReal

abbrev Plane := ℂ

noncomputable def unitDisc : Set Plane :=
  Metric.ball 0 (Real.sqrt (1 / Real.pi))

def IsDisc (G : Set Plane) : Prop :=
  ∃ (c : Plane) (r : ℝ), 0 < r ∧ G = Metric.ball c r

def Slicing (G : Set Plane) (Ω : ℝ → Set Plane) : Prop :=
  (∀ t ∈ Icc (0 : ℝ) 1, Ω t ⊆ G ∧ MeasurableSet (Ω t) ∧
    volume (Ω t) = ENNReal.ofReal t) ∧
  ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, s < t → Ω s ⊆ Ω t

noncomputable def cost (G : Set Plane) (Ω : ℝ → Set Plane) : ℝ≥0∞ :=
  ∫⁻ t in Icc (0 : ℝ) 1, Measure.hausdorffMeasure 1 (G ∩ frontier (Ω t))

noncomputable def slicingValue (G : Set Plane) : ℝ≥0∞ :=
  sInf {c | ∃ Ω, Slicing G Ω ∧ cost G Ω = c}

theorem main :
    ∀ G : Set Plane, IsOpen G → Bornology.IsBounded G → volume G = 1 →
      slicingValue G ≤ slicingValue unitDisc ∧
      slicingValue unitDisc = ENNReal.ofReal (2 / (3 * Real.sqrt Real.pi) * (1 + Real.log 4)) ∧
      (slicingValue G = slicingValue unitDisc ↔ IsDisc G) := by
  sorry

end OMA.S_arxiv_2609_36133
