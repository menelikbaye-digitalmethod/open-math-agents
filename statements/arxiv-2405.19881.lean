import Mathlib

/-!
The hyperuniformity question in "(Non)-hyperuniformity of perturbed lattices"
(https://arxiv.org/abs/2405.19881), Sections 1.1 and 2.3. A full-rank lattice
is the image of the integer lattice under a real linear equivalence. The
independent displacement of its origin is uniform in a fundamental
parallelepiped, represented by the unit cube before applying the equivalence.
The entire displacement field has a lattice-translation invariant law.
Number counts include multiplicities. The normalization by r^d is
equivalent to the ball-volume normalization of (1.1).
-/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

namespace OMA.S_arxiv_2405_19881

abbrev Point (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev Site (d : ℕ) := Fin d → ℤ

def cube (d : ℕ) : Set (Fin d → ℝ) :=
  Set.univ.pi fun _ => Set.Ico (0 : ℝ) 1

noncomputable def uniformShift (d : ℕ) : Measure (Fin d → ℝ) :=
  volume.restrict (cube d)

noncomputable def count {d : ℕ} {Ω : Type*}
    (A : (Fin d → ℝ) ≃ₗ[ℝ] Point d) (p : Site d → Ω → Point d)
    (r : ℝ) (ω : Ω × (Fin d → ℝ)) : ℝ≥0∞ :=
  ∑' z : Site d, if ‖A (fun i => (z i : ℝ) + ω.2 i) + p z ω.1‖ ≤ r then 1 else 0

def Hyperuniformity : Prop :=
  ∀ (d : ℕ) (_ : 0 < d) (A : (Fin d → ℝ) ≃ₗ[ℝ] Point d)
    (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (p : Site d → Ω → Point d),
    (∀ z, Measurable (p z)) →
    (∀ a : Site d, Measure.map (fun ω z => p (z + a) ω) μ =
      Measure.map (fun ω z => p z ω) μ) →
    (∀ r : ℝ, ∀ᵐ ω ∂(μ.prod (uniformShift d)), count A p r ω < ∞) →
    Tendsto
      (fun r : ℝ => evariance (fun ω => (count A p r ω).toReal) (μ.prod (uniformShift d)) /
        ENNReal.ofReal r ^ d)
      atTop (𝓝 0)

theorem main : Hyperuniformity := by sorry

end OMA.S_arxiv_2405_19881
