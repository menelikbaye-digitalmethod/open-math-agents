import Mathlib
/-! # Generalized Radon transform (relaxed sufficient condition for invertibility)
https://mathoverflow.net/questions/154835
Integrated Radon data in direction w are the pushforward by x ↦ inner ℝ x w.
For unit normals and L¹ densities, these have the hyperplane integrals as densities.
A dense union of measured frequency lines suffices, even for finite measures.
Signed L¹ differences can be handled by their positive and negative parts.
-/
namespace OMA.S_mo_154835
open MeasureTheory
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
theorem main : ∀ (n : ℕ) (D : Set (E n)),
    Dense {v : E n | ∃ w ∈ D, ∃ r : ℝ, v = r • w} →
    ∀ (μ ν : Measure (E n)) [IsFiniteMeasure μ] [IsFiniteMeasure ν],
    (∀ w ∈ D, μ.map (fun x => inner ℝ x w) = ν.map (fun x => inner ℝ x w)) → μ = ν := by sorry
end OMA.S_mo_154835
