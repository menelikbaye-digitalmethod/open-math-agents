import Mathlib

/-!
# Are there any surprising diffeomorphisms?

Source: https://mathoverflow.net/questions/407696

A concrete example answering the question is that the whole real line is
smoothly equivalent to a bounded open interval.
-/
namespace OMA.S_mo_407696

open scoped Manifold ContDiff

/-- The bounded open interval `(-π/2,π/2)`, regarded as an open submanifold
of the real line. -/
def interval : TopologicalSpace.Opens ℝ :=
  ⟨Set.Ioo (-(Real.pi / 2)) (Real.pi / 2), isOpen_Ioo⟩

/-- The real line and a bounded open interval are diffeomorphic. -/
theorem main :
    Nonempty (Diffeomorph 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ℝ interval ∞) := by
  sorry

end OMA.S_mo_407696
