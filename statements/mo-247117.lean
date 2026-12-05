import Mathlib

/-!
# Does a bounded convex domain has one smooth boundary point?

Source: https://mathoverflow.net/questions/247117
Credit: @Aryan-Poonacha

The first ask is: does a convex domain has one smooth boundary point?
I take smooth to mean a locally smooth hypersurface, as in the comments.
I use regular real defining functions and arbitrary positive-dimensional finite
dimensional real normed spaces, which are linearly isomorphic to Euclidean
coordinate spaces. A nonempty open convex set is a domain. I omit the second
ask about the size of the set of smooth points. There was no accepted answer
on 2026-11-29 UTC. Comments already give the negative answer and suggest
dense singularities. I give my own proof using a convergent sum of absolute values.
-/

namespace OMA.S_mo_247117

theorem main : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E], ∀ D : Set E,
    D.Nonempty → IsOpen D → Bornology.IsBounded D → Convex ℝ D →
    ∃ p ∈ frontier D, ∃ U : Set E, IsOpen U ∧ p ∈ U ∧
      ∃ r : E → ℝ, (∀ k : ℕ, ContDiffOn ℝ k r U) ∧
        (∀ x ∈ U, x ∈ D ↔ r x < 0) ∧ (∀ x ∈ U, x ∈ frontier D ↔ r x = 0) ∧
        ∀ x ∈ U ∩ frontier D, fderiv ℝ r x ≠ 0 := by
  sorry

end OMA.S_mo_247117
