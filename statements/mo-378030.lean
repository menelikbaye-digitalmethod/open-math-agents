import Mathlib

/-! # Displacing a conormal Lagrangian from the zero section
https://mathoverflow.net/questions/378030
-/

namespace OMA.S_mo_378030

/-- A concrete nondisplaceability case: a nonempty closed zero-dimensional
submanifold of the circle. Use the angular trivialization of the cotangent
bundle, in which a zero-dimensional submanifold has the entire cotangent
fiber at each of its points as its conormal. In fact the obstruction applies
to every continuous map equal to the identity off a compact set, hence to
compactly supported Hamiltonian diffeomorphisms. -/
theorem main :
    ∀ (N : Set Real.Angle), IsClosed N → N.Nonempty →
      (∀ q ∈ N, ∃ U : Set Real.Angle, IsOpen U ∧ q ∈ U ∧ U ∩ N = {q}) →
      ∀ (φ : Real.Angle × ℝ → Real.Angle × ℝ), Continuous φ →
        (∃ K : Set (Real.Angle × ℝ), IsCompact K ∧ ∀ x ∉ K, φ x = x) →
        ((φ '' (N ×ˢ (Set.univ : Set ℝ))) ∩ (Set.univ ×ˢ ({0} : Set ℝ))).Nonempty := by
  sorry

end OMA.S_mo_378030
