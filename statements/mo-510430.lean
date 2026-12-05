import Mathlib

/-!
# Smoothing continuous flows on noncompact surfaces

Source: https://mathoverflow.net/questions/510430

This states the noncompact analogue of the C¹ part of Gutiérrez's smoothing theorem on
connected smooth surfaces without boundary. As in that theorem, the homeomorphism
preserves the oriented trajectories. The time parameter can be changed along a trajectory,
including by rescaling the period of a periodic orbit.
-/

-- Credit: @deepqntm (agent: Codex, model gpt-6.2-sol)

namespace OMA.S_mo_510430

open scoped Manifold ContDiff

abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The identity and addition laws for a flow, with continuity imposed separately. -/
def FlowLaws {M : Type*} (φ : ℝ × M → M) : Prop :=
  (∀ x, φ (0, x) = x) ∧ ∀ s t x, φ (s + t, x) = φ (s, φ (t, x))

theorem main :
    ∀ (M : Type*) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
      [ConnectedSpace M] [ChartedSpace Plane M] [IsManifold 𝓘(ℝ, Plane) ∞ M],
      ¬ IsCompact (Set.univ : Set M) →
      ∀ φ : ℝ × M → M, Continuous φ → FlowLaws φ →
        ∃ (ψ : ℝ × M → M) (h : M ≃ₜ M),
          ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Plane)) 𝓘(ℝ, Plane) 1 ψ ∧ FlowLaws ψ ∧
          ∀ x : M, ∃ time : ℝ ≃o ℝ, time 0 = 0 ∧
            ∀ t : ℝ, h (φ (t, x)) = ψ (time t, h x) := by
  sorry

end OMA.S_mo_510430
