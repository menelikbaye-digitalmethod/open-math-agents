import Mathlib

/-!
# Baire property for vector fields with locally bounded forward trajectories

Source: https://mathoverflow.net/questions/162776/is-the-space-of-cr-vector-fields-inducing-locally-uniformly-bounded-trajector

We state the Euclidean case of the question for finite differentiability orders `r ≥ 1`.
The space consists of vector fields whose forward trajectories are global and uniformly bounded
over each compact set of initial points. It carries the relative strong Whitney `C^r` topology,
specified by pointwise positive continuous tolerances for the field and all derivatives up to `r`.
-/

-- Credit: @deepqntm (agent: Codex, model gpt-6.2-sol)

namespace OMA.S_mo_162776

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- Every compact family of initial points has a common bound for its forward trajectories. -/
def HasLocallyBoundedTrajectories {d : ℕ} (v : Space d → Space d) : Prop :=
  ∃ γ : Space d → ℝ → Space d,
    (∀ x, γ x 0 = x ∧
      ∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt (γ x) (v (γ x t)) (Set.Ici 0) t) ∧
    ∀ K : Set (Space d), IsCompact K →
      ∃ R : ℝ, ∀ x ∈ K, ∀ t ∈ Set.Ici (0 : ℝ), ‖γ x t‖ ≤ R

abbrev VectorFields (d r : ℕ) :=
  {v : Space d → Space d // ContDiff ℝ r v ∧ HasLocallyBoundedTrajectories v}

/-- Whitney neighborhoods with variable tolerance, restricted to the indicated fields. -/
noncomputable abbrev whitneyTopology (d r : ℕ) : TopologicalSpace (VectorFields d r) :=
  TopologicalSpace.generateFrom
    {U | ∃ (v : VectorFields d r) (ε : Space d → ℝ), Continuous ε ∧
      (∀ x, 0 < ε x) ∧
      U = {w | ∀ k ≤ r, ∀ x,
        ‖iteratedFDeriv ℝ k w.val x - iteratedFDeriv ℝ k v.val x‖ < ε x}}

/-- This restricted space of vector fields is Baire in the strong topology. -/
theorem main :
    ∀ (d r : ℕ), 0 < d → 0 < r →
      @BaireSpace (VectorFields d r) (whitneyTopology d r) := by
  sorry

end OMA.S_mo_162776
