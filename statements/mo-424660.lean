import Mathlib

/-!
# Duals of bounded continuous functions for comparable topologies

Source: https://mathoverflow.net/questions/424660

From the finer topology to the coarser one, the identity is a continuous bijection.
Composition with this bijection includes the coarse bounded continuous functions
isometrically into the finer ones. The canonical map on duals is therefore a
restriction map in the opposite direction, and every coarse functional has a
norm-preserving extension. Such an extension can fail to be unique even for
the zero and usual seminorms on the real line.
-/

namespace OMA.S_mo_424660

open BoundedContinuousFunction

abbrev CoarseReal := WithTopology ℝ ⊤

noncomputable def forgetTopology : C(ℝ, CoarseReal) :=
  ⟨WithTopology.toTopology _, continuous_of_indiscreteTopology⟩

theorem main :
    (∀ (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] (e : C(Y, X)),
      Function.Bijective e →
      ∀ l : StrongDual ℝ (X →ᵇ ℝ), ∃ L : StrongDual ℝ (Y →ᵇ ℝ),
        (∀ f : X →ᵇ ℝ, L (f.compContinuous e) = l f) ∧ ‖L‖ = ‖l‖) ∧
    (∃ l : StrongDual ℝ (CoarseReal →ᵇ ℝ),
      ∃ L₀ L₁ : StrongDual ℝ (ℝ →ᵇ ℝ), L₀ ≠ L₁ ∧
        (∀ f : CoarseReal →ᵇ ℝ, L₀ (f.compContinuous forgetTopology) = l f ∧
          L₁ (f.compContinuous forgetTopology) = l f) ∧ ‖L₀‖ = ‖l‖ ∧ ‖L₁‖ = ‖l‖) := by
  sorry

end OMA.S_mo_424660
