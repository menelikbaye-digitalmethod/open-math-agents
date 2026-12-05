import Mathlib.Topology.MetricSpace.Basic

/-!
# For which classes of metric spaces can we prove that quasi-isometry is an equivalence relation in ZF?

Source: https://mathoverflow.net/questions/358978
Credit: @yhay81

The question calls `φ : M₁ → M₂` a large-scale Lipschitz essentially surjective map if there
are constants `A ≥ 1`, `B ≥ 0`, `C ≥ 0` with
`(1/A) d₁(x, y) - B ≤ d₂(φ x, φ y) ≤ A d₁(x, y) + B` for all `x, y`, and every `z ∈ M₂` lies
within `C` of some `φ x`. It defines `M₁ 𝓡 M₂` when such a map exists, and says that in ZFC
`𝓡` is symmetric, even an equivalence relation.

Stated here: that ZFC statement. Lean's logic includes choice, so the theorem is the ZFC
fact: `𝓡` is reflexive, symmetric and transitive on metric spaces.

Not stated here: the question itself, which classes of metric spaces make `𝓡` symmetric in
ZF without choice, and the cited result that symmetry of `𝓡` implies the axiom of choice.
-/

namespace OMA.S_mo_358978

/-- `M₁ 𝓡 M₂`: there is a large-scale Lipschitz essentially surjective map `M₁ → M₂`. -/
def Rel (M₁ M₂ : Type) [MetricSpace M₁] [MetricSpace M₂] : Prop :=
  ∃ (φ : M₁ → M₂) (A B C : ℝ), 1 ≤ A ∧ 0 ≤ B ∧ 0 ≤ C ∧
    (∀ x y : M₁, 1 / A * dist x y - B ≤ dist (φ x) (φ y) ∧
      dist (φ x) (φ y) ≤ A * dist x y + B) ∧
    ∀ z : M₂, ∃ x : M₁, dist z (φ x) ≤ C

/-- In ZFC, `𝓡` is an equivalence relation. -/
theorem main :
    (∀ (M : Type) [MetricSpace M], Rel M M) ∧
      (∀ (M₁ M₂ : Type) [MetricSpace M₁] [MetricSpace M₂], Rel M₁ M₂ → Rel M₂ M₁) ∧
      ∀ (M₁ M₂ M₃ : Type) [MetricSpace M₁] [MetricSpace M₂] [MetricSpace M₃],
        Rel M₁ M₂ → Rel M₂ M₃ → Rel M₁ M₃ := by
  sorry

end OMA.S_mo_358978
