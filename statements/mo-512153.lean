import Mathlib

/-!
# Continuous one-parameter groups of smooth diffeomorphisms

Source: https://mathoverflow.net/questions/512153 (Mauro Patrão, 2026-06-09; CC BY-SA).
Credit: @Toolbloxindex

Is every continuous homomorphism from $\mathbb{R}$ to the group of diffeomorphisms of a compact smooth manifold $M$ with the compact open topology given by the flow of a smooth vector field?

Conventions: Time is additive real time with its usual topology. The manifold is compact,
Hausdorff, and second countable, with a smooth atlas modeled on real Euclidean space of a
fixed finite dimension and with no boundary. Diffeomorphisms are Mathlib `Diffeomorph`s of
class `∞`, with group laws expressed using identity and composition. The compact-open
topology is induced by the forward-map inclusion into `ContinuousMap M M`. A smooth
vector field is a section of `TangentBundle` whose map into the total space is
`ContMDiff` of class `∞`. Each orbit is a global `IsMIntegralCurve` of the same field,
starting at its base point by the identity law.

Not stated here: The introductory observation about Lie groups and the comment-thread ODE example.
-/

namespace OMA.S_mo_512153

open scoped Manifold ContDiff

theorem main :
    ∀ (n : ℕ) (M : Type*) [TopologicalSpace M] [T2Space M]
      [SecondCountableTopology M] [CompactSpace M]
      [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M],
    ∀ φ : ℝ → Diffeomorph (𝓡 n) (𝓡 n) M M ∞,
      ((φ 0 = Diffeomorph.refl (𝓡 n) M ∞ ∧
        (∀ s t : ℝ, φ (s + t) = (φ t).trans (φ s)) ∧
        Continuous (fun t : ℝ => (⟨φ t, (φ t).continuous⟩ : ContinuousMap M M))) →
        ∃ V : (x : M) → TangentSpace (𝓡 n) x,
          ContMDiff (𝓡 n) (𝓡 n).tangent ∞ (fun x => (⟨x, V x⟩ : TangentBundle (𝓡 n) M)) ∧
          ∀ x : M, IsMIntegralCurve (fun t : ℝ => φ t x) V) := by
  sorry

end OMA.S_mo_512153
