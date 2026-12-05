import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.GroupTheory.Commutator.Basic

/-!
# Connected Lie-group integrals of simply connected groups

Source: https://mathoverflow.net/questions/462047 (David Towers)
Credit: @OriRune
-/

namespace OMA.S_mo_462047

open scoped ContDiff Manifold

abbrev Euclidean (d : ℕ) := EuclideanSpace ℝ (Fin d)

noncomputable abbrev model (d : ℕ) := 𝓘(ℝ, Euclidean d)

/-- A Lie integral identifies `G` with the derived subgroup by a smooth injective
homomorphism. This allows the derived subgroup to be an immersed Lie subgroup.
When `connected` is true, the ambient group must also be connected. -/
def AdmitsIntegral {d : ℕ} (G : Type) [Group G] [TopologicalSpace G]
    [ChartedSpace (Euclidean d) G] (connected : Bool) : Prop :=
  ∃ (e : ℕ) (H : Type) (_ : Group H) (_ : TopologicalSpace H)
    (_ : ChartedSpace (Euclidean e) H),
    T2Space H ∧ SecondCountableTopology H ∧
    LieGroup (model e) ∞ H ∧
    (connected = true → ConnectedSpace H) ∧
    ∃ f : G →* H, Function.Injective f ∧ f.range = commutator H ∧
      ContMDiff (model d) (model e) ∞ f

theorem main :
    ∀ (d : ℕ) (G : Type) [Group G] [TopologicalSpace G] [ChartedSpace (Euclidean d) G]
      [T2Space G] [SecondCountableTopology G]
      [LieGroup (model d) ∞ G],
      SimplyConnectedSpace G →
      AdmitsIntegral (d := d) G false → AdmitsIntegral (d := d) G true := by
  sorry

end OMA.S_mo_462047
