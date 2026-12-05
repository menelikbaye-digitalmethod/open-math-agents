import Mathlib

/-! # Do most manifolds have symmetries? or not?
Source: https://mathoverflow.net/questions/398465

Interpretation: count homeomorphism classes of closed connected topological
manifolds, with dimension recorded. Finite samples are directed by inclusion.
The fraction without symmetry does not tend to one: beyond every finite
sample it can be made arbitrarily close to zero. Symmetries are continuous
finite-group actions; equivalently, nontrivial finite subgroups of homeomorphisms.
This addresses this particular counting interpretation, not a prescribed
probability measure or a fixed-dimension distribution.
-/
namespace OMA.S_mo_398465

structure ManifoldData where
  carrier : Type
  topology : TopologicalSpace carrier
  dimension : ℕ
  compact : @CompactSpace carrier topology
  connected : @ConnectedSpace carrier topology
  hausdorff : @T2Space carrier topology
  secondCountable : @SecondCountableTopology carrier topology
  charted : @ChartedSpace (EuclideanSpace ℝ (Fin dimension)) inferInstance carrier topology

instance (X : ManifoldData) : TopologicalSpace X.carrier := X.topology

def manifoldSetoid : Setoid ManifoldData where
  r X Y := X.dimension = Y.dimension ∧ Nonempty (X.carrier ≃ₜ Y.carrier)
  iseqv := ⟨fun _X => ⟨rfl, ⟨Homeomorph.refl _⟩⟩,
    fun ⟨h, ⟨e⟩⟩ => ⟨h.symm, ⟨e.symm⟩⟩,
    fun ⟨h, ⟨e⟩⟩ ⟨k, ⟨f⟩⟩ => ⟨h.trans k, ⟨e.trans f⟩⟩⟩

abbrev Classes := Quotient manifoldSetoid

noncomputable def Symmetric (c : Classes) : Prop :=
  ∃ X : ManifoldData, Quotient.mk manifoldSetoid X = c ∧
    ∃ G : Subgroup (X.carrier ≃ₜ X.carrier),
      Set.Finite (G : Set (X.carrier ≃ₜ X.carrier)) ∧ ∃ g ∈ G, g ≠ 1

open Classical in
theorem main : ∀ (base : Finset Classes) (N : ℕ),
    ∃ sample : Finset Classes, base ⊆ sample ∧ sample.Nonempty ∧
      N * (sample.filter (fun c => ¬ Symmetric c)).card ≤ sample.card := by sorry

end OMA.S_mo_398465
