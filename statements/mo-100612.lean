import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Homotopy.Contractible

/-!
# Contractible open sets with path-connected level sets

Source: Juan Ahtziri, https://mathoverflow.net/questions/100612/contractible-open-sets
Credit: @Mmexicann

The function is continuous and attains its global minimum at a unique point.
Path-connectedness is required for every nonempty level set, with the topology
inherited from the open set. For example, squared distance from the origin on
the open unit ball in the plane has a unique minimizer and path-connected
nonempty level sets.
-/

namespace OMA.S_mo_100612

theorem main :
    ∀ (n : ℕ) (U : Set (EuclideanSpace ℝ (Fin n))), IsOpen U →
      ContractibleSpace U →
      ∀ f : U → ℝ, Continuous f →
        (∃! x : U, ∀ y : U, f x ≤ f y) →
        (∀ t ∈ Set.range f, IsPathConnected (f ⁻¹' ({t} : Set ℝ))) →
        Nonempty (U ≃ₜ EuclideanSpace ℝ (Fin n)) := by
  sorry

end OMA.S_mo_100612
