import Mathlib

/-!
# When a Whitney stratification has no stratum of codimension one?
Source: https://mathoverflow.net/questions/137839

An explicit affirmative example (so orientation does not exclude codimension
one). The compact trivial group acts on the oriented real line by scalar action.
The strata are an open submanifold U and the point {0}. Openness and the singleton
condition give smooth embedded submanifolds of dimensions one and zero.

We give a stronger, constant-tangent certificate for Whitney (a) and (b):
the actual tangent cones at every point of U are the ambient vector space,
the tangent cone at the lower stratum is zero, and every secant line from the
lower to the upper stratum is the ambient vector space. Thus all limiting
tangent and secant spaces are constant, with the required inclusions. The
frontier condition is recorded by closure U = X. Orientation preservation is
expressed by positivity of the derivative of each action map, and smoothness
by ContDiff. The final rank equation says that the lower stratum has
codimension one in X, not merely in an unrelated ambient space.
-/
namespace OMA.S_mo_137839

def tangent (S : Set ℝ) (x : ℝ) : Submodule ℝ ℝ :=
  Submodule.span ℝ (tangentConeAt ℝ S x)

theorem main :
    ∃ (X U : Set ℝ),
      X = Set.Ici 0 ∧ U = Set.Ioi 0 ∧
      X = U ∪ ({0} : Set ℝ) ∧ Disjoint U ({0} : Set ℝ) ∧
      U.Nonempty ∧ IsOpen U ∧ closure U = X ∧
      IsCompact (Set.univ : Set Unit) ∧
      (∀ g : Unit, ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ => g • x) ∧
        (∀ x : ℝ, 0 < deriv (fun y : ℝ => g • y) x) ∧
        (∀ x : ℝ, (g • x ∈ U ↔ x ∈ U) ∧ (g • x = 0 ↔ x = 0))) ∧
      (∀ x ∈ U, tangentConeAt ℝ U x = Set.univ) ∧
      tangent ({0} : Set ℝ) 0 = ⊥ ∧
      (∀ x ∈ U, Submodule.span ℝ ({x - 0} : Set ℝ) = ⊤) ∧
      (∀ x ∈ U, Module.finrank ℝ (tangent U x) =
        Module.finrank ℝ (tangent ({0} : Set ℝ) 0) + 1) := by
  sorry

end OMA.S_mo_137839
