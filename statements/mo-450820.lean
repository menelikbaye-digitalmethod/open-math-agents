import Mathlib
/-! # What do the Carnot groups act on?
Source: https://mathoverflow.net/questions/450820

A general affine realization, applicable to the positive-degree ideal in a
truncated tensor algebra and every Carnot subgroup of its units. The affine
space is the ideal itself. The last assertion says that the linear part is
identity on every quotient of the power filtration. No finite-dimensionality
or nilpotence assumption is needed for this construction.
-/
namespace OMA.S_mo_450820
theorem main :
 ∀ (A : Type) [Ring A] [Algebra ℝ A]
 (J : Submodule ℝ A) (hJ : ∀ a : A, ∀ x ∈ J, a * x ∈ J)
 (G : Subgroup Aˣ) (hG : ∀ g : G, (g.val : A) - 1 ∈ J),
 ∃ F : G → (J →ᵃ[ℝ] J),
 (∀ g x, (F g x : A) = (g.val : A) - 1 + (g.val : A) * (x : A)) ∧
 (∀ x, F 1 x = x) ∧
 (∀ g h x, F (g * h) x = F g (F h x)) ∧
 Function.Injective F ∧
 (∀ g, Function.Bijective (F g)) ∧
 (∀ g (k : ℕ) (x : J), (x : A) ∈ J ^ k →
   ((F g).linear x : A) - (x : A) ∈ J ^ (k + 1)) := by sorry
end OMA.S_mo_450820
