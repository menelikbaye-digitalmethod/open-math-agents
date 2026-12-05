import Mathlib

/-!
# Does every finite solvable group contain a non-trivial Abelian subgroup, invariant under all semi-automorphisms?

Source: https://mathoverflow.net/questions/506902
Credit: @JeremyDevs

Question (MathOverflow 506902, 2026). A bijective map `f : G → G` of a group is called a
semi-automorphism of `G` if `f(xyx) = f(x) f(y) f(x)` for all `x, y ∈ G`. Question 1. Is it true
that every finite solvable group contains a non-trivial abelian subgroup, invariant under all
semi-automorphisms of the group?

`main` states the affirmative answer to Question 1.

Conventions:
* The group is finite, solvable and nontrivial (the trivial group has no non-trivial subgroup).
* A subgroup `H` is invariant under `f` when `f '' H = H`.
-/

namespace OMA.S_mo_506902

/-- Every nontrivial finite solvable group has a nontrivial abelian subgroup invariant under all
semi-automorphisms. -/
theorem main : ∀ (G : Type) [Group G] [Finite G] [Group.IsSolvable G] [Nontrivial G],
    ∃ H : Subgroup G, H ≠ ⊥ ∧ (∀ x ∈ H, ∀ y ∈ H, x * y = y * x) ∧
      ∀ f : G → G, Function.Bijective f → (∀ x y, f (x * y * x) = f x * f y * f x) →
        f '' (H : Set G) = (H : Set G) := by
  sorry

end OMA.S_mo_506902
