import Mathlib
/-!
# Convex subsets of infinite dimensional spaces up homeomorphism
Source: https://mathoverflow.net/questions/156721
Credit: @Aryan-Poonacha
“Do they belong to infinitely many homeomorphism types?” This concerns the
non-completely-metrizable convex subsets in the question. No other decidable ask is
omitted. The question had no accepted answer on 2026-11-29 UTC. The answer and proof
here are this submission’s own. Fréchet spaces are taken over the reals.
Infinite dimension refers to the dimension of the span. On these separable metrizable
subspaces, being Polish is equivalent to being completely metrizable.
-/
namespace OMA.S_mo_156721

open TopologicalSpace

theorem main :
    ∃ X : ℕ → TopCat.{0},
      (∀ n : ℕ, ∃ (E : Type) (u : UniformSpace E) (g : AddCommGroup E),
        letI : UniformSpace E := u
        letI : AddCommGroup E := g
        ∃ m : Module ℝ E,
          letI : Module ℝ E := m
          IsUniformAddGroup E ∧ ContinuousSMul ℝ E ∧
            LocallyConvexSpace ℝ E ∧ MetrizableSpace E ∧
            CompleteSpace E ∧ SeparableSpace E ∧
            ∃ C : Set E, Convex ℝ C ∧
              ¬ FiniteDimensional ℝ (Submodule.span ℝ C) ∧
              ¬ LocallyCompactSpace C ∧ ¬ PolishSpace C ∧
              Nonempty ((X n) ≃ₜ C)) ∧
      Pairwise (fun i j : ℕ => ¬ Nonempty ((X i) ≃ₜ (X j))) := by
  sorry

end OMA.S_mo_156721
