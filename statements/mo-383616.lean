import Mathlib

/-!
# When are indiscrete reflection groups Coxeter groups?

Source: https://mathoverflow.net/questions/383616
Credit: @Aryan-Poonacha

Is any such group $W$ a Coxeter group? I suspect not.
The generating reflections may have affine hyperplanes and their set may be infinite.
I use the standard normal-vector formula, allowing any Coxeter generators.
I leave out the separate questions about the orthogonal group and a sufficient
condition more general than discreteness. There was no accepted answer on
2026-11-29. Christian Gaetz suggested a negative answer in the question on
2021-02-10, and Moishe Kohan pointed to a different counterexample in the orthogonal group that day.
Only the Lean formalization of the answer is this submission's own. The proof uses the real line.
-/

namespace OMA.S_mo_383616

def IsPlaneReflection (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (r : Equiv.Perm E) : Prop :=
  ∃ (u : E) (c : ℝ), ‖u‖ = 1 ∧ ∀ x, r x = x - (2 * (inner ℝ x u - c)) • u

theorem main : ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (S : Set (Equiv.Perm E)),
    (∀ r ∈ S, IsPlaneReflection E r) → IsCoxeterGroup (Subgroup.closure S) := by
  sorry

end OMA.S_mo_383616
