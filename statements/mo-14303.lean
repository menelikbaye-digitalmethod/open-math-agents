import Mathlib

/-!
# Unbounded energy growth in a Hamiltonian system

Source: Vadim, MathOverflow question 14303, https://mathoverflow.net/questions/14303.
Credit: @francescog91

The integer part denotes the floor. At the jumps of the acceleration, the equation
is interpreted in the integral sense: the velocity is locally absolutely continuous,
and its derivative equals the given acceleration almost everywhere.
-/

namespace OMA.S_mo_14303

theorem main :
    ∃ x v : ℝ → ℝ,
      Continuous x ∧ Continuous v ∧
      (∀ t : ℝ, x t = x 0 + ∫ s in (0 : ℝ)..t, v s) ∧
      (∀ t : ℝ, v t = v 0 + ∫ s in (0 : ℝ)..t, (-1 : ℝ) ^ (⌊s⌋ + ⌊x s⌋)) ∧
      ¬ BddAbove (Set.range fun t => |v t|) := by
  sorry

end OMA.S_mo_14303

