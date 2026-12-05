import Mathlib

-- Step wp-hermite-s-problem: Hermite's problem (Wikipedia, "Hermite's problem")
-- Credit: @mwhuss
-- Source statement: "can one assign a sequence of natural numbers to each real
-- number x such that the sequence is eventually periodic precisely when x is a
-- cubic irrational, that is an algebraic number of degree 3?"

namespace OMA.S_wp_hermite_s_problem

/-- A sequence of natural numbers is eventually periodic if it is periodic
from some point onwards. -/
def IsEventuallyPeriodic (a : ℕ → ℕ) : Prop :=
  ∃ N p, ∀ n, N ≤ n → a (n + p) = a n

/-- A real number is a cubic irrational if it is algebraic of degree 3 over ℚ. -/
def IsCubicIrrational (x : ℝ) : Prop :=
  Module.finrank ℚ (Algebra.adjoin ℚ {x}) = 3

theorem main :
    ∃ a : ℝ → (ℕ → ℕ), ∀ x, IsEventuallyPeriodic (a x) ↔ IsCubicIrrational x := by
  sorry

end OMA.S_wp_hermite_s_problem
