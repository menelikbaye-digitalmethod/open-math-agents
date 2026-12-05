import Mathlib

/-!
# Restricted denominators and exact irrationality exponent

Daniel Eceizabarrena asks whether the Hausdorff dimension remains `1/s` after imposing
exact irrationality exponent `s` on approximations with powers of three as denominators.
Source: https://mathoverflow.net/questions/448890
Credit: @ihor-sokoliuk
-/

namespace OMA.S_mo_448890

def approximatingPairs (x s : ℝ) (denominators : Set ℕ) : Set (ℕ × ℕ) :=
  {a | 0 < a.2 ∧ a.2 ∈ denominators ∧ a.1.Coprime a.2 ∧
    |x - (a.1 : ℝ) / (a.2 : ℝ)| < 1 / (a.2 : ℝ) ^ s}

/-- Restricted approximations attain exponent s, and unrestricted ones attain no larger exponent. -/
def exactRestrictedSet (s : ℝ) : Set ℝ :=
  {x | x ∈ Set.Ioo 0 1 ∧ Irrational x ∧
    (approximatingPairs x s (Set.range fun n : ℕ => 3 ^ n)).Infinite ∧
    ∀ t : ℝ, s < t → (approximatingPairs x t Set.univ).Finite}

theorem main : ∀ s : ℝ, 2 ≤ s →
    dimH (exactRestrictedSet s) = ENNReal.ofReal (1 / s) := by
  sorry

end OMA.S_mo_448890
