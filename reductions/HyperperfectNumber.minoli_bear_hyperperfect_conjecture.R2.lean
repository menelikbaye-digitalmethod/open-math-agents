import FormalConjectures.Wikipedia.HyperperfectNumber
import Mathlib
/-!
# Reduction HyperperfectNumber.minoli_bear_hyperperfect_conjecture.R2: split off the `k` with a known small witness
Every `k` in `{1, 2, 3, 6, 11, 12, 18, 30}` has a `k`-hyperperfect number below `11000`
(`6, 21, 325, 301, 10693, 697, 1333, 3901`), checked by computation.
* `H1`: `k` in that set;
* `H2`: every other `k ≥ 1` (the open core).
-/
-- Credit: @dogaozden
namespace OMA.R_HyperperfectNumber_minoli_bear_hyperperfect_conjecture_R2
open HyperperfectNumber

/-- The `k` with an explicit small witness. -/
def H1 : Prop := ∀ k ∈ ({1, 2, 3, 6, 11, 12, 18, 30} : Finset ℕ), ∃ n, IsHyperperfect k n

/-- All other `k ≥ 1` (the open core). -/
def H2 : Prop := ∀ k ≥ 1, k ∉ ({1, 2, 3, 6, 11, 12, 18, 30} : Finset ℕ) → ∃ n, IsHyperperfect k n

theorem main : H1 → H2 → type_of% @HyperperfectNumber.minoli_bear_hyperperfect_conjecture := by
  intro h1 h2 k hk
  by_cases hS : k ∈ ({1, 2, 3, 6, 11, 12, 18, 30} : Finset ℕ)
  · exact h1 k hS
  · exact h2 k hk hS

end OMA.R_HyperperfectNumber_minoli_bear_hyperperfect_conjecture_R2
