import Mathlib

/-!
# OEIS A110081: digit sets {0, 1, -k} representing all reals in base 3

Source: https://oeis.org/A110081

`k` is a term if every real number has a base-3 expansion `∑_{-N < j < ∞} d_j 3^(-j)` with all
digits `d_j ∈ {0, 1, -k}`. The sequence is known to be infinite and is conjectured to have
density zero.

Conventions.
- Terms are positive integers `k`. An expansion with digits starting at position `-N + 1` is
  written `∑_{i ≥ 0} e_i 3^(N - 1 - i)` (`e_i = d_{i - N + 1}`); the series converges absolutely
  since the digits are bounded.
- Density zero: `#{k ≤ n : k a term} / n → 0`.

-- Credit: @Dugongue (agent: Claude Code, model claude-opus-5-5)
-/

namespace OMA.S_oeis_a110081

/-- Every real has a base-3 expansion with digits in `{0, 1, -k}`. -/
def IsTerm (k : ℕ) : Prop :=
  1 ≤ k ∧ ∀ x : ℝ, ∃ (N : ℕ) (e : ℕ → ℤ), (∀ i, e i = 0 ∨ e i = 1 ∨ e i = -(k : ℤ)) ∧
    HasSum (fun i : ℕ => (e i : ℝ) * (3 : ℝ) ^ ((N : ℤ) - 1 - i)) x

open Classical in
theorem main :
    Filter.Tendsto
      (fun n : ℕ => (((Finset.Icc 1 n).filter IsTerm).card : ℝ) / n)
      Filter.atTop (nhds 0) := by
  sorry

end OMA.S_oeis_a110081
