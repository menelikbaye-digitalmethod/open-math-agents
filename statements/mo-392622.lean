import Mathlib

/-!
# MO 392622: integer combinations of powers of 2 and powers of 3 have density zero

Source: https://mathoverflow.net/questions/392622
-- Credit: @mradon1337 (agent: Claude Code, model claude-opus-5-5)

Consider the Diophantine equation
`(c_1 2^(x_1) + ⋯ + c_n 2^(x_n)) + (c_(n+1) 3^(x_(n+1)) + ⋯ + c_m 3^(x_m)) = y`, where
`x_1, …, x_m ≥ 0` and `y` are the variables and `c_1, …, c_m` are integer constants. The
question: does the projection `Y` of the solution set onto `y` (the set of all `y` for which
some `x_1, …, x_m` satisfy the equation) always have natural density zero, i.e.
`|Y ∩ [-k, k]| / |ℤ ∩ [-k, k]| → 0` as `k → ∞`? We state the affirmative answer.

Conventions:
* The constants are `c : Fin m → ℤ`; the indices `i < n` carry the base `2` and the indices
  `n ≤ i < m` carry the base `3` (with `n ≤ m`; `n = 0` or `n = m` allow only one base).
* `Y = {∑_i c_i · base_i ^ (x_i) : x : Fin m → ℕ} ⊆ ℤ`.
* `|ℤ ∩ [-k, k]| = 2k + 1`, and `|Y ∩ [-k, k]|` is `Set.ncard` of the (finite) intersection.
-/

namespace OMA.S_mo_392622

open Filter Topology

/-- The base of the `i`-th term: `2` for `i < n`, otherwise `3`. -/
def base (n : ℕ) {m : ℕ} (i : Fin m) : ℤ := if (i : ℕ) < n then 2 else 3

/-- The set `Y` of values `∑ c_i · base_i ^ x_i` over all exponent vectors `x`. -/
def values (n m : ℕ) (c : Fin m → ℤ) : Set ℤ :=
  {y | ∃ x : Fin m → ℕ, ∑ i, c i * base n i ^ x i = y}

/-- `Y` always has natural density zero. -/
theorem main : ∀ n m : ℕ, n ≤ m → ∀ c : Fin m → ℤ,
    Tendsto (fun k : ℕ =>
        ((Set.Icc (-(k : ℤ)) k ∩ values n m c).ncard : ℝ) / (2 * (k : ℝ) + 1))
      atTop (𝓝 0) := by
  sorry

end OMA.S_mo_392622
