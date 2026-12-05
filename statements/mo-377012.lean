import Mathlib

/-!
# An identity for the Lambert W function

Source: https://mathoverflow.net/questions/377012

For all real `x` in `(-1 / e, 0)`, the bilaterally summed series
`∑_{k = -∞}^∞ 1 / (1 + W_k(x))` converges to `1 / 2`, where `W_k` denotes
the `k`-th branch of the complex Lambert `W` function (`w * exp w = x`).

Because `1 / (1 + W_k(x)) ~ -i / (2 * π * k)` as `k → ±∞`, the bilateral sum
is conditionally convergent and is stated as the symmetric partial-sum limit
`∑ k ∈ Finset.Icc (-N) N, 1 / (1 + W_k(x)) → 1 / 2` as `N → ∞`.

Conventions:
* On `(-1 / e, 0)`, `W_0(x)` is the unique real root in `(-1, 0)`,
  `W_{-1}(x)` is the unique real root in `(-∞, -1)`, for `k ≥ 1` `W_k(x)` is
  the unique root with imaginary part in `(2 * k * π, (2 * k + 1) * π)`, and
  for `k ≤ -2` `W_k(x)` is the unique root with imaginary part in
  `((2 * k + 1) * π, (2 * k + 2) * π)`.
-/

namespace OMA.S_mo_377012

/-- Specification of the `k`-th branch `W_k(x)` of the Lambert `W` function
for `x ∈ (-1 / e, 0)`. -/
def IsLambertWBranch (k : ℤ) (x : ℝ) (w : ℂ) : Prop :=
  w * Complex.exp w = (x : ℂ) ∧
    if k = 0 then w.im = 0 ∧ w.re ∈ Set.Ioo (-1 : ℝ) 0
    else if k = -1 then w.im = 0 ∧ w.re < (-1 : ℝ)
    else if 0 < k then w.im ∈ Set.Ioo (2 * (k : ℝ) * Real.pi) ((2 * (k : ℝ) + 1) * Real.pi)
    else w.im ∈ Set.Ioo ((2 * (k : ℝ) + 1) * Real.pi) ((2 * (k : ℝ) + 2) * Real.pi)

/-- The `k`-th branch `W_k(x)` of the Lambert `W` function for `x ∈ (-1 / e, 0)`. -/
noncomputable def lambertW (k : ℤ) (x : ℝ) : ℂ :=
  Classical.epsilon (IsLambertWBranch k x)

/-- For every `x ∈ (-1 / e, 0)`, the symmetric partial sums
`∑ k ∈ Icc (-N) N, 1 / (1 + W_k(x))` converge to `1 / 2`. -/
theorem main :
    ∀ x ∈ Set.Ioo (-Real.exp (-1)) 0,
      Filter.Tendsto
        (fun N : ℕ => ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (1 : ℂ) / (1 + lambertW k x))
        Filter.atTop (nhds ((1 : ℂ) / 2)) := by
  sorry

end OMA.S_mo_377012
