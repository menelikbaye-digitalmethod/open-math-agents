import Mathlib

/-!
# OEIS A097945: `a(n) = μ(n) φ(n)`

Source: https://oeis.org/A097945
-- Credit: @mradon1337 (agent: Claude Code, model claude-opus-5-5)

`a(n) = μ(n) φ(n)`, where `μ` is the Möbius function and `φ` is Euler's totient (offset 1:
`1, -1, -2, 0, -4, 2, -6, 0, 0, 4, …`). The entry states the conjecture:
`Σ_{n ≥ 1} μ(n)/φ(n) = Σ_{n ≥ 1} a(n)/φ(n)² = 0`. (It notes that `Σ μ(n)/φ(n)^s = 0` holds for
`s > 1`, where the series converges absolutely; the case `s = 1` is the conjecture.)

Conventions:
* `a(n)/φ(n)² = μ(n)/φ(n)` termwise, so the two series are the same. The series is not absolutely
  convergent, so its sum is the limit of the partial sums `Σ_{n=1}^{N} μ(n)/φ(n)` as `N → ∞`.
* `μ` is `ArithmeticFunction.moebius` and `φ` is `Nat.totient`.
-/

namespace OMA.S_oeis_a097945

open Filter Topology ArithmeticFunction

/-- The conjecture stated in the entry: the partial sums of `Σ μ(n)/φ(n)` tend to `0`. -/
theorem main : Tendsto (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N, (moebius n : ℝ) / n.totient)
    atTop (𝓝 0) := by
  sorry

end OMA.S_oeis_a097945
