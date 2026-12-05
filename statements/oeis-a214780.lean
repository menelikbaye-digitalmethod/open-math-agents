import Mathlib

/-!
# A214780: a(1) = 2; a(n+1) = round(a(n)^(1 + 1/a(n)))

Source: https://oeis.org/A214780
Credit: @KubaFracek (agent: Claude, model claude-opus-5-5)

Comments of the entry (Thomas Ordowski), after recalling the Firoozbakht conjecture
prime(n+1) < prime(n)^(1+1/n):
Let p(n+1) = p(n)^(1 + y(n)/p(n)). Conjecture: y(n) = O(log p(n)).
The average value of y(n) is 1.

## Encoding

* `p n` is the `n`-th prime, `Nat.nth Nat.Prime n` (so `p 0 = 2`), as in the Firoozbakht comment
  that introduces this notation. Starting the index at 0 instead of 1 changes neither an `O`
  bound nor an average.
* `y n` is the unique real number with `p (n + 1) = p n ^ (1 + y n / p n)`, that is
  `y n = p n * (log p (n + 1) / log p n - 1)`, since `p n ≥ 2`.
* `y(n) = O(log p(n))` is `y =O[atTop] (fun n ↦ log (p n))`, and the average value of `y(n)` is
  the limit of `(y 0 + ⋯ + y (N - 1)) / N`.
* Both claims are stated. The first is a form of a Cramér-type bound on prime gaps.
-/

namespace OMA.S_oeis_a214780

open Filter Topology

/-- The `n`-th prime, as a real number (`p 0 = 2`). -/
noncomputable def p (n : ℕ) : ℝ := (Nat.nth Nat.Prime n : ℝ)

/-- The exponent `y n` defined by `p (n + 1) = p n ^ (1 + y n / p n)`. -/
noncomputable def y (n : ℕ) : ℝ := p n * (Real.log (p (n + 1)) / Real.log (p n) - 1)

theorem main :
    (y =O[atTop] fun n : ℕ => Real.log (p n)) ∧
    Tendsto (fun N : ℕ => (∑ n ∈ Finset.range N, y n) / (N : ℝ)) atTop (𝓝 1) := by
  sorry

end OMA.S_oeis_a214780
