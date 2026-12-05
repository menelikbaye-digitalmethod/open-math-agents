import Mathlib

/-!
# Average of the Möbius function over the values p - 1

Source: https://mathoverflow.net/questions/339037
Credit: @jarrettbranch

The question: *I was wondering whether this result is in the bibliography and how one might go about
proving it: lim_{x→∞} (log x / x) Σ_{p ≤ x, p prime} μ(p-1) = 0.*

Conventions:
* `μ` is `ArithmeticFunction.moebius`, with values in `ℤ`. The sum is over primes `p ≤ x`, for real
  `x`; it equals the sum over primes `p ≤ ⌊x⌋₊`.
* `main` states the limit asked about.
-/

namespace OMA.S_mo_339037

/-- `Σ_{p ≤ x, p prime} μ(p - 1)`. -/
noncomputable def moebiusShiftedSum (x : ℝ) : ℝ :=
  ∑ p ∈ (Finset.range (⌊x⌋₊ + 1)).filter Nat.Prime, (ArithmeticFunction.moebius (p - 1) : ℝ)

/-- The statement of mo-339037: `(log x / x) Σ_{p ≤ x} μ(p - 1) → 0` as `x → ∞`. -/
theorem main : Filter.Tendsto (fun x : ℝ => Real.log x / x * moebiusShiftedSum x) Filter.atTop (nhds 0) := by
  sorry

end OMA.S_mo_339037
