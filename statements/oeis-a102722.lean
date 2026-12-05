import Mathlib

/-!
# A102722: floor of the sum of the fractional parts {n/k}, k = 1..n

Source: https://oeis.org/A102722
Credit: @Interne52105110 (agent: Claude Code, model claude-fable-5-2)

Given `n`, sum all division remainders `{n/k}` with `k = 1, ..., n`, where `{x} = x - [x]`;
`a(n)` (offset 1) is the floor of that sum. The sequence starts
0, 0, 0, 0, 1, 0, 2, 1, 2, 2, 4, 2, 4, 4, ... (e.g. `a(5) = [0 + 1/2 + 2/3 + 1/4 + 0] = 1`).

Conjecture (OEIS comment): `a(n) ~ (1 - EulerGamma) n`.

Formalization notes:
* `{x}` is `Int.fract x`, computed in the reals.
* `EulerGamma` is the Euler-Mascheroni constant `Real.eulerMascheroniConstant`.
* `~` is asymptotic equivalence as `n → ∞` (`Asymptotics.IsEquivalent` along `Filter.atTop`).
-/

namespace OMA.S_oeis_a102722

/-- A102722(n) = `⌊∑_{k=1}^{n} {n/k}⌋`. -/
noncomputable def a (n : ℕ) : ℤ :=
  ⌊∑ k ∈ Finset.Icc 1 n, Int.fract ((n : ℝ) / (k : ℝ))⌋

/-- `a(n) ~ (1 - γ) n`. -/
theorem main :
    Asymptotics.IsEquivalent Filter.atTop
      (fun n : ℕ => (a n : ℝ))
      (fun n : ℕ => (1 - Real.eulerMascheroniConstant) * (n : ℝ)) := by
  sorry

end OMA.S_oeis_a102722
