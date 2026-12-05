import Mathlib

namespace OMA.S_arxiv_2408_10447

open scoped BigOperators

/-- Truncate the logarithmic integral expansion just before the term
indexed by `floor (kappa * log x)`, and add the indicated fraction of
that term. -/
private noncomputable def truncation (x kappa weight : ℝ) : ℝ :=
  let logX := Real.log x
  let m := ⌊kappa * logX⌋₊
  x / logX *
    (∑ j ∈ Finset.range m, (j.factorial : ℝ) / logX ^ j) +
  weight * x / logX * ((m.factorial : ℝ) / logX ^ m)

private noncomputable def fractionalIndex (x kappa : ℝ) : ℝ :=
  kappa * Real.log x - (⌊kappa * Real.log x⌋₊ : ℝ)

/-- Gomez, arXiv:2408.10447, Conjectures 31 and 32
(https://arxiv.org/html/2408.10447).
For every real `x ≥ e`, both pairs of half-order truncated logarithmic
integral approximations bound the number of primes at most `x`.
The two truncation parameters are the roots of
`kappa * (1 - log kappa) = 1 / 2` in the intervals specified in
Definitions 12–15 and Section 2.3. -/
theorem main :
    ∃ lower upper : ℝ,
      0 < lower ∧ lower < 1 ∧ 1 < upper ∧ upper < Real.exp 1 ∧
      lower * (1 - Real.log lower) = 1 / 2 ∧
      upper * (1 - Real.log upper) = 1 / 2 ∧
      ∀ x : ℝ, Real.exp 1 ≤ x →
        let primeCount := (Nat.primeCounting ⌊x⌋₊ : ℝ)
        truncation x lower 0 ≤ primeCount ∧
        primeCount ≤ truncation x upper 1 ∧
        truncation x lower (fractionalIndex x lower) ≤ primeCount ∧
        primeCount ≤ truncation x upper (fractionalIndex x upper) := by
  sorry

end OMA.S_arxiv_2408_10447
