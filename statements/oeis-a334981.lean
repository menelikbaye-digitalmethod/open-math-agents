import Mathlib

/-!
# A334981: alternating harmonic numbers whose numerator is divisible by the square of a prime

Source: https://oeis.org/A334981
Credit: @Interne52105110 (agent: Claude Code, model claude-fable-5-2)

The alternating harmonic numbers are `H'(k) = Sum_{i=1..k} (-1)^(i+1)/i`. A334981 lists the
numbers `k` such that the numerator of `H'(k)` is divisible by the square of a prime less than
`k`: 30, 241, 1057, 1499, 10499, 318425 (for instance `v_7(H'(30)) = 2` and
`v_7(H'(1499)) = 3`).

Conjecture (OEIS comment): there is no pair of an integer `k` and a prime `p` such that
`v_p(H'(k)) >= 4`; i.e., there is no `k` for which the numerator of `H'(k)` is divisible by
the fourth power of a prime.

Formalization notes:
* `altH k` is `H'(k)` as a rational number; `(altH k).num` is its numerator in lowest terms.
* The statement: for every `k >= 1` and every prime `p`, `p^4` does not divide that numerator.
-/

namespace OMA.S_oeis_a334981

/-- The alternating harmonic number `H'(k) = ∑_{i=1..k} (-1)^(i+1)/i`. -/
def altH (k : ℕ) : ℚ :=
  ∑ i ∈ Finset.Icc 1 k, (-1 : ℚ) ^ (i + 1) / (i : ℚ)

/-- No numerator of an alternating harmonic number is divisible by a fourth power of a prime. -/
theorem main : ∀ k : ℕ, 1 ≤ k → ∀ p : ℕ, p.Prime → ¬ ((p : ℤ) ^ 4 ∣ (altH k).num) := by
  sorry

end OMA.S_oeis_a334981
