import Mathlib

/-!
# OEIS A347770: perfect, amicable and sociable numbers (aliquot cycle parity)

Source: https://oeis.org/A347770
Credit: Sudharsan Rajendiran

A347770 is the conjectured list of numbers which are perfect, amicable, or sociable, i.e. the
numbers `m` with `s^k(m) = m` for some `k ≥ 1`, where `s(m) = sigma(m) - m` is the sum of proper
divisors (A001065). The entry conjectures: there are no aliquot cycles containing even numbers and
odd numbers simultaneously, i.e. every aliquot cycle either has only even numbers or has only odd
numbers. We state this conjecture.

Conventions: `s m = ∑ d ∈ Nat.properDivisors m, d`. An aliquot cycle through `n > 0` is given by
`s^[k] n = n` with `k ≥ 1`; its members are the iterates `s^[i] n`, and they must all have the parity
of `n`. (`n > 0` excludes the trivial fixed point `s 0 = 0`.)
-/

namespace OMA.S_oeis_a347770

/-- The sum of proper divisors, A001065. -/
def s (m : ℕ) : ℕ := ∑ d ∈ Nat.properDivisors m, d

theorem main :
    ∀ n k : ℕ, 0 < n → 1 ≤ k → s^[k] n = n → ∀ i : ℕ, s^[i] n % 2 = n % 2 := by
  sorry

end OMA.S_oeis_a347770
