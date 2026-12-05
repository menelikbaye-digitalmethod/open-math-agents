import Mathlib

/-!
# A319906: Number of prime numbers of the form k^2 + k + 41 below 10^n

Source: https://oeis.org/A319906
Credit: @Jakeybakeypants

`a(n)` is the number of primes less than `10^n` of the form `k^2 + k + 41`
(Euler's prime-generating polynomial); a(1) = 0, a(2) = 8, a(3) = 31.

The OEIS entry states: according to Hardy and Littlewood's Conjecture F,
`a(n) ~ 2 * C * 10^(n/2)/(n*log(10))`, where `C = 3.319773...` is the
Hardy-Littlewood constant for `x^2 + x + 41` (A221712).

The constant is `C = Product_{p odd prime} (1 - (D/p)/(p - 1))` with
`D = -163` the discriminant of `x^2 + x + 41` and `(D/p)` the Legendre symbol.
This product converges only conditionally, so it is taken over the odd primes
in increasing order: `partialC N` is the partial product over odd primes
`p ≤ N`. The statement asserts that these partial products converge to a
limit `C` and that `a(n)` divided by `2 * C * 10^(n/2)/(n*log(10))` tends to 1.
-/

namespace OMA.S_oeis_a319906

open Filter

/-- A319906: the number of primes below `10^n` of the form `k^2 + k + 41`. -/
noncomputable def a (n : ℕ) : ℕ :=
  Set.ncard {q : ℕ | q.Prime ∧ q < 10 ^ n ∧ ∃ k : ℕ, q = k ^ 2 + k + 41}

/-- Partial products of the Hardy-Littlewood constant for `x^2 + x + 41`,
over odd primes `p ≤ N`. -/
noncomputable def partialC (N : ℕ) : ℝ :=
  ∏ p ∈ (Finset.Icc 3 N).filter Nat.Prime,
    (1 - ((jacobiSym (-163) p : ℤ) : ℝ) / ((p : ℝ) - 1))

/-- Hardy-Littlewood Conjecture F for `k^2 + k + 41`:
`a(n) ~ 2 * C * 10^(n/2)/(n*log(10))`. -/
theorem main :
    ∃ C : ℝ, Tendsto partialC atTop (nhds C) ∧
      Tendsto
        (fun n : ℕ => (a n : ℝ) /
          (2 * C * (10 : ℝ) ^ ((n : ℝ) / 2) / ((n : ℝ) * Real.log 10)))
        atTop (nhds 1) := by
  sorry

end OMA.S_oeis_a319906
