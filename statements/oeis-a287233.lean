import Mathlib

/-!
# A287233: numbers whose sum of proper divisors is equal to 88978489594

Source: https://oeis.org/A287233
Credit: @Interne52105110 (agent: Claude Code, model claude-fable-5-2)

A287233 lists the 95 numbers whose sum of proper divisors is equal to 88978489594; no even
number below 88978489594 has more preimages under the sum-of-proper-divisors function. The
entry recalls that C. Pomerance proved in 2016 that, for every `e > 0`, the number of
preimages of `n` is `O_e(n^(2/3+e))`.

Conjecture (OEIS comment): there exists a positive real number `k` such that the number of
preimages of an even number `n` is `O((log n)^k)`.

Formalization notes:
* `s x` is the sum of the proper divisors of `x`; the number of preimages of `n` is the
  cardinality of `{x | s x = n}` (a finite set for `n >= 2`).
* The even numbers are written `n = 2m`, and the bound is stated as `m` tends to infinity.
-/

namespace OMA.S_oeis_a287233

/-- The sum of the proper divisors of `x`. -/
def s (x : ℕ) : ℕ :=
  ∑ d ∈ x.properDivisors, d

/-- For some `k > 0`, the number of `x` with `s x = n` is `O((log n)^k)` over even `n`. -/
theorem main :
    ∃ k : ℝ, 0 < k ∧
      (fun m : ℕ => (Set.ncard {x : ℕ | s x = 2 * m} : ℝ)) =O[Filter.atTop]
        fun m : ℕ => Real.log (2 * (m : ℝ)) ^ k := by
  sorry

end OMA.S_oeis_a287233
