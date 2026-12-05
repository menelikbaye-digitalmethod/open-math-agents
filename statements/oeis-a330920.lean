import Mathlib

/-!
# A330920: steps to reach 1 under the Collatz-inspired map `f n = 6 * n + 5 - n % 5`

Source: https://oeis.org/A330920

For `d = 5` the entry's program defines

`f(n) = n / d` if `n % d = 0`, and `f(n) = (d + 1) * n + d - n % d` otherwise,

and `a(n)` is the number of applications of `f` needed to reach `1`, or `-1` if `1` is
never reached. (The prose in the name writes the second branch as `6 * n + 5 - n % 5`
without singling out `n % 5 = 0`; the program is what the b-file follows, and it is the
reading used below. For `n % 5 != 0`, `6 * n + 5 - n % 5` is the least multiple of `5`
that exceeds `6 * n`, so the next step divides by `5`.)

Conjecture: the `-1` case never occurs, i.e. every positive integer reaches `1`. The
b-file gives `a(n) >= 0` for all `1 <= n <= 68`, with `a(1) = 0`, `a(2) = 7`,
`a(7) = 31`, `a(31) = 129`, `a(43) = 144`, `a(68) = 121`.

The entry states this only implicitly, through the `-1` convention of its name and the
`-1` return value of its program; the claim below is that convention made explicit. It
is the `d = 5` analogue of the Collatz conjecture, which is the `d = 2` case (A006577);
the entry cites Carnielli, Some natural generalizations of the Collatz problem (2015).
-/

namespace OMA.S_oeis_a330920

/-- The Collatz-inspired map of A330920: divide by `5` when `5` divides `n`, otherwise jump
to the least multiple of `5` that exceeds `6 * n`, namely `6 * n + 5 - n % 5`. -/
def f (n : ℕ) : ℕ := if 5 ∣ n then n / 5 else 6 * n + 5 - n % 5

/-- Conjecture (A330920): every positive integer reaches `1` under iteration of `f`, so the
value `-1` of the sequence (meaning `1` is never reached) never occurs. -/
theorem main : ∀ n : ℕ, 1 ≤ n → ∃ k : ℕ, f^[k] n = 1 := by
  sorry

end OMA.S_oeis_a330920
