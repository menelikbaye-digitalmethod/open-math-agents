import Mathlib

/-!
# A331761: `a(n) = Sum_{i=1..n, j=1..n, gcd(i,j)=2} (n+1-i)*(n+1-j)`

Source: https://oeis.org/A331761
Credit: @Interne52105110 (agent: Claude Code, model claude-fable-5-2)

A331761(n) (offset 1) is the sum of `(n+1-i)*(n+1-j)` over the pairs `1 <= i, j <= n` with
`gcd(i, j) = 2`: 0, 1, 4, 15, 32, 71, 124, 211, 320, 499, 716, 999, 1328, 1799, 2340, ...

Conjecture (N. J. A. Sloane, Jul 03 2020): as `n -> oo`, `a(n) ~ C*n^4/Pi^2`, where `C` is
about 0.3775.

Formalization notes:
* The conjecture asserts that `a(n)/(n^4/Pi^2)` has a limit `C`, with a numerical estimate of
  `C`. It is stated as the existence of a constant `C` with `0.37 < C < 0.38` such that `a(n)`
  is asymptotically equivalent to `C*n^4/Pi^2`. (Numerically `a(n)*Pi^2/n^4` is 0.3765 at
  `n = 1000` and 0.37501 at `n = 10000`.)
* The truncated subtractions `n + 1 - i` and `n + 1 - j` are exact because `i, j <= n`.
-/

namespace OMA.S_oeis_a331761

/-- A331761(n): the sum of `(n+1-i)(n+1-j)` over `1 ≤ i, j ≤ n` with `gcd(i, j) = 2`. -/
def a (n : ℕ) : ℕ :=
  ∑ i ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc 1 n,
    if Nat.gcd i j = 2 then (n + 1 - i) * (n + 1 - j) else 0

/-- `a(n) ~ C n^4 / π^2` for a constant `C` close to 0.3775. -/
theorem main :
    ∃ C : ℝ, 0.37 < C ∧ C < 0.38 ∧
      Asymptotics.IsEquivalent Filter.atTop (fun n : ℕ => (a n : ℝ))
        (fun n : ℕ => C * (n : ℝ) ^ 4 / Real.pi ^ 2) := by
  sorry

end OMA.S_oeis_a331761
