import Mathlib

/-!
# A004061: the Generalized Repunit Conjecture in base 5

Source: https://oeis.org/A004061
Credit: @ymontenegro

A004061 lists the numbers `k` such that `(5^k - 1)/4` is prime: 3, 7, 11, 13, 47, 127, ...
Comment (Paul Bourdelais, Apr 30 2018): "With the addition of the 19th prime in the sequence, the
new best linear fit to the sequence has G=0.4723, which is slightly closer to the conjectured limit
of G=0.56145948, A080130 (see link for Generalized Repunit Conjecture)." A080130 is the decimal
expansion of `exp(-γ)`.

The linked post (P. Bourdelais, "A Generalized Repunit Conjecture", NMBRTHRY list,
Jun 25 2009) says that the base-`b` repunit primes `Rb[n] = (b^p-1)/(b-1)` "will be distributed
near the best fit line Y = G * logb(logb(Rb[n])) + C, where limit n-> Inf, G = 1/e^gamma".

Formalization notes:
- `G N` is the least-squares slope of the points `(n, log_5 (log_5 R_5[n]))` for `n = 1, …, N`,
  where `R_5[n]` is the `n`-th base-5 repunit prime. This reading reproduces the published values.
  It gives slope `0.472299` for `N = 19`, as in the OEIS comment. For `N = 16` it gives slope
  `0.437111` and intercept `+0.086112`, matching the `b = 5` row of the 2009 post (`.43711`,
  `+.08611`).
  The formula displayed in the post has the axes swapped. Its own property 1 ("the number of
  Repunit primes less than or equal to x is about e^gamma * logb logb x") and the data both support
  this orientation.
- The slope does not change when the `x`-coordinates are shifted, so the choice of 1-based `n` is
  immaterial.
- A limit of `G N` presupposes infinitely many such primes. `main` states this explicitly, together
  with `G N → exp(-γ)` as `N → ∞`.
-/

namespace OMA.S_oeis_a004061

open Filter Topology

/-- The `n`-th term (0-indexed) of A004061: the `n`-th `k` such that `(5^k - 1)/4` is prime. -/
noncomputable def A004061 (n : ℕ) : ℕ := Nat.nth (fun k => ((5 ^ k - 1) / 4).Prime) n

/-- `Y n = log_5 (log_5 R_5[n+1])`, where `R_5[n+1] = (5^(A004061 n) - 1)/4` is the `(n+1)`-st
base-5 repunit prime. -/
noncomputable def Y (n : ℕ) : ℝ :=
  Real.logb 5 (Real.logb 5 (((5 ^ A004061 n - 1) / 4 : ℕ) : ℝ))

/-- `G N`: the least-squares slope of the `N` points `(n + 1, Y n)`, `n < N`. -/
noncomputable def G (N : ℕ) : ℝ :=
  ((N : ℝ) * ∑ n ∈ Finset.range N, ((n : ℝ) + 1) * Y n -
      (∑ n ∈ Finset.range N, ((n : ℝ) + 1)) * ∑ n ∈ Finset.range N, Y n) /
    ((N : ℝ) * ∑ n ∈ Finset.range N, ((n : ℝ) + 1) ^ 2 -
      (∑ n ∈ Finset.range N, ((n : ℝ) + 1)) ^ 2)

theorem main :
    {k : ℕ | ((5 ^ k - 1) / 4).Prime}.Infinite ∧
      Tendsto G atTop (𝓝 (Real.exp (-Real.eulerMascheroniConstant))) := by
  sorry

end OMA.S_oeis_a004061
