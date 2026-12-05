import Mathlib

/-!
# A337606: the Gaussian twin prime constant, the Hardy-Littlewood constant for A096012

Source: https://oeis.org/A337606
Credit: @Jakeybakeypants

The constant is
`c = (Pi^2/8) * Product_{primes p == 1 (mod 4)} (1 - 4/p)*((p + 1)/(p - 1))^2
   = 0.487622778111571768...`.

Gaussian twin primes on the line `x + i` are pairs of Gaussian primes of the
form `(m - 1 + i, m + 1 + i)`; the numbers `m` are the numbers such that
`(m-1)^2 + 1` and `(m+1)^2 + 1` are both prime (A096012 plus 1).

The OEIS entry states: Shanks (1960) conjectured that the number of these
pairs with `m <= x` is asymptotic to `c * li_2(x)`, where
`li_2(x) = Integral_{t=2..x} (1/log(t)^2) dt` and `c` is this constant.

The asymptotic equivalence is stated as: the ratio of the count to
`c * li_2(x)` tends to `1` as `x` tends to infinity.
-/

namespace OMA.S_oeis_a337606

open Filter

/-- The Gaussian twin prime constant. -/
noncomputable def c : ℝ :=
  Real.pi ^ 2 / 8 *
    ∏' p : {p : ℕ // p.Prime ∧ p % 4 = 1},
      (1 - 4 / ((p : ℕ) : ℝ)) * ((((p : ℕ) : ℝ) + 1) / (((p : ℕ) : ℝ) - 1)) ^ 2

/-- The number of `m` with `1 ≤ m ≤ x` such that `(m-1)^2 + 1` and
`(m+1)^2 + 1` are both prime. -/
noncomputable def count (x : ℕ) : ℕ :=
  ((Finset.Icc 1 x).filter fun m =>
    ((m - 1) ^ 2 + 1).Prime ∧ ((m + 1) ^ 2 + 1).Prime).card

/-- Shanks's conjecture: `count x ~ c * li_2(x)`. -/
theorem main :
    Tendsto
      (fun x : ℕ =>
        (count x : ℝ) / (c * ∫ t in (2 : ℝ)..(x : ℝ), 1 / Real.log t ^ 2))
      atTop (nhds 1) := by
  sorry

end OMA.S_oeis_a337606
