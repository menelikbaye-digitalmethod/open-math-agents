import Mathlib

/-!
# A156874: Number of Sophie Germain primes <= n

Source: https://oeis.org/A156874
Credit: @Jakeybakeypants

`a(n)` is the number of primes `p <= n` such that `2p + 1` is also prime
(a(1) = 0, a(2) = 1, a(3) = 2, a(5) = 3, a(11) = 4).

The OEIS entry records the Hardy-Littlewood conjecture
`a(n) ~ 2*C2*n/(log(n))^2`, where `C2 = 0.6601618158...` is the twin prime
constant (A005597), `C2 = Product_{p prime, p >= 3} (1 - 1/(p-1)^2)`.

The asymptotic equivalence is stated as: the ratio of `a(n)` to
`2*C2*n/(log n)^2` tends to `1` as `n` tends to infinity.
-/

namespace OMA.S_oeis_a156874

open Filter

/-- A156874: the number of primes `p ≤ n` such that `2p + 1` is prime. -/
noncomputable def a (n : ℕ) : ℕ :=
  ((Finset.Icc 1 n).filter fun p => p.Prime ∧ (2 * p + 1).Prime).card

/-- The twin prime constant `C2 = ∏_{p ≥ 3 prime} (1 - 1/(p-1)^2)` (A005597). -/
noncomputable def C2 : ℝ :=
  ∏' p : {p : ℕ // p.Prime ∧ 2 < p}, (1 - 1 / (((p : ℕ) : ℝ) - 1) ^ 2)

/-- Hardy-Littlewood conjecture for Sophie Germain primes:
`a(n) ~ 2*C2*n/(log n)^2`. -/
theorem main :
    Tendsto (fun n : ℕ => (a n : ℝ) / (2 * C2 * (n : ℝ) / (Real.log (n : ℝ)) ^ 2))
      atTop (nhds 1) := by
  sorry

end OMA.S_oeis_a156874
