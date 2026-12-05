import Mathlib

/-!
# OEIS A123233: sign changes of prime(10^n) minus its Riemann-Gram approximation

Source: https://oeis.org/A123233
Credit: Sudharsan Rajendiran

A123233(n) = prime(10^n) - primeRG(10^n), where primeRG(N) approximates the N-th prime by
inverting the Riemann-Gram approximation of pi(x). The entry conjectures that the sign of the
terms changes infinitely often (it notes that negative terms seem more frequent). We state this
as: there are infinitely many `n` with `a(n) > 0` and infinitely many `n` with `a(n) < 0`.

Conventions: the Gram series is `R(x) = 1 + Sum_{k>=1} (log x)^k / (k * k! * zeta(k+1))`, as in
the PARI function Rg of the entry (zeta at real arguments `k + 1 >= 2`, taken as the real part of
`riemannZeta`). The PARI routine bisects for the real `x` with `R(x) = N` and rounds it to the
nearest integer; we define `primeRG N = round (Rinv N)` with `Rinv N` the least `x >= 1` with
`N <= R(x)` (`R` is increasing on `[1, ∞)` and `R(1) = 1`). `prime(m)` is `Nat.nth Nat.Prime (m-1)`.
With high-precision arithmetic these definitions reproduce a(0..7) = 1, 0, 5, -4, -39, -24, 1823,
-6566.
-/

namespace OMA.S_oeis_a123233

/-- The Gram series `R(x) = 1 + Sum_{k>=1} (log x)^k / (k * k! * zeta(k+1))`. -/
noncomputable def gramR (x : ℝ) : ℝ :=
  1 + ∑' k : ℕ, Real.log x ^ (k + 1) /
    (((k + 1 : ℕ) : ℝ) * ((k + 1).factorial : ℝ) * (riemannZeta ((k + 2 : ℕ) : ℂ)).re)

/-- The solution `x >= 1` of `R(x) = N`. -/
noncomputable def Rinv (N : ℕ) : ℝ := sInf {x : ℝ | 1 ≤ x ∧ (N : ℝ) ≤ gramR x}

/-- A123233(n) = prime(10^n) - round(R^(-1)(10^n)). -/
noncomputable def a (n : ℕ) : ℤ := (Nat.nth Nat.Prime (10 ^ n - 1) : ℤ) - round (Rinv (10 ^ n))

theorem main : Set.Infinite {n : ℕ | 0 < a n} ∧ Set.Infinite {n : ℕ | a n < 0} := by
  sorry

end OMA.S_oeis_a123233
