import Mathlib

/-!
# OEIS A093954: decimal expansion of Pi/(2*sqrt(2))

Source: https://oeis.org/A093954
Credit: Sudharsan Rajendiran

Peter Bala (Mar 03 2015) conjectured the asymptotic expansion
`Pi/(2*sqrt(2)) - Sum_{k = 0..n-1} (-1)^floor(k/2)/(2*k + 1) ~ 1/(2*n) - 3/(2*n)^3 + 57/(2*n)^5
- 2763/(2*n)^7 + ...`, where n is a multiple of 4 and the unsigned coefficients
`1, 3, 57, 2763, ...` are A000281 (the expansion of cos(x)/cos(2x)).

Conventions: we write n = 4m and read the expansion in the usual asymptotic (Poincaré) sense:
for every K, the error after the first K terms is `O(1/m^(2K+1))` as m tends to infinity.
A000281 is defined from its e.g.f. `cos(x)/cos(2x) = Sum_k E(k) x^(2k)/(2k)!`: comparing
coefficients in `cos(2x) * (Sum_k E(k) x^(2k)/(2k)!) = cos(x)` gives
`Sum_{j=0..k} C(2k,2j) (-4)^(k-j) E(j) = (-1)^k`.
-/

namespace OMA.S_oeis_a093954

/-- A000281(k), via `E(k) = (-1)^k - Sum_{j<k} C(2k,2j) (-4)^(k-j) E(j)`. -/
def E : ℕ → ℤ
  | k => (-1) ^ k - ∑ j : Fin k,
      have := j.isLt
      ((Nat.choose (2 * k) (2 * j) : ℤ) * (-4) ^ (k - j) * E j)

/-- The partial sum `Sum_{k = 0..n-1} (-1)^floor(k/2)/(2*k + 1)`. -/
noncomputable def S (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range n, (-1 : ℝ) ^ (k / 2) / (2 * k + 1)

theorem main : ∀ K : ℕ,
    Asymptotics.IsBigO Filter.atTop
      (fun m : ℕ => Real.pi / (2 * Real.sqrt 2) - S (4 * m) -
        ∑ j ∈ Finset.range K, (-1 : ℝ) ^ j * (E j : ℝ) / (2 * (4 * m : ℝ)) ^ (2 * j + 1))
      (fun m : ℕ => 1 / (m : ℝ) ^ (2 * K + 1)) := by
  sorry

end OMA.S_oeis_a093954
