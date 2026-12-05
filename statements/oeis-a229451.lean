import Mathlib

/-!
# OEIS A229451: G.f. exp( Sum_{n>=1} (3n)!/n!^3 x^n/n )

Source: https://oeis.org/A229451
Credit: Sudharsan Rajendiran

A229451 is the expansion of `A(x) = exp( Sum_{n>=1} (3n)!/n!^3 x^n/n )`. The entry notes that
`A(x)^(1/6)` appears to have integer coefficients (A229452), and more generally, for
`A(m,x) := exp( Sum_{n >= 1} (mn)!/n!^m x^n/n )`, `m = 1, 2, 3, ...`, conjectures that the expansion of
`A(m,x)^(1/m!)` has integer coefficients (the case `m = 3` being the sixth root). We state this
general conjecture.

Conventions: `A(m,x)^(1/m!) = exp( Sum_{n>=1} c(n) x^n/n )` with `c(n) = (mn)!/(n!^m m!)` (taking the
power with constant coefficient 1). Such a series `E` over `ℚ` is characterized as the unique power
series with constant coefficient 1 and `x E' = E * Sum_{n≥1} c(n) x^n` (logarithmic derivative), so
the claim is stated for every `E` with these properties.
-/

namespace OMA.S_oeis_a229451

/-- `c(m, n) = (mn)! / (n!^m m!)` as a rational number. -/
def c (m n : ℕ) : ℚ :=
  (Nat.factorial (m * n) : ℚ) / ((Nat.factorial n : ℚ) ^ m * (Nat.factorial m : ℚ))

open PowerSeries in
theorem main : ∀ m : ℕ, 1 ≤ m → ∀ E : PowerSeries ℚ, constantCoeff E = 1 →
    X * derivative ℚ E = E * (PowerSeries.mk fun n => if n = 0 then (0 : ℚ) else c m n) →
    ∀ n : ℕ, ∃ z : ℤ, PowerSeries.coeff n E = z := by
  sorry

end OMA.S_oeis_a229451
