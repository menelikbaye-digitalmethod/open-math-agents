import Mathlib

/-!
# OEIS A295433: Peter Bala's fractional-index integrality conjecture

Source: https://oeis.org/A295433 (OEIS Foundation, CC BY-SA 4.0).

Entry A295433, offset 0: a(n) = (12*n)!*n!/((8*n)!*(3*n)!*(2*n)!).
Data begins 1, 990, 3432198, ...

The conjecture of the entry (Peter Bala):
Conjecture: for n >= 0, a(n/2) = (6*n)!*(n/2)!/((4*n)!*(3*n/2)!*n!) = A347856(n) is an integer,
where fractional factorials are defined using the Gamma function; for example, (n/2)! :=
Gamma(n/2 + 1).

Formalization notes:
* The fractional factorial is `ffact x = Real.Gamma (x + 1)`, which is the entry's convention
  x! := Gamma(x + 1); for a natural number m, `ffact m = m!` (`Real.Gamma_nat_eq_factorial`).
* The conjectured quantity (6*n)!*(n/2)!/((4*n)!*(3*n/2)!*n!) is written exactly as in the comment,
  with n a natural number cast to the reals and the arguments n/2 and 3*n/2 computed in the reals
  (no rounding). Integrality is stated as equality with the cast of some integer z, for every
  n >= 0. The identification with A347856(n) is a name for the same quantity and adds no claim.
* For even n = 2*m the quantity is the entry's own term a(m) = (12*m)!*m!/((8*m)!*(3*m)!*(2*m)!),
  so only odd n is new. With this reading a(0), a(1), a(2) = 1, 990, 3432198 as in the data.
-/

namespace OMA.S_oeis_a295433

/-- The fractional factorial x! := Gamma(x + 1). -/
noncomputable def ffact (x : ℝ) : ℝ := Real.Gamma (x + 1)

/-- Peter Bala's conjecture for OEIS A295433. -/
theorem main :
    ∀ n : ℕ, ∃ z : ℤ, ffact (6 * (n : ℝ)) * ffact ((n : ℝ) / 2) /
      (ffact (4 * (n : ℝ)) * ffact (3 * (n : ℝ) / 2) * ffact (n : ℝ)) = z := by
  sorry

end OMA.S_oeis_a295433
