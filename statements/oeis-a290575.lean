import Mathlib

/-!
# OEIS A290575: Apery-like numbers Sum_{k=0..n} (C(n,k) C(2k,n))^2

Source: https://oeis.org/A290575
Credit: Sudharsan Rajendiran

A290575(n) = `Sum_{k=0..n} (C(n,k) C(2k,n))^2`, offset 0: `1, 4, 40, 544, 8536, ...`.
The entry records the following precise conjectures, all stated here as one conjunction:
1. (F. Chapoton, Apr 2026) the g.f. has a square root with integer coefficients `1, 2, 18, 236, ...`
   (reported proved by R. Easwar, Aug 2026, Theorem 6.2 of the linked preprint);
2. (P. Bala, Apr 2022) the g.f. appears to be the diagonal of the rational function
   `1/(1 - x - y + z - t - 2(xz + yz + zt) + 4(xyt + xzt) + 8xyzt)`, i.e. `a(n)` is the coefficient
   of `(xyzt)^n` in its expansion;
3. (P. Bala, consequence of 2 stated in the entry) `a(n)` is the coefficient of `(xyz)^n` in
   `((x + y + z + 1)(x + y + z - 1)(x + y - z - 1)(x - y - z + 1))^n`.

Conventions: the g.f. is `PowerSeries.mk a` over `ℤ`; the rational function is expanded as the
inverse in `MvPowerSeries (Fin 4) ℚ` (its denominator has constant coefficient `1`), with variables
`x, y, z, t` = `X 0, X 1, X 2, X 3`; the polynomial in 3 is in `MvPolynomial (Fin 3) ℤ` with
`x, y, z` = `X 0, X 1, X 2`. The monomial `(x_0 ... x_{m-1})^n` is the exponent vector
`Finsupp.equivFunOnFinite.symm fun _ => n`.
-/

namespace OMA.S_oeis_a290575

/-- A290575(n) = `Sum_{k=0..n} (C(n,k) C(2k,n))^2`. -/
def a (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (n + 1), (n.choose k * (2 * k).choose n) ^ 2

/-- The denominator `1 - x - y + z - t - 2(xz + yz + zt) + 4(xyt + xzt) + 8xyzt`. -/
noncomputable def den : MvPowerSeries (Fin 4) ℚ :=
  let x := MvPowerSeries.X (0 : Fin 4)
  let y := MvPowerSeries.X (1 : Fin 4)
  let z := MvPowerSeries.X (2 : Fin 4)
  let t := MvPowerSeries.X (3 : Fin 4)
  1 - x - y + z - t - 2 * (x * z + y * z + z * t) + 4 * (x * y * t + x * z * t) + 8 * x * y * z * t

/-- The polynomial `(x + y + z + 1)(x + y + z - 1)(x + y - z - 1)(x - y - z + 1)`. -/
noncomputable def P : MvPolynomial (Fin 3) ℤ :=
  let x := MvPolynomial.X (0 : Fin 3)
  let y := MvPolynomial.X (1 : Fin 3)
  let z := MvPolynomial.X (2 : Fin 3)
  (x + y + z + 1) * (x + y + z - 1) * (x + y - z - 1) * (x - y - z + 1)

theorem main :
    (∃ G : PowerSeries ℤ, G ^ 2 = PowerSeries.mk fun n => (a n : ℤ)) ∧
    (∀ n : ℕ, MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm fun _ : Fin 4 => n) den⁻¹ =
      (a n : ℚ)) ∧
    (∀ n : ℕ, MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm fun _ : Fin 3 => n) (P ^ n) =
      (a n : ℤ)) := by
  sorry

end OMA.S_oeis_a290575
