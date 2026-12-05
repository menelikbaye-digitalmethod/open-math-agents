import Mathlib

/-!
# OEIS A273926: binary exponents of the denominators of G with G(G(x)^2 - G(x)^3) = x^2

Source: https://oeis.org/A273926
Credit: Sudharsan Rajendiran

Let `G(x)` be the power series with `G(0) = 0` such that `G(G(x)^2 - G(x)^3) = x^2`. Then
`G(x) = Sum_{n>=1} A273925(n) x^n / 2^a(n)` with `A273925(n)` odd, i.e. A273926(n) (offset 1) is
the exponent of the power of 2 that is the denominator of the `n`-th coefficient of `G` in lowest
terms. Paul D. Hanna conjectured (OEIS formula section) that, for `n ≥ 1`,
`a(2n-1) = 4(n-1) - A000120(n-1)` and `a(2n) = A005187(n-1) + 1 = 2(n-1) - A000120(n-1) + 1`,
where A000120 is the binary weight and `A005187(m) = 2m - A000120(m)`.

Conventions: `G` is taken as a hypothesis: any `G : ℚ⟦X⟧` with constant coefficient `0` and
`PowerSeries.subst (G^2 - G^3) G = X^2` (composition with inner series `G^2 - G^3`). Such `G` is
unique: comparing coefficients forces `coeff 1 G = 1`, and the coefficient of `x^(n+1)` determines
`coeff n G` (it occurs there as `2 * coeff n G` plus earlier coefficients). The conjecture is
stated as `(coeff k G).den = 2 ^ (formula)` for `k = 2n-1` and `k = 2n`, `n ≥ 1`; this includes
that the reduced denominator is a power of 2, as presupposed by the definition. `binWeight m` is
the sum of the binary digits of `m`.
-/

namespace OMA.S_oeis_a273926

/-- A000120(m): the number of 1's in the binary expansion of `m`. -/
def binWeight (m : ℕ) : ℕ := (Nat.digits 2 m).sum

/-- `G` satisfies `G(0) = 0` and `G(G(x)^2 - G(x)^3) = x^2`. -/
def IsSol (G : PowerSeries ℚ) : Prop :=
  PowerSeries.constantCoeff G = 0 ∧ PowerSeries.subst (G ^ 2 - G ^ 3) G = PowerSeries.X ^ 2

theorem main :
    ∀ G : PowerSeries ℚ, IsSol G → ∀ n : ℕ, 1 ≤ n →
      (PowerSeries.coeff (2 * n - 1) G).den = 2 ^ (4 * (n - 1) - binWeight (n - 1)) ∧
      (PowerSeries.coeff (2 * n) G).den = 2 ^ (2 * (n - 1) - binWeight (n - 1) + 1) := by
  sorry

end OMA.S_oeis_a273926
