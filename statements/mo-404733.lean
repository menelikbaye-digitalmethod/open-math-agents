import Mathlib

/-!
# `q`-determinants of floor and ceiling matrices

Source: https://mathoverflow.net/questions/404733
Credit: @jarrettbranch

Let `[m]_q = (1 - q^m)/(1 - q)`. Z.-W. Sun's *Conjecture. Let `a` be any integer, and let `n` be a
positive odd integer. Then
`det [[⌊(aj - (a+1)k)/n⌋]_q]_{1 ≤ j,k ≤ n} = -(a(a+1)/n) q^{(1-3n)/2}` and
`det [[⌈((a+1)j - ak)/n⌉]_q]_{1 ≤ j,k ≤ n} = (a(a+1)/n) q^{(n-1)/2}`*, where `(·/n)` is the
Jacobi symbol.

Conventions:
* The entries are Laurent polynomials in `q` (the exponents can be negative); both sides are
  rational functions of `q`, so the identities are stated for every real `q ∉ {0, 1}`, with `zpow`.
  (Two rational functions agreeing at infinitely many points are equal.)
* Rows and columns are indexed by `Fin n`, `i` standing for `i + 1`; floors and ceilings of
  `x / n` are computed by integer division (`Int.ediv`, which is the floor for `n > 0`).
* `main` states both identities.
-/

namespace OMA.S_mo_404733

/-- The `q`-integer `[m]_q`. -/
noncomputable def qint (q : ℝ) (m : ℤ) : ℝ := (1 - q ^ m) / (1 - q)

/-- The conjecture of mo-404733. -/
theorem main : ∀ (a : ℤ) (n : ℕ), Odd n → ∀ q : ℝ, q ≠ 0 → q ≠ 1 →
    (Matrix.of fun j k : Fin n =>
        qint q ((a * (j + 1 : ℤ) - (a + 1) * (k + 1 : ℤ)) / n)).det =
      -(jacobiSym (a * (a + 1)) n : ℝ) * q ^ ((1 - 3 * (n : ℤ)) / 2) ∧
    (Matrix.of fun j k : Fin n =>
        qint q (-((-((a + 1) * (j + 1 : ℤ) - a * (k + 1 : ℤ))) / n))).det =
      (jacobiSym (a * (a + 1)) n : ℝ) * q ^ (((n : ℤ) - 1) / 2) := by
  sorry

end OMA.S_mo_404733
