import Mathlib

/-!
# OEIS A386928: algebraic rank of the elliptic curve y^2 = x^3 + n x + n

Source: https://oeis.org/A386928
Credit: Sudharsan Rajendiran

A386928(n) is the algebraic rank of the elliptic curve `E_n : y^2 = x^3 + n x + n` over `ℚ`.
The entry notes that the terms from `n = 29` onward are the analytic ranks computed with PARI,
which are expected (by the Birch and Swinnerton-Dyer conjecture) to equal the algebraic ranks,
so their validity is conditional. We state that the listed terms `a(29), ..., a(87)` are the
algebraic ranks, i.e. that the rank of the Mordell-Weil group `E_n(ℚ)` equals the listed value
for every `29 ≤ n ≤ 87`.

Conventions: `E_n` is the Weierstrass curve with `a₁ = a₂ = a₃ = 0`, `a₄ = a₆ = n` (nonsingular
for `n ≥ 1`), `E_n(ℚ)` is Mathlib's group of rational points `(E n).toAffine.Point` (including
the point at infinity), and its rank is `Module.rank ℤ`, the rank of its free part.
-/

namespace OMA.S_oeis_a386928

/-- The Weierstrass curve `y^2 = x^3 + n x + n` over `ℚ`. -/
def E (n : ℕ) : WeierstrassCurve ℚ := ⟨0, 0, 0, n, n⟩

/-- The listed terms `a(29), ..., a(87)` of A386928 (BSD-conditional analytic ranks). -/
def vals : List ℕ :=
  [0, 1, 1, 1, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 0, 2, 1, 2, 1, 1, 0, 1, 1, 1, 0, 0, 0, 1, 0,
    1, 2, 1, 1, 1, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 1, 1, 2, 2, 1, 0, 1, 2, 1, 1, 1, 2, 0]

theorem main :
    ∀ n : ℕ, 29 ≤ n → n ≤ 87 →
      Module.rank ℤ (E n).toAffine.Point = ((vals.getD (n - 29) 0 : ℕ) : Cardinal) := by
  sorry

end OMA.S_oeis_a386928
