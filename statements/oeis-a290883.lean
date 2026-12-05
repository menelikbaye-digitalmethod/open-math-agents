import Mathlib

/-!
# OEIS A290883: e.g.f. sqrt(C(x)^2 + S(x)^2) where C^2 - S^2 = 1 and C'^2 + S'^2 = 1

Source: https://oeis.org/A290883
Credit: Sudharsan Rajendiran

A290883 (offset 0) is given by the e.g.f. `A(x) = Sum_{n>=0} a(n) x^(2n)/(2n)!` with
`A(x) = sqrt(C(x)^2 + S(x)^2)`, where the e.g.f.s `C(x)` (A290880) and `S(x)` (A290881) satisfy
`C(x)^2 - S(x)^2 = 1` and `C'(x)^2 + S'(x)^2 = 1` (`C = 1 + x^2/2! - ...`, `S = x - x^3/3! + ...`).
Andrew Slattery conjectured (Aug 21 2022): if `p` is a prime with `p ≡ 1 (mod 4)` and `k ≥ 1`,
then `p^k ∣ a(n)` for `n ≥ (k/2) p - 1`; furthermore, if `p^k ∣ (2n+2)!` then `p^k ∣ a(n)`.
We state both parts.

Conventions: `C, S, A` are taken as hypotheses in `ℚ⟦X⟧` with `C(0) = 1`, `C^2 - S^2 = 1`,
`C'^2 + S'^2 = 1` (formal derivative `PowerSeries.derivative ℚ`), `A(0) = 1` and
`A^2 = C^2 + S^2`. This determines `A` uniquely: writing `C = cosh u`, `S = sinh u` with
`u(0) = 0`, the second equation reads `u'^2 cosh(2u) = 1`, which fixes `u` up to sign, and
`A^2 = cosh(2u)` is even in `u`; `A(0) = 1` fixes the square root. The value is
`a(n) = (2n)! [x^(2n)] A(x)`, and `p^k ∣ a(n)` is `∃ z : ℤ, a(n) = p^k z`. The condition
`n ≥ (k/2) p - 1` is written `k p ≤ 2 (n + 1)`.
-/

namespace OMA.S_oeis_a290883

open PowerSeries in
/-- The defining system for `C`, `S` and `A = sqrt(C^2 + S^2)`. -/
def IsSol (C S A : PowerSeries ℚ) : Prop :=
  constantCoeff C = 1 ∧ C ^ 2 - S ^ 2 = 1 ∧
    (derivative ℚ C) ^ 2 + (derivative ℚ S) ^ 2 = 1 ∧
    constantCoeff A = 1 ∧ A ^ 2 = C ^ 2 + S ^ 2

/-- A290883(n) = (2n)! times the coefficient of `x^(2n)` in `A`. -/
noncomputable def a (A : PowerSeries ℚ) (n : ℕ) : ℚ :=
  ((2 * n).factorial : ℚ) * PowerSeries.coeff (2 * n) A

theorem main :
    ∀ C S A : PowerSeries ℚ, IsSol C S A → ∀ p k n : ℕ, p.Prime → p % 4 = 1 → 1 ≤ k →
      (k * p ≤ 2 * (n + 1) → ∃ z : ℤ, a A n = (p : ℚ) ^ k * z) ∧
      (p ^ k ∣ (2 * n + 2).factorial → ∃ z : ℤ, a A n = (p : ℚ) ^ k * z) := by
  sorry

end OMA.S_oeis_a290883
