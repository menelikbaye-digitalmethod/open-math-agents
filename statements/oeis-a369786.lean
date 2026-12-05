import Mathlib

/-!
# A369786: Number of different coefficient values in expansion of Product_{k=1..n} (1+x^(k^2))

Source: https://oeis.org/A369786
-- Credit: @julianibarz

Statement:
Conjecture: a(n) ~ n^3/6. (Vaclav Kotesovec, Feb 02 2024)

Conventions:
- Offset is 0, matching the OEIS entry (%O 0,3): a(0) = 1, a(1) = 1, a(2) = 2, a(3) = 2, a(4) = 2, a(5) = 3, ...
- For each n : ℕ, poly n is the polynomial ∏ k ∈ Finset.Icc 1 n, (1 + X ^ (k ^ 2)) over ℕ.
- a n is the number of distinct coefficient values among the coefficients of X ^ j for
  0 ≤ j ≤ (poly n).natDegree (including 0 whenever 0 occurs as a coefficient at some degree
  ≤ (poly n).natDegree, matching the OEIS Mathematica CoefficientList, PARI Vec, and Python
  programs as well as the initial terms a(0) = 1, a(1) = 1, a(2) = 2).
- The asymptotic relation a(n) ~ n^3/6 is formalized via Asymptotics.IsEquivalent along
  Filter.atTop in ℝ.
-/

namespace OMA.S_oeis_a369786

/-- The expanded polynomial `∏_{k=1}^{n} (1 + X^(k^2))` in `ℕ[X]`. -/
noncomputable def poly (n : ℕ) : Polynomial ℕ :=
  ∏ k ∈ Finset.Icc 1 n, (1 + Polynomial.X ^ (k ^ 2))

/-- OEIS A369786: the number of distinct coefficient values of `poly n` across degrees
`0, 1, ..., (poly n).natDegree`. -/
noncomputable def a (n : ℕ) : ℕ :=
  ((Finset.range ((poly n).natDegree + 1)).image (fun j => (poly n).coeff j)).card

theorem main :
    Asymptotics.IsEquivalent Filter.atTop
      (fun n : ℕ => (a n : ℝ))
      (fun n : ℕ => (n : ℝ) ^ 3 / 6) := by
  sorry

end OMA.S_oeis_a369786
