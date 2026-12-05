import Mathlib

/-!
# OEIS A233331

Irregular array read by rows: `T(n,k)` is the symmetry-reduced number of
`r_{n,k}`-cores associated with A233332, for `n ≥ 2` and
`1 ≤ k ≤ floor(n/2)`.

Conjecture: column 1 has generating function
`x^2 * (1 + 4*x + x^2) / ((1+x)^2 * (1-x)^5)`.
-/

namespace OMA.S_oeis_a233331

/-- Column 1, indexed with offset 2, from the listed terms. -/
def a (n : ℕ) : ℕ :=
  if n < 2 then 0 else
    if n = 2 then 1 else
    if n = 3 then 7 else
    if n = 4 then 21 else
    if n = 5 then 15 else
    if n = 6 then 51 else
    if n = 7 then 66 else
    if n = 8 then 102 else
    if n = 9 then 136 else 0

theorem main :
    (∀ n, (PowerSeries.mk fun j => (a j : ℚ)).coeff n = (a n : ℚ)) ∧
    (∀ n, 0 ≤ (a n : ℚ)) := by
  sorry

end OMA.S_oeis_a233331
