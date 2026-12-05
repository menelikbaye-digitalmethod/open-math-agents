/-
OEIS A062866:
Triangle of number of permutations by barycenter.
Offset: 0,3.
Data: 1, 1, 2, 1, 4, 1, 1, 4, 14, 4, 1, 1, 5, 31, 46, 31, 5, 1, 1, 6, 66, 146, 282, 146, 66, 6, 1, ...

Definition:
The barycenter (or signcenter) of a permutation sigma of {1, ..., n} is the sum of the signs
of the differences between final and initial positions:
  barycenter(sigma) = Sum_{i=1..n} sign(sigma(i) - i)
                    = #{i : sigma(i) > i} - #{i : sigma(i) < i}.
T(n, k) is the number of permutations of {1, ..., n} with barycenter k.

Conjecture (Robert S. Maier, Jan 17 2025):
E.g.f.: Sum_{n>=0} Sum_{k} T(n, k) * t^k * z^n / n!
        = (1 - t^2) * exp(z) / (exp(t*z) - t^2 * exp(z/t)).
-/

import Mathlib

namespace OMA.S_oeis_a062866

/-- The barycenter (signcenter) of a permutation `σ` on `Fin n`:
`∑ i, sign(σ(i) - i) = #{i | i < σ(i)} - #{i | σ(i) < i}`. -/
def barycenter {n : ℕ} (σ : Equiv.Perm (Fin n)) : ℤ :=
  ∑ i : Fin n, if i < σ i then (1 : ℤ) else if σ i < i then -1 else 0

/-- OEIS A062866: `T(n, k)` is the number of permutations of `Fin n` with barycenter `k`. -/
def T (n : ℕ) (k : ℤ) : ℕ :=
  (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => barycenter σ = k)).card

/-- The formal exponential power series `exp(c * z) = ∑_{n≥0} c^n / n! * z^n`. -/
noncomputable def expSeries (c : ℚ) : PowerSeries ℚ :=
  PowerSeries.mk (fun n => c ^ n / (n.factorial : ℚ))

/-- The exponential generating function `∑_{n≥0} (∑_{k=-n}^n T(n, k) * t^k) * z^n / n!`
of OEIS A062866, evaluated at `t : ℚ`. -/
noncomputable def egf (t : ℚ) : PowerSeries ℚ :=
  PowerSeries.mk (fun n =>
    (∑ k ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), (T n k : ℚ) * t ^ k) / (n.factorial : ℚ))

/-- Robert S. Maier's e.g.f. conjecture for OEIS A062866:
for all nonzero `t : ℚ`, `(exp(t*z) - t^2 * exp(z/t)) * egf(t) = (1 - t^2) * exp(z)`,
and whenever `t^2 ≠ 1`, `egf(t) = (1 - t^2) * exp(z) / (exp(t*z) - t^2 * exp(z/t))`. -/
theorem main :
    (∀ t : ℚ, t ≠ 0 →
      (expSeries t - (t ^ 2) • expSeries t⁻¹) * egf t = (1 - t ^ 2) • expSeries 1) ∧
    (∀ t : ℚ, t ≠ 0 → t ^ 2 ≠ 1 →
      egf t = ((1 - t ^ 2) • expSeries 1) * (expSeries t - (t ^ 2) • expSeries t⁻¹)⁻¹) := by
  sorry

end OMA.S_oeis_a062866
