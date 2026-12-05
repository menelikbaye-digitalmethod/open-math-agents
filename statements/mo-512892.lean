import Mathlib

/-!
# A Bloch–Wigner dilogarithm ladder relation for a CM quartic point

Source: https://mathoverflow.net/questions/512892
Credit: Sudharsan Rajendiran

Let `D(z) = Im Li₂(z) + arg(1 - z) log |z|` be the Bloch–Wigner dilogarithm and `ω = e^(iπ/3)`.
Let `z = r e^(iπ/6)` where `r` is the root in `(0, 1)` of `3t² - 5√3 t + 3 = 0`. The asker reports
that the identity `3 D(z) - D(-z) = (11/6) D(ω)` holds numerically to more than 50 digits and asks
whether it is a known (provable) relation. We state the identity.

Formalization conventions:
* `Li₂(w) = ∑_{n ≥ 1} w^n / n²`; this series converges absolutely for `|w| ≤ 1`, which covers
  all three arguments used (`|z| = |-z| = r < 1` and `|ω| = 1`).
* `arg` is Mathlib's principal argument `Complex.arg` (values in `(-π, π]`), and `log |z|` is
  `Real.log ‖z‖`.
* The root in `(0, 1)` is written explicitly as `r = (5√3 - √39)/6`.
-/

namespace OMA.S_mo_512892

open Complex

/-- The dilogarithm as its power series `∑_{n ≥ 1} w^n / n²`. -/
noncomputable def Li2 (w : ℂ) : ℂ :=
  ∑' n : ℕ, w ^ (n + 1) / ((n + 1 : ℕ) : ℂ) ^ 2

/-- The Bloch–Wigner dilogarithm `D(w) = Im Li₂(w) + arg(1 - w) log |w|`. -/
noncomputable def D (w : ℂ) : ℝ :=
  (Li2 w).im + Complex.arg (1 - w) * Real.log ‖w‖

/-- The root in `(0, 1)` of `3t² - 5√3 t + 3 = 0`. -/
noncomputable def r : ℝ := (5 * Real.sqrt 3 - Real.sqrt 39) / 6

/-- The point `z = r e^(iπ/6)`. -/
noncomputable def z : ℂ := (r : ℂ) * Complex.exp ((Real.pi / 6 : ℝ) * I)

/-- `ω = e^(iπ/3)`. -/
noncomputable def ω : ℂ := Complex.exp ((Real.pi / 3 : ℝ) * I)

theorem main : 3 * D z - D (-z) = 11 / 6 * D ω := by
  sorry

end OMA.S_mo_512892
