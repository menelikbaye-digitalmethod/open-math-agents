import Mathlib

/-!
# A271674: Number of n-step excursions on the 11-dimensional f.c.c. lattice.

Source: https://oeis.org/A271674
Credit: @journeyseeker29-dotcom

`a n` is the number of walks of `n` steps in `ℤ^11` that start and end at the origin, where every
step is a vector `(s_1, ..., s_11)` with `s_1^2 + ... + s_11^2 = 2` (exactly two nonzero entries,
each `+1` or `-1`). The entry records the conjecture (C. Koutschan):

1. The probability generating function `P(z) = ∑_{n ≥ 0} a(n) * (z/220)^n` satisfies a linear
   ODE of order 27 whose coefficients are polynomials in `z` of degree (at most) 409: there are
   polynomials `q 0, ..., q 27`, with `q 27 ≠ 0`, such that `∑_{i=0}^{27} q i (z) * P^{(i)}(z) = 0`
   as formal power series.
2. Hence `a n` satisfies a linear recurrence with polynomial coefficients: for some order `r`
   there are polynomials `p 0, ..., p r`, with `p r ≠ 0`, such that
   `∑_{i=0}^{r} p i (n) * a (n + i) = 0` for every `n ≥ 0`.
-/

namespace OMA.S_oeis_a271674

open PowerSeries

/-- The steps of the 11-dimensional f.c.c. lattice: integer vectors with squared norm 2
(every such vector has entries in `{-1, 0, 1}`). -/
def steps : Finset (Fin 11 → ℤ) :=
  (Fintype.piFinset fun _ => ({-1, 0, 1} : Finset ℤ)).filter fun v => ∑ i, v i ^ 2 = 2

/-- OEIS A271674: the number of `n`-step walks on the 11-dimensional f.c.c. lattice that start
and end at the origin. -/
def a (n : ℕ) : ℕ :=
  ((Fintype.piFinset fun _ : Fin n => steps).filter fun w => ∑ k, w k = 0).card

/-- The probability generating function `P(z) = ∑_{n ≥ 0} a(n) (z/220)^n`. -/
noncomputable def P : PowerSeries ℚ :=
  PowerSeries.mk fun n => (a n : ℚ) / 220 ^ n

theorem main :
    (∃ q : Fin 28 → Polynomial ℚ, q 27 ≠ 0 ∧ (∀ i, (q i).natDegree ≤ 409) ∧
      ∑ i : Fin 28, (q i : PowerSeries ℚ) * (derivative ℚ)^[(i : ℕ)] P = 0) ∧
    (∃ r : ℕ, ∃ p : Fin (r + 1) → Polynomial ℚ, p (Fin.last r) ≠ 0 ∧
      ∀ n : ℕ, ∑ i : Fin (r + 1), (p i).eval (n : ℚ) * (a (n + i) : ℚ) = 0) := by
  sorry

end OMA.S_oeis_a271674
