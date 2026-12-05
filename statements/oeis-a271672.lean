import Mathlib

/-!
# A271672: Number of n-step excursions on the 9-dimensional f.c.c. lattice.

Source: https://oeis.org/A271672
Credit: @journeyseeker29-dotcom

`a n` is the number of walks of `n` steps in `ℤ^9` that start and end at the origin, where every
step is a vector `(s_1, ..., s_9)` with `s_1^2 + ... + s_9^2 = 2` (exactly two nonzero entries,
each `+1` or `-1`). The entry records two conjectures (C. Koutschan):

1. `a n` satisfies a linear recurrence of order 22 whose coefficients are polynomials in `n`
   of degree (at most) 151: there are polynomials `p 0, ..., p 22`, with `p 22 ≠ 0`, such that
   `∑_{i=0}^{22} p i (n) * a (n + i) = 0` for every `n ≥ 0`.
2. The probability generating function `P(z) = ∑_{n ≥ 0} a(n) * (z/144)^n` satisfies a linear
   ODE of order 18 whose coefficients are polynomials in `z` of degree (at most) 169: there are
   polynomials `q 0, ..., q 18`, with `q 18 ≠ 0`, such that `∑_{i=0}^{18} q i (z) * P^{(i)}(z) = 0`
   as formal power series.
-/

namespace OMA.S_oeis_a271672

open PowerSeries

/-- The steps of the 9-dimensional f.c.c. lattice: integer vectors with squared norm 2
(every such vector has entries in `{-1, 0, 1}`). -/
def steps : Finset (Fin 9 → ℤ) :=
  (Fintype.piFinset fun _ => ({-1, 0, 1} : Finset ℤ)).filter fun v => ∑ i, v i ^ 2 = 2

/-- OEIS A271672: the number of `n`-step walks on the 9-dimensional f.c.c. lattice that start
and end at the origin. -/
def a (n : ℕ) : ℕ :=
  ((Fintype.piFinset fun _ : Fin n => steps).filter fun w => ∑ k, w k = 0).card

/-- The probability generating function `P(z) = ∑_{n ≥ 0} a(n) (z/144)^n`. -/
noncomputable def P : PowerSeries ℚ :=
  PowerSeries.mk fun n => (a n : ℚ) / 144 ^ n

theorem main :
    (∃ p : Fin 23 → Polynomial ℚ, p 22 ≠ 0 ∧ (∀ i, (p i).natDegree ≤ 151) ∧
      ∀ n : ℕ, ∑ i : Fin 23, (p i).eval (n : ℚ) * (a (n + i) : ℚ) = 0) ∧
    (∃ q : Fin 19 → Polynomial ℚ, q 18 ≠ 0 ∧ (∀ i, (q i).natDegree ≤ 169) ∧
      ∑ i : Fin 19, (q i : PowerSeries ℚ) * (derivative ℚ)^[(i : ℕ)] P = 0) := by
  sorry

end OMA.S_oeis_a271672
