import Mathlib

/-!
# OEIS A271671: excursions on the 8-dimensional f.c.c. lattice

Source: https://oeis.org/A271671
Credit: Sudharsan Rajendiran

A271671(n) is the number of walks of `n` steps in `ℤ^8` that start and end at the origin, where
each step has exactly two nonzero entries, each `+1` or `-1` (the 112 nearest neighbours of the
8-dimensional face-centred cubic lattice). The entry (Koutschan) states that `a(n)` conjecturally
satisfies a linear recurrence of order 20 with polynomial coefficients of degree 109 (the explicit
recurrence is only given in an external link). We state the existence of such a recurrence:
polynomials `p_0, ..., p_20 ∈ ℚ[n]`, each of degree at most 109, with `p_20 ≠ 0`, such that
`Sum_{i=0..20} p_i(n) a(n+i) = 0` for all `n ≥ 0`.

Conventions: a step is `v : Fin 8 → ℤ` with entries in `{-1, 0, 1}` and `Sum_i v_i^2 = 2`; a walk
of length `n` is a function `Fin n → (Fin 8 → ℤ)` of steps, and it is an excursion when the steps
sum to `0`. Offset 0 (`a(0) = 1`). The definition reproduces `a(0..6)` (checked numerically).
-/

namespace OMA.S_oeis_a271671

/-- The 112 steps of the 8-dimensional f.c.c. lattice: vectors with two entries `±1`, rest `0`. -/
noncomputable def steps : Finset (Fin 8 → ℤ) :=
  (Fintype.piFinset fun _ : Fin 8 => Finset.Icc (-1 : ℤ) 1).filter
    (fun v => ∑ i, v i ^ 2 = 2)

/-- A271671(n): the number of `n`-step walks with steps in `steps` returning to the origin. -/
noncomputable def a (n : ℕ) : ℕ :=
  ((Fintype.piFinset fun _ : Fin n => steps).filter (fun w => ∑ k, w k = 0)).card

/-- `a(n)` satisfies a linear recurrence of order 20 whose polynomial coefficients have degree at
most 109. -/
theorem main : ∃ p : Fin 21 → Polynomial ℚ, (∀ i, (p i).natDegree ≤ 109) ∧ p 20 ≠ 0 ∧
    ∀ n : ℕ, ∑ i : Fin 21, (p i).eval (n : ℚ) * (a (n + i) : ℚ) = 0 := by
  sorry

end OMA.S_oeis_a271671
