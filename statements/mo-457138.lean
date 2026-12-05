import Mathlib

/-!
# Sequence of real-rooted polynomials

Source: https://mathoverflow.net/questions/457138
Credit: @JeremyDevs

Question (MathOverflow 457138, 2023). To prove a log-concavity result, the asker wants to prove
that the following family of polynomials is real-rooted:
`p_n(t) = p_{n-1}(t) + (t/2) ∑_{j=2}^{n-2} binom(n,j) p_j(t) p_{n-j}(t)`, with initial conditions
`p_1(t) = p_2(t) = 1`. The first values are `p_3 = 1`, `p_4 = 3t+1`, `p_5 = 13t+1`,
`p_6 = 45t^2+38t+1`, `p_7 = 423t^2+94t+1`, `p_8 = 1575t^3+2425t^2+213t+1`.

`main` states that every `p_n` (`n ≥ 1`) is real-rooted.

Conventions:
* `p : ℕ → ℝ[X]` follows the recurrence for `n ≥ 3`, with `p 1 = p 2 = 1` (and a junk value
  `p 0 = 1`). The sum over `2 ≤ j ≤ n - 2` is a sum over `j : Fin n` with the other terms `0`.
* Real-rooted: the number of real roots counted with multiplicity (`roots.card`) equals the
  degree.
-/

namespace OMA.S_mo_457138

open Polynomial in
/-- The polynomials `p_1 = p_2 = 1`, `p_n = p_{n-1} + (t/2) ∑_{j=2}^{n-2} binom(n,j) p_j p_{n-j}`. -/
noncomputable def p : ℕ → ℝ[X]
  | n => if h : n ≤ 2 then 1 else
      p (n - 1) + C (1 / 2 : ℝ) * X * ∑ j : Fin n,
        if _hj : 2 ≤ (j : ℕ) ∧ (j : ℕ) + 2 ≤ n then
          C ((n.choose j : ℕ) : ℝ) * p j * p (n - j) else 0
  decreasing_by all_goals omega

/-- Every polynomial `p_n`, `n ≥ 1`, has only real roots. -/
theorem main : ∀ n : ℕ, 1 ≤ n → (p n).roots.card = (p n).natDegree := by
  sorry

end OMA.S_mo_457138
