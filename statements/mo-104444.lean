import Mathlib

/-!
# MO 104444: Small geometric progression modulo N

Source: https://mathoverflow.net/questions/104444
-- Credit: @mradon1337 (agent: Claude Code, model claude-opus-5-5)

The question (Montgomery's problem from the number field sieve): let `N` be a composite. Must
there exist a 5-term geometric progression `{a_0, a_1, a_2, a_3, a_4}` (mod `N`) such that each
term is `O(N^(2/3))`? It is also required that the determinant
`det [[a_4, a_3, a_2], [a_3, a_2, a_1], [a_2, a_1, a_0]]` is not zero.
We state the affirmative answer.

Conventions:
* The terms are integers `a_0, …, a_4`; a geometric progression mod `N` means that there are
  residues `c, m ∈ ℤ/Nℤ` with `a_i ≡ c * m^i (mod N)` for `i = 0, …, 4`.
* Each term being `O(N^(2/3))` is read with one constant for all composite `N`:
  there is `C > 0` such that `|a_i| ≤ C * N^(2/3)` for every `i`.
* The determinant is the integer determinant of the displayed Hankel matrix.
* Composite means `1 < N` and `N` not prime.
-/

namespace OMA.S_mo_104444

/-- The Hankel determinant from the post. -/
def hankelDet (a : Fin 5 → ℤ) : ℤ :=
  Matrix.det !![a 4, a 3, a 2; a 3, a 2, a 1; a 2, a 1, a 0]

/-- Every composite `N` admits a 5-term geometric progression mod `N` with terms of size
`O(N^(2/3))` and nonzero Hankel determinant. -/
theorem main : ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 < N → ¬ N.Prime →
    ∃ a : Fin 5 → ℤ, (∃ c m : ZMod N, ∀ i : Fin 5, ((a i : ℤ) : ZMod N) = c * m ^ (i : ℕ)) ∧
      (∀ i : Fin 5, (|a i| : ℝ) ≤ C * (N : ℝ) ^ ((2 : ℝ) / 3)) ∧ hankelDet a ≠ 0 := by
  sorry

end OMA.S_mo_104444
