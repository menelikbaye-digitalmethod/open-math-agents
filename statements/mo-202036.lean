import Mathlib

/-! A combinatorial example answering MathOverflow 202036. Starting at vertex
0, allow both endpoints of a weighted n-step walk. In state 0 there are loops
of weights 1 and X and an edge of weight 1 to state 1. In state 1 the edge to
state 0 has weight X and the loop has weight 1. The two generating polynomials
count walks according to their initial state. The first gives the rank-one
Q-system with the specialized initial data 1 and X+2.

Source: https://mathoverflow.net/questions/202036
Reference: https://arxiv.org/abs/0712.2695
Contributed by @ihor-sokoliuk. -/

namespace OMA.S_mo_202036

abbrev R := Polynomial ℤ

/-- Each transition multiplies the weight of the remaining walk. -/
noncomputable def walks : ℕ → R × R
  | 0 => (1, 1)
  | n + 1 =>
    let w := walks n
    ((1 + Polynomial.X) * w.1 + w.2, Polynomial.X * w.1 + w.2)

noncomputable def P (n : ℕ) : R := (walks n).1

/-- The specialized rational update gives polynomials in the initial datum.
Over independent inputs its numerator is not divisible by its denominator. -/
theorem main :
    P 0 = 1 ∧ P 1 = Polynomial.X + 2 ∧
    (∀ n : ℕ, P n ≠ 0 ∧ (∃ f : R, P n = f.comp (P 1)) ∧
      P n * P (n+2) = P (n+1)^2 - 1) ∧
    ¬ (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℤ) ∣
      (MvPolynomial.X (1 : Fin 2))^2 - 1 := by
  sorry

end OMA.S_mo_202036
