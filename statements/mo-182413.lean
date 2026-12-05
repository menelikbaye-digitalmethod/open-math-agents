import Mathlib

/-!
# Integer polynomials in cos(pi/8), sin(pi/8) producing 1/sqrt(2^n)
Let x = cos(pi/8) and y = sin(pi/8). The question asks for the lowest joint degree
of an integer polynomial p(x,y) with p(x,y) = 1/sqrt(2^n), and notes that the degree
2n polynomial (x^2 - y^2)^n works. This file formalizes only that explicit upper bound
given in the question: for every n there is an integer polynomial in two variables of
total degree at most 2n whose value at (cos(pi/8), sin(pi/8)) is 1/sqrt(2^n). The
optimality claim is not formalized.

Source: https://mathoverflow.net/questions/182413
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_182413

theorem main : ∀ n : ℕ, ∃ p : MvPolynomial (Fin 2) ℤ, p.totalDegree ≤ 2 * n ∧
    MvPolynomial.aeval ![Real.cos (Real.pi / 8), Real.sin (Real.pi / 8)] p
      = 1 / Real.sqrt (2 ^ n) := by sorry

end OMA.S_mo_182413
