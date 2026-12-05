import Mathlib

/-!
Source: https://mathoverflow.net/questions/510485

After the integer parameters are fixed, the substitution (x=sqrt{f_1} f_2 z)
need not give a quadratic equation. In fact, even on the attainable values
of (x), a quadratic with real coefficients need not have the same solutions.
-/

namespace OMA.S_mo_510485

noncomputable def coefficient (a w : ℤ) : ℝ := (a : ℝ) ^ (a * w)

noncomputable def newVariable (a w z : ℤ) : ℝ :=
  Real.sqrt (coefficient a w) * ((a + w : ℤ) : ℝ) ^ (w ^ 2) * (z : ℝ)

noncomputable def lhs (a w u v t : ℤ) (p : MvPolynomial (Fin 4) ℤ)
    (q : MvPolynomial (Fin 5) ℤ) (z : ℤ) : ℝ :=
  coefficient a w * newVariable a w z ^ 2 +
    (MvPolynomial.eval ![z, a, u, v] p : ℝ) * newVariable a w z +
    (MvPolynomial.eval ![z, a, u, v, t] q : ℝ)

theorem main :
    ¬ ∀ (a w u v t : ℤ), Even w → newVariable a w 1 ≠ 0 →
      ∀ (p : MvPolynomial (Fin 4) ℤ) (q : MvPolynomial (Fin 5) ℤ),
        p.totalDegree ≤ 2 → q.totalDegree ≤ 2 →
        ∃ A B C : ℝ, ∀ z : ℤ, lhs a w u v t p q z = 0 ↔
          A * newVariable a w z ^ 2 + B * newVariable a w z + C = 0 := by sorry

end OMA.S_mo_510485
