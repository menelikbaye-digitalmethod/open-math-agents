import Mathlib

namespace OMA.S_arxiv_2505_00241

noncomputable def CurvePolynomial {K : Type*} [Field K] (a : K) : Polynomial K :=
  Polynomial.X * (Polynomial.X ^ 4 - 1) *
    (Polynomial.X ^ 4 + Polynomial.C a * Polynomial.X ^ 2 + 1)

def HasZeroCartierManin {K : Type*} [Field K] (p : ℕ) (a : K) : Prop :=
  ∀ i j : Fin 4, ((CurvePolynomial a) ^ ((p - 1) / 2)).coeff
    (p * (i.val + 1) - (j.val + 1)) = 0

/-- Conjecture 5, quadratic descent of the parameter of each superspecial curve. -/
theorem main :
    ∀ (p : ℕ) [Fact p.Prime], 7 ≤ p →
      ∀ a : AlgebraicClosure (ZMod p), a ^ 2 ≠ 4 →
        HasZeroCartierManin p a → a ^ (p ^ 2) = a := by
  sorry

end OMA.S_arxiv_2505_00241
