import Mathlib

/-! # A roof genus of high dimensional lens space
Source: https://mathoverflow.net/questions/472112 -/

namespace OMA.S_mo_472112

/-- Assign Pontryagin weight `i` to `p_i` (with variable `j` standing for
`p_(j+1)`). The cohomological degree of a monomial is four times its weight. -/
def pontryaginDegree {d : ℕ} (e : Fin d →₀ ℕ) : ℕ :=
  4 * e.sum (fun j k => (j.val + 1) * k)

/-- The top cohomological degree part of a rational Pontryagin polynomial.
The rational A-roof characteristic number is obtained by evaluating this
part of its characteristic polynomial on the fundamental class. -/
noncomputable def topPart {d : ℕ} (n : ℕ) (P : MvPolynomial (Fin d) ℚ) :
    MvPolynomial (Fin d) ℚ :=
  ∑ e ∈ P.support.filter (fun e => pontryaginDegree e = n),
    MvPolynomial.monomial e (P.coeff e)

/-- In each positive lens-space dimension the rational A-roof characteristic
number, extended by zero outside dimensions divisible by four, is zero,
independent of the weights. In fact the top part of *every* rational
Pontryagin polynomial vanishes, so this applies to the A-roof polynomial
and any characteristic-class substitution followed by evaluation. -/
theorem main : ∀ (p d : ℕ) (_hd : 0 < d) (a : Fin d → ℕ),
    (∀ j, 0 < a j ∧ a j < p ∧ Nat.Coprime (a j) p) →
    ∀ (P : MvPolynomial (Fin d) ℚ) (evalTop : MvPolynomial (Fin d) ℚ →ₗ[ℚ] ℚ),
      evalTop (topPart (2 * d - 1) P) = 0 := by sorry

end OMA.S_mo_472112
