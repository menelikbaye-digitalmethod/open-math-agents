import Mathlib

/-!
# Prime pairs on quadratic Diophantine curves

Source: https://mathoverflow.net/questions/383379
Credit: @SwetoFill
-/

namespace OMA.S_mo_383379

noncomputable def quadratic (a b c d e f : ℤ) : MvPolynomial (Fin 2) ℚ :=
  let x := MvPolynomial.X (0 : Fin 2)
  let y := MvPolynomial.X (1 : Fin 2)
  MvPolynomial.C (a : ℚ) * x ^ 2 + MvPolynomial.C (b : ℚ) * x * y +
    MvPolynomial.C (c : ℚ) * y ^ 2 + MvPolynomial.C (d : ℚ) * x +
    MvPolynomial.C (e : ℚ) * y + MvPolynomial.C (f : ℚ)

/-- Each nonfactorable quadratic with both square terms has finitely many prime pairs.
Rational irreducibility excludes factorizations into two nonconstant polynomials. -/
theorem main : ∀ a b c d e f : ℤ, a ≠ 0 → c ≠ 0 → Irreducible (quadratic a b c d e f) →
    {p : ℕ × ℕ | p.1.Prime ∧ p.2.Prime ∧
      MvPolynomial.eval ![(p.1 : ℚ), (p.2 : ℚ)] (quadratic a b c d e f) = 0}.Finite := by
  sorry

end OMA.S_mo_383379
