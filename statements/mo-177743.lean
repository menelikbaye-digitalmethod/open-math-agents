import Mathlib

/-!
# How large can a product of gcds at integer points be?

Source: https://mathoverflow.net/questions/177743
Credit: @petepp2

Let `S ⊆ ℤ²` be a finite set of integer points. Is it true that for every `ε > 0` there is a
nonempty Zariski open set `U_ε` and a constant `c_ε` such that for every integer point
`(x, y) ∈ U_ε(ℤ)`
`∏_{(a,b) ∈ S} gcd(x - a, y - b) ≤ c_ε · max(|x|, |y|)^(2 + ε)`?

(This is the second, equivalent-in-spirit, form of the question about the gcd of two coprime
bivariate polynomials at integer points.) A nonempty Zariski open subset of the affine plane
contains the non-vanishing locus of a nonzero polynomial, which is how we encode `U_ε`. We
state the positive answer.
-/

namespace OMA.S_mo_177743

/-- MathOverflow 177743: the product of the gcds is `O(max(|x|,|y|)^(2+ε))` off a proper closed set. -/
theorem main : ∀ (S : Finset (ℤ × ℤ)) (ε : ℝ), 0 < ε →
    ∃ h : MvPolynomial (Fin 2) ℤ, h ≠ 0 ∧ ∃ c : ℝ, ∀ x y : ℤ, MvPolynomial.eval ![x, y] h ≠ 0 →
      ((∏ s ∈ S, Int.gcd (x - s.1) (y - s.2) : ℕ) : ℝ) ≤
        c * ((max |x| |y| : ℤ) : ℝ) ^ (2 + ε) := by
  sorry

end OMA.S_mo_177743
