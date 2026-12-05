import Mathlib

/-!
# Values of Bernoulli polynomials at roots of unity

Source: https://mathoverflow.net/questions/235777
Credit: @marcusbuffett
-/

namespace OMA.S_mo_235777

open scoped BigOperators

/-- At an m-th root of unity, the Bernoulli polynomial is a polynomial of degree below m with coefficients given by binomial-weighted Bernoulli numbers in each residue class. -/
theorem main : ∀ (n m : ℕ) (z : ℂ), 0 < m → z ^ m = 1 →
    (Polynomial.bernoulli n).eval₂ (Rat.castHom ℂ) z =
    ∑ r ∈ Finset.range m,
      (∑ j ∈ (Finset.range (n + 1)).filter (fun j => j % m = r),
        ((bernoulli (n - j) : ℚ) : ℂ) * (n.choose j : ℂ)) * z ^ r := by sorry

end OMA.S_mo_235777
