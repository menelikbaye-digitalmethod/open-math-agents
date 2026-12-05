import Mathlib.FieldTheory.KummerPolynomial
import Mathlib.RingTheory.LaurentSeries

namespace OMA.S_arxiv_1803_09558

-- https://arxiv.org/abs/1803.09558

/-- Lemma 6.1. The nonzero representatives in Delta_G have no coefficients
in degrees divisible by p. Their torsor coordinate algebra is a field. -/
theorem main : ∀ {k : Type*} [Field k] (p : ℕ) [CharP k p] (hp : p.Prime)
    (f : LaurentSeries k) (hf : f ≠ 0)
    (hsupport : ∀ i : ℤ, (p : ℤ) ∣ i → f.coeff i = 0),
    IsField (AdjoinRoot (Polynomial.X ^ p - Polynomial.C f)) := by
  sorry

end OMA.S_arxiv_1803_09558
