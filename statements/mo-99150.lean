import Mathlib

namespace OMA.S_mo_99150

/-- Source: https://mathoverflow.net/questions/99150
For one ambient variable and one nonconstant generator on each side, the
resulting rational subalgebras are isomorphic as Q-algebras: each is a
polynomial ring in its generator. This does not resolve the general algorithmic
question with several ambient variables or generators. -/
theorem main : ∀ f g : Polynomial ℚ,
    f ≠ Polynomial.C (f.coeff 0) → g ≠ Polynomial.C (g.coeff 0) →
    Nonempty (Algebra.adjoin ℚ {f} ≃ₐ[ℚ] Algebra.adjoin ℚ {g}) := by
  sorry

end OMA.S_mo_99150