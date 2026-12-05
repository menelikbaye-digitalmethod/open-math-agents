import Mathlib

/-! # Dirichlet to Neumann operator and the Riesz transform
Source: https://mathoverflow.net/questions/378070 -/

namespace OMA.S_mo_378070

/-- Sobolev-space formulation on the compact boundary of the exterior ball.
`H₁`, `H₀` and `F` represent `H¹`, `L²` and the `L²` space of one-forms.
`J` is the compact Sobolev inclusion, `d` the weak differential, and `N`
the invertible exterior Dirichlet-to-Neumann map. `A` is the positive
square root of the negative boundary Laplacian, and `P` its inverse on
mean-zero functions, extended by zero on constants. The maps `mean`
and `constant` give the projection onto constants. The order-zero
remainder `B` on `L²`, with `N + A = B ∘ J` on `H¹`, expresses the
principal-part hypothesis with the normal convention of the question. -/
theorem main :
    ∀ {H₁ H₀ F : Type} [NormedAddCommGroup H₁] [NormedSpace ℝ H₁]
      [CompleteSpace H₁] [NormedAddCommGroup H₀] [NormedSpace ℝ H₀]
      [CompleteSpace H₀] [NormedAddCommGroup F] [NormedSpace ℝ F]
      (J : H₁ →L[ℝ] H₀) (d : H₁ →L[ℝ] F) (N A : H₁ →L[ℝ] H₀)
      (P : H₀ →L[ℝ] H₁) (B : H₀ →L[ℝ] H₀)
      (mean : H₀ →L[ℝ] ℝ) (constant : ℝ →L[ℝ] H₀),
      Function.Bijective N → IsCompactOperator J →
      N + A = B.comp J →
      A.comp P = ContinuousLinearMap.id ℝ H₀ - constant.comp mean →
      ∃ Rstar : H₀ →L[ℝ] F,
        (∀ u, Rstar (N u) = d u) ∧
        IsCompactOperator (Rstar + d.comp P) := by
  sorry

end OMA.S_mo_378070
