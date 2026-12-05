import Mathlib

/-! Covariant derivative of the Monge-Ampere equation on Kähler manifolds
(https://mathoverflow.net/questions/328267). Pointwise conversion of the
questioner's differentiated determinant equation in arbitrary holomorphic
coordinates. G and H are the metric and mixed Hessian matrices; dG,dH,df
are their barred coordinate derivatives. C records the connection contraction:
metric compatibility gives dG = G*C, while the covariant derivative of the
mixed Hessian has components dH - H*C. -/
namespace OMA.S_mo_328267

theorem main : ∀ (n : ℕ) [NeZero n] (G H dG dH C : Matrix (Fin n) (Fin n) ℂ) (df : ℂ),
    IsUnit G.det → IsUnit (G + H).det → dG = G * C →
    df = ((G + H)⁻¹ * (dG + dH)).trace - (G⁻¹ * dG).trace →
    df = ((G + H)⁻¹ * (dH - H * C)).trace := by sorry

end OMA.S_mo_328267
