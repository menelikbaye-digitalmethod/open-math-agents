import Mathlib

open scoped BigOperators

namespace OMA.S_mo_358460

variable {G : Type*} [Group G] [Fintype G]
variable {n : Type*} [Fintype n] [DecidableEq n]

noncomputable def fourier (f : G → ℂ) (ρ : G →* Matrix.GeneralLinearGroup n ℂ) : Matrix n n ℂ :=
  ∑ g, f g • (ρ g : Matrix n n ℂ)

noncomputable def conv (w f : G → ℂ) : G → ℂ :=
  fun x => ∑ g, w g * f (g⁻¹ * x)

noncomputable def laplacian (w f : G → ℂ) : G → ℂ :=
  fun x => ∑ g, w g * (f x - f (g⁻¹ * x))

theorem main : ∀ (ρ : G →* Matrix.GeneralLinearGroup n ℂ) (w f : G → ℂ),
    fourier (laplacian w f) ρ =
      ((∑ g, w g) • (1 : Matrix n n ℂ) - fourier w ρ) * fourier f ρ := by sorry

end OMA.S_mo_358460
