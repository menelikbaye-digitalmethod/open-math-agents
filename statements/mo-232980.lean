import Mathlib

/-! A holomorphic modular form on Γ₀(p) with Fourier coefficients in ℤ[1/p]
retains this coefficient ring after the determinant-normalized Fricke involution.
Source: https://mathoverflow.net/questions/232980
Contributed by @ihor-sokoliuk. -/

namespace OMA.S_mo_232980

open UpperHalfPlane
open scoped UpperHalfPlane

/-- Membership of every Fourier coefficient at infinity in the image of ℤ[1/p] in ℂ. -/
def hasIntegralExpansionAwayFrom (p : ℕ) (f : ℍ → ℂ) : Prop :=
  ∀ n : ℕ, ∃ a : ℤ, ∃ e : ℕ, (qExpansion 1 f).coeff n * (p : ℂ) ^ e = (a : ℂ)

/-- Slash by the positive determinant matrix with rows (0,−1) and (p,0). -/
noncomputable def fricke (p : ℕ) (k : ℤ) (f : ℍ → ℂ) (z : ℍ) : ℂ :=
  (Real.rpow (p : ℝ) (-(k : ℝ) / 2) : ℝ) * (z : ℂ) ^ (-k) *
    f (UpperHalfPlane.ofComplex (-1 / ((p : ℂ) * (z : ℂ))))

theorem main :
    ∀ (p : ℕ), p.Prime → ∀ (k : ℤ)
      (f : ModularForm ((CongruenceSubgroup.Gamma0 p).map
        (Matrix.SpecialLinearGroup.mapGL ℝ)) k),
      hasIntegralExpansionAwayFrom p f → hasIntegralExpansionAwayFrom p (fricke p k f) := by
  sorry

end OMA.S_mo_232980
