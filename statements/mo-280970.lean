import Mathlib

/-!
In the noncentral multivariate t representation (G+δ)/sqrt(U/ν), U is independent chi-square with ν degrees of freedom. For a homogeneous polynomial of degree k with nonzero finite Gaussian L² norm, the scale factor gives the following local integral at the singular endpoint of the chi-square density. This determines exactly which polynomial degrees can occur in an L² Gram construction.
Source: https://mathoverflow.net/questions/280970
-/
namespace OMA.S_mo_280970
noncomputable section
open Real MeasureTheory
def radial (ν : ℝ) (k : ℕ) (u : ℝ) := u ^ (ν/2-1-(k:ℝ)) * exp (-u/2)

theorem main : ∀ (ν : ℝ) (k : ℕ), 0 < ν →
    (IntegrableOn (radial ν k) (Set.Ioo 0 1) ↔ 2*(k:ℝ)<ν) := by
  sorry

end
end OMA.S_mo_280970
