import Mathlib

/-! # Regular hypersurface through a point
https://mathoverflow.net/questions/443412

Use the parametrized affine cusp over ℚ, with coordinate ring ℚ[t²,t³], i.e.
the polynomials with vanishing linear coefficient. At its origin a hypersurface
has a single local equation f (denominators can be absorbed as units). Since
this is a curve, its hypersurface local ring is zero dimensional; regularity
means it is a field. Thus its equation must generate the origin ideal locally.
The displayed condition expresses this after clearing unit denominators. -/
namespace OMA.S_mo_443412
open Polynomial

def OnCusp (p : ℚ[X]) : Prop := p.coeff 1 = 0

theorem main : ¬ ∃ f : ℚ[X], OnCusp f ∧ f.coeff 0 = 0 ∧ f ≠ 0 ∧
    ∀ g : ℚ[X], OnCusp g → g.coeff 0 = 0 →
      ∃ s h : ℚ[X], OnCusp s ∧ s.coeff 0 ≠ 0 ∧ OnCusp h ∧ s*g = h*f := by sorry
end OMA.S_mo_443412
