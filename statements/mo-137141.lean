import Mathlib

/-!
# Invariance of the reduced Taylor coefficient under a vertical shear

Source: https://mathoverflow.net/questions/137141
Credit: @futurum-dev

A holomorphic function on ℂ² vanishes to first order at the origin. Its Hessian has the
x-direction in its kernel and has nonzero yy entry. Translate y by the holomorphic germ
B(x) through zero which kills the coefficient of y. Is the coefficient Cₖ of the
resulting constant term unchanged if one first substitutes y + x for y?

The source prints f₂₀ as both zero and nonzero. Its description of the Hessian and
the explicit condition A₂(0) ≠ 0 both identify f₀₂ as the nonzero entry.
`main` gives the affirmative answer for the coefficient in the displayed expansion.
-/

namespace OMA.S_mo_137141

open Filter
open scoped Topology

abbrev Plane := ℂ × ℂ

noncomputable def dx (f : Plane → ℂ) (p : Plane) := fderiv ℂ f p (1, 0)
noncomputable def dy (f : Plane → ℂ) (p : Plane) := fderiv ℂ f p (0, 1)

def shear (f : Plane → ℂ) (p : Plane) := f (p.1, p.2 + p.1)

/-- The coefficient of y after translation is the vertical derivative at (x,B(x)). -/
def Centers (f : Plane → ℂ) (B : ℂ → ℂ) : Prop :=
  AnalyticAt ℂ B 0 ∧ B 0 = 0 ∧ ∀ᶠ x in 𝓝 0, dy f (x, B x) = 0

noncomputable def coeff (k : ℕ) (f : Plane → ℂ) (B : ℂ → ℂ) : ℂ :=
  iteratedDeriv k (fun x => f (x, B x)) 0 / k.factorial

theorem main : ∀ (f : Plane → ℂ) (hf : AnalyticOnNhd ℂ f Set.univ)
    (h0 : f 0 = 0) (hx : dx f 0 = 0) (hy : dy f 0 = 0)
    (hxx : dx (dx f) 0 = 0) (hxy : dx (dy f) 0 = 0) (hyy : dy (dy f) 0 ≠ 0)
    (B D : ℂ → ℂ) (hB : Centers f B) (hD : Centers (shear f) D)
    (k : ℕ) (hlower : ∀ j < k, coeff j f B = 0),
    coeff k f B = coeff k (shear f) D := by
  sorry

end OMA.S_mo_137141
