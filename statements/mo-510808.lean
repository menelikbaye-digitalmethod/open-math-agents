import Mathlib

/-!
# A polarized gradient identity for ternary cubics

Source: https://mathoverflow.net/questions/510808

The first question asks for the identity relating cross products of the gradients
of a ternary cubic and its Hessian determinant. The gradients are quadratic,
so their symmetric bilinear polarizations give the mixed terms on the right.
-/

namespace OMA.S_mo_510808
variable {K : Type*}

/-- The ten parameters give the coefficients of a cubic via its symmetric
trilinear form, so the mixed monomials carry multiplicities three or six. -/
structure Cubic (K : Type*) where
  xxx : K
  xxy : K
  xxz : K
  xyy : K
  xyz : K
  xzz : K
  yyy : K
  yyz : K
  yzz : K
  zzz : K

/-- The space of triples, written as column vectors. -/
abbrev V (K : Type*) := Fin 3 → K

/-- The Hessian matrix is linear in the point. Its six independent entries. -/
def hess [CommRing K] (f : Cubic K) (p : V K) : V K × V K :=
  (![
    6 * (f.xxx * p 0 + f.xxy * p 1 + f.xxz * p 2),
    6 * (f.xyy * p 0 + f.yyy * p 1 + f.yyz * p 2),
    6 * (f.xzz * p 0 + f.yzz * p 1 + f.zzz * p 2)],
   ![
    6 * (f.xxy * p 0 + f.xyy * p 1 + f.xyz * p 2),
    6 * (f.xxz * p 0 + f.xyz * p 1 + f.xzz * p 2),
    6 * (f.xyz * p 0 + f.yyz * p 1 + f.yzz * p 2)])

/-- Twice the polarized gradient of the cubic. -/
def grad [CommRing K] (f : Cubic K) (p q : V K) : V K :=
  fun i =>
    let h := hess f q
    let v : V K := ![
      h.1 0 * p 0 + h.2 0 * p 1 + h.2 1 * p 2,
      h.2 0 * p 0 + h.1 1 * p 1 + h.2 2 * p 2,
      h.2 1 * p 0 + h.2 2 * p 1 + h.1 2 * p 2]
    v i

/-- Twice the polarization of the differential of the determinant, evaluated
in a direction. The off-diagonal Hessian entries are counted twice. -/
def hessDeriv₂ [CommRing K] (a b d : V K × V K) : K :=
  d.1 0 * (a.1 1 * b.1 2 + b.1 1 * a.1 2 - 2 * a.2 2 * b.2 2) +
  d.1 1 * (a.1 0 * b.1 2 + b.1 0 * a.1 2 - 2 * a.2 1 * b.2 1) +
  d.1 2 * (a.1 0 * b.1 1 + b.1 0 * a.1 1 - 2 * a.2 0 * b.2 0) +
  2 * d.2 0 * (a.2 1 * b.2 2 + b.2 1 * a.2 2 - a.1 2 * b.2 0 - b.1 2 * a.2 0) +
  2 * d.2 1 * (a.2 0 * b.2 2 + b.2 0 * a.2 2 - a.1 1 * b.2 1 - b.1 1 * a.2 1) +
  2 * d.2 2 * (a.2 0 * b.2 1 + b.2 0 * a.2 1 - a.1 0 * b.2 2 - b.1 0 * a.2 2)

/-- Twice the polarized gradient of the Hessian determinant. -/
def hessGrad₂ [CommRing K] (f : Cubic K) (p q : V K) : V K :=
  fun i => hessDeriv₂ (hess f p) (hess f q) (hess f (Pi.single i 1))

def cross [CommRing K] (p q : V K) : V K :=
  ![p 1 * q 2 - p 2 * q 1, p 2 * q 0 - p 0 * q 2, p 0 * q 1 - p 1 * q 0]

/-- Both gradients are scaled by two. The same scalar factor occurs
on both sides, giving the stated identity directly. -/
theorem main : ∀ {K : Type*} [CommRing K] (f : Cubic K) (p q : V K),
    cross (grad f p p) (hessGrad₂ f q q) + cross (grad f q q) (hessGrad₂ f p p) =
      (2 : K) • cross (grad f p q) (hessGrad₂ f p q) := by
  sorry

end OMA.S_mo_510808
