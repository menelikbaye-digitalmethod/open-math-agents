import Mathlib

/-!
# Dimension of the space of degree-d forms on P^5 vanishing on the Veronese surface

Source: https://mathoverflow.net/questions/220581

The question embeds the complex projective plane P^2 in P^5 by the (quadratic) Veronese map
and asks (i) why the quadratic polynomials on P^5 vanishing on P^2 form a copy of
Sym^2 of a 3-dimensional space (a 6-dimensional space), (ii) for the dimension of the space
of cubics vanishing on P^2, and (iii) in general: how to compute the dimension of the space
of homogeneous polynomials of a given degree over P^5 which vanish on P^2.

Part formalized: the dimension question (iii) for every degree d, which contains the
dimension content of (i) (d = 2: 21 - 15 = 6 = dim Sym^2 C^3) and of (ii) (d = 3: 56 - 28 = 28).
The question asks for a method and gives no value; the value stated here, the standard one,
is `choose (d+5) 5 - choose (2d+2) 2` (forms of degree d in 6 variables minus forms of degree
2d in 3 variables). The explicit bijection asked in (i) and the request for an algorithm
are not formalized.

Conventions.
* The base field is the complex numbers.
* Homogeneous coordinates of P^5 are indexed by `Fin 6`; the Veronese map is given on
  affine cones by `veronese (x0, x1, x2) = (x0^2, x1^2, x2^2, x0 x1, x0 x2, x1 x2)`
  (all six quadratic monomials; another ordering or scaling of the coordinates changes the
  space only by a linear change of variables, so it does not change the dimension).
* A homogeneous polynomial vanishes on the image of P^2 iff it vanishes at every point
  `veronese x`, `x : Fin 3 → ℂ` (the affine cone over the Veronese surface; the point x = 0
  imposes no condition on forms of positive degree, and in degree 0 the left side is 0 anyway
  because nonzero constants do not vanish at `veronese (1,0,0)`).
* `vanishingForms d` is the complex vector space of polynomials in 6 variables that are
  homogeneous of degree d (the zero polynomial included) and vanish on the Veronese cone.
* The claim is written without subtraction:
  `finrank (vanishingForms d) + choose (2d+2) 2 = choose (d+5) 5`, for every natural d
  (d = 0 and d = 1 included, where the space is zero).
-/

namespace OMA.S_mo_220581

open MvPolynomial

/-- The Veronese map on affine cones: all quadratic monomials in three coordinates. -/
def veronese (x : Fin 3 → ℂ) : Fin 6 → ℂ :=
  ![x 0 ^ 2, x 1 ^ 2, x 2 ^ 2, x 0 * x 1, x 0 * x 2, x 1 * x 2]

/-- The space of homogeneous polynomials of degree `d` in six variables over `ℂ` which
vanish at every point of the affine cone over the Veronese surface. -/
noncomputable def vanishingForms (d : ℕ) : Submodule ℂ (MvPolynomial (Fin 6) ℂ) :=
  homogeneousSubmodule (Fin 6) ℂ d ⊓
    ⨅ x : Fin 3 → ℂ,
      LinearMap.ker (aeval (veronese x) : MvPolynomial (Fin 6) ℂ →ₐ[ℂ] ℂ).toLinearMap

theorem main : ∀ d : ℕ,
    Module.finrank ℂ (vanishingForms d) + (2 * d + 2).choose 2 = (d + 5).choose 5 := by
  sorry

end OMA.S_mo_220581
