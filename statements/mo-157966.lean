import Mathlib

/-!
# Zeros of the weighted integrals for a non-Hamiltonian quadratic center

Source: https://mathoverflow.net/questions/157966
Credit: @matteson

This states the affirmative finiteness and degree-uniform bound requested in
Questions 1 and 2, for arbitrary polynomial perturbations P,Q of
x' = y-x², y' = -x. No numerical bound is proposed in the source, so the bound
is existential and depends only on a common upper bound for their total degrees.
The identically-zero integral is explicitly exempted, as in Question 1.
Zeros are counted as distinct parameter values; no multiplicity estimate is
asserted. The questions about an explicit formula and the alternative curvature
calculation in Note 2 are separate from this finiteness question.

For H(x,y)=exp(-2y)(y-x²+1/2), each regular level 0<c<1/2 is one oval,
bounding {H≥c}. Green's theorem expresses the displayed contour integral
∮ exp(-2y)(P dy-Q dx), oriented counterclockwise, as the area integral used
below: ∫_{H≥c} exp(-2y)(∂P/∂x+∂Q/∂y-2Q) dx dy. Reversing orientation has no
impact on its zeros. This complete definition avoids choosing a parametrization
of each oval. At c=1/2 it gives the degenerate-center value 0; at c=0 it gives
the convergent improper boundary value. These are the continuous endpoint
extensions of the regular-oval integral, interpreting the source's [0,1/2].
No divergent integral is assigned a meaningful value in this range: the region
{H≥0} lies in y≥x²-1/2, and the exponential weight makes every polynomial
integrable there.

The bound concerns zeros of this integral, not a claim that all nearby limit
cycles correspond to simple zeros or that higher-order degeneracies disappear.
The source's linked Chebyshev conjecture has later results for special integral
families; no particular Chebyshev basis is assumed here.
-/

namespace OMA.S_mo_157966

open MeasureTheory

abbrev Point := Fin 2 → ℝ
abbrev Poly := MvPolynomial (Fin 2) ℝ

noncomputable def hamiltonian (z : Point) : ℝ :=
  Real.exp (-2 * z 1) * (z 1 - z 0 ^ 2 + 1 / 2)

def enclosedRegion (c : ℝ) : Set Point := {z | c ≤ hamiltonian z}

/-- Green's area representation of the source's weighted contour integral. -/
noncomputable def abelianIntegral (P Q : Poly) (c : ℝ) : ℝ :=
  ∫ z in enclosedRegion c,
    Real.exp (-2 * z 1) *
      (MvPolynomial.eval z (MvPolynomial.pderiv 0 P) +
       MvPolynomial.eval z (MvPolynomial.pderiv 1 Q) -
       2 * MvPolynomial.eval z Q)

def zeroLevels (P Q : Poly) : Set ℝ :=
  {c | c ∈ Set.Icc (0 : ℝ) (1 / 2) ∧ abelianIntegral P Q c = 0}

theorem main :
    ∀ n : ℕ, ∃ N : ℕ, ∀ P Q : Poly,
      P.totalDegree ≤ n → Q.totalDegree ≤ n →
        (∀ c ∈ Set.Icc (0 : ℝ) (1 / 2), abelianIntegral P Q c = 0) ∨
        ((zeroLevels P Q).Finite ∧ (zeroLevels P Q).ncard ≤ N) := by
  sorry

end OMA.S_mo_157966
