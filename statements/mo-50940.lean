import Mathlib

/-!
# Elliptic curves with a fixed rational branch locus

Source: https://mathoverflow.net/questions/50940
This is the degree-two, four-branch-point case of the finiteness assertion in Question 2.
Fix distinct rational points a, b, c and infinity in the projective line. A degree-two
elliptic cover étale outside those points branches at all four by Riemann–Hurwitz.
Its quadratic function field is given by y² = t (x - a)(x - b)(x - c), with t nonzero:
the rational function defining the quadratic extension has odd valuation precisely at
the four branch points, so it differs from t (x - a)(x - b)(x - c) by a square.
Conversely this equation gives a degree-two cover with that branch locus.
The change X = t x, Y = t y gives the Weierstrass model below, with cover coordinate X / t.
The quotient takes isomorphism classes of the source elliptic curves over the rationals
via admissible Weierstrass changes of variables.
-/

namespace OMA.S_mo_50940

def branchModel (a b c : ℚ) (t : ℚˣ) : WeierstrassCurve ℚ :=
  ⟨0, -↑t * (a + b + c), 0, (↑t : ℚ) ^ 2 * (a * b + a * c + b * c),
    -(↑t : ℚ) ^ 3 * a * b * c⟩

abbrev CurveClass := MulAction.orbitRel.Quotient (WeierstrassCurve.VariableChange ℚ)
  (WeierstrassCurve ℚ)

def curveClass (W : WeierstrassCurve ℚ) : CurveClass :=
  Quotient.mk _ W

def fixedBranchClasses (a b c : ℚ) : Set CurveClass :=
  {C | ∃ t : ℚˣ, (branchModel a b c t).IsElliptic ∧ C = curveClass (branchModel a b c t)}

theorem main : ∀ a b c : ℚ, a ≠ b → a ≠ c → b ≠ c → (fixedBranchClasses a b c).Finite := by
  sorry

end OMA.S_mo_50940
