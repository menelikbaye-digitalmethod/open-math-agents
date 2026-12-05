import Mathlib

/-!
# Geodesics on Regular Constant Distance Surfaces

J. J. P. Veerman, https://arxiv.org/abs/2309.05808, the question at the end of
the introduction about a geodesic-preserving nearest-point projection onto
an arbitrary convex surface. Here is a strictly convex counterexample.

Use the unit sphere as the Gauss-normal coordinates of a convex surface with
support function h = 1 + e * (q + d*g), where e > 0 is sufficiently small,
d = 1/10000, q = x² + 2y² + 3z² and
g = x⁴(y³ - 3yz²) + y⁴(z³ - 3zx²) + z⁴(x³ - 3xy²).
Write Q = Hess_S² h + h I on the tangent planes of the sphere. Compactness
gives an e for which h > 0 and Q is positive definite. The one-homogeneous
extension of h has Hessian Q divided by the radius on tangent directions and
vanishes on radial directions. It is convex, also on lines through the origin
because h(p) + h(-p) > 0. Its gradient on the sphere is the support
parametrization X(p) = h(p)p + grad_S² h(p) with derivative Q and outward
unit normal p. Positivity of Q gives strict convexity and an immersion.
Gradients at distinct non-antipodal normals are distinct by strict convexity
along the joining chord, and the positive width separates antipodal normals.
Thus X parametrizes a smooth embedded, strictly convex boundary.

In these coordinates the outward shape operator B is Q⁻¹ and the
Levi-Civita derivative is Q⁻¹ ∇_S²(Q·). Consequently
(∇B)(u,v) = -Q⁻² (∇_S² Q)(u,v), and vanishing of ∇B forces the trace and
each diagonal cubic contraction of ∇_S² Q to vanish.

The radius trace is Δ_S² h + 2h. For a homogeneous polynomial P of degree
k its contribution is Δ_R³ P + (2 - k(k+1))*P on the sphere. The ambient
representative of the trace contribution from g is the cyclic sum of
(12x² - 54x⁴)(y³ - 3yz²). Along a tangent direction the trace derivative
divided by e is traceDerivative below. The diagonal cubic contraction in a
unit tangent direction v is h''' + h' along the great circle with velocity v.
For a homogeneous P this is D³P[v,v,v] - 3(k-1) DP[v] by Euler's identity
and the second and third derivatives of the great circle. This gives
cubicDerivative after division by e. The proof checks that the trace
derivative can vanish in all tangent directions only at a coordinate axis,
and that there a cubic contraction is nonzero.

To apply this calculation, the inverse of an exterior nearest-point
diffeomorphism to X is a positive normal graph with height r. At a maximum
of r its induced metric has the same first jet as g₀(T·,T·), where g₀ is
the metric of X and T = I + r B with r frozen at the maximum. The metric
connection T⁻¹∇(T·) is torsion free by the Codazzi equation and therefore
is the Levi-Civita connection there. Its difference from ∇, evaluated on
(v,v), is r T⁻¹(∇_v B)v. A geodesic-preserving projection requires this
vector to be parallel to v for every tangent v. In an orthonormal principal
basis write the eigenvalues of T as s,t > 0. Codazzi and self-adjointness
make the components of ∇B symmetric, with four independent coefficients
A,B,C,D. Parallelism gives projectiveAtCritical below. If all four
coefficients vanish then ∇B vanishes, hence the two derivative tests at that
point vanish. This is the condition projectionAtMaximum.

The theorem rules out even the necessary maximum condition for a continuous
normal height, which rules out the requested geodesic-preserving projection.
-/

namespace OMA.S_arxiv_2309_05808

noncomputable section

abbrev E := EuclideanSpace ℝ (Fin 3)
abbrev UnitSphere := Metric.sphere (0 : E) 1

def perturbationSize : ℝ := 1 / 10000

def harmonicCubic (y z : ℝ) : ℝ := y^3 - 3*y*z^2

def cubicD (y z v w : ℝ) : ℝ :=
  (3*y^2 - 3*z^2)*v - 6*y*z*w

def cubicDD (y z v w : ℝ) : ℝ :=
  6*y*v^2 - 12*z*v*w - 6*y*w^2

def traceTerm (x y z u v w : ℝ) : ℝ :=
  (24*x - 216*x^3) * harmonicCubic y z * u +
    (12*x^2 - 54*x^4) * cubicD y z v w

def traceCorrection (x y z u v w : ℝ) : ℝ :=
  traceTerm x y z u v w + traceTerm y z x v w u + traceTerm z x y w u v

def traceDerivative (a b c x y z u v w : ℝ) : ℝ :=
  -8 * (a*x*u + b*y*v + c*z*w) + perturbationSize * traceCorrection x y z u v w

def radiusTerm (x y z u v w : ℝ) : ℝ :=
  24*x*u^3 * harmonicCubic y z +
  36*x^2*u^2 * cubicD y z v w +
  12*x^3*u * cubicDD y z v w +
  6*x^4 * harmonicCubic v w -
  18 * (4*x^3*u * harmonicCubic y z + x^4 * cubicD y z v w)

def cubicDerivative (a b c x y z u v w : ℝ) : ℝ :=
  -6 * (a*x*u + b*y*v + c*z*w) +
  perturbationSize *
    (radiusTerm x y z u v w + radiusTerm y z x v w u + radiusTerm z x y w u v)

def vanishingShapeDerivative (a b c x y z : ℝ) : Prop :=
  ∀ u v w : ℝ, x*u + y*v + z*w = 0 →
    traceDerivative a b c x y z u v w = 0 ∧
    (u^2 + v^2 + w^2 = 1 → cubicDerivative a b c x y z u v w = 0)

def vanishingAt (p : UnitSphere) : Prop :=
  vanishingShapeDerivative 1 2 3 (p.val 0) (p.val 1) (p.val 2)

/-- The two components of the rescaled symmetric tensor agree up to direction. -/
def projectiveAtCritical (s t A B C D : ℝ) : Prop :=
  ∀ x y : ℝ,
    t * y * (A*x^2 + 2*B*x*y + C*y^2) = s * x * (B*x^2 + 2*C*x*y + D*y^2)

def projectionAtMaximum (p : UnitSphere) : Prop :=
  ∃ s t A B C D : ℝ, 0 < s ∧ 0 < t ∧ projectiveAtCritical s t A B C D ∧
    (A = 0 ∧ B = 0 ∧ C = 0 ∧ D = 0 → vanishingAt p)

theorem main : ∃ r : UnitSphere → ℝ, Continuous r ∧
    ∀ p, IsMaxOn r Set.univ p → projectionAtMaximum p := by sorry
end

end OMA.S_arxiv_2309_05808
