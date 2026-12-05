import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Int.Interval
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Order.LiminfLimsup

/-!
# Which proportion of elliptic curves over Q is proved to satisfy BSD conjecture?

Source: https://mathoverflow.net/questions/303035

Use the unique integral short Weierstrass model of each rational isomorphism class and the
naive height of Bhargava, Skinner and Zhang (https://arxiv.org/abs/1407.1826).
Over the rationals, complex multiplication is equivalent to having one of the thirteen
listed j-invariants (https://arxiv.org/abs/2411.13526, equations (1.6) and (1.7)).

The question asks what the additional assumption of BSD for every CM curve contributes
to the cited lower bound of more than 66 percent. The family `previouslyVerified`
represents curves already certified by the rank-BSD results used for that bound.
Assuming BSD for every CM curve certifies the union of that family with `cmCurves`.
The theorem gives the exact lower density of this union, uniformly in the family already
certified, so it also applies to the sharper bound in the cited paper. Lower density is
the liminf of the proportions for increasing height cutoffs. Since heights are integers,
integer cutoffs give the same liminf as real cutoffs.
-/

namespace OMA.S_mo_303035

/-- The factor of the short Weierstrass discriminant relevant to nonsingularity. -/
def discriminantFactor (ab : ℤ × ℤ) : ℤ :=
  4 * ab.1 ^ 3 + 27 * ab.2 ^ 2

def IsModel (ab : ℤ × ℤ) : Prop :=
  discriminantFactor ab ≠ 0 ∧
    ∀ p : ℕ, p.Prime → (p : ℤ) ^ 4 ∣ ab.1 → ¬ (p : ℤ) ^ 6 ∣ ab.2

/-- Rational elliptic curves up to rational isomorphism, in their unique integral short models. -/
abbrev Curve := {ab : ℤ × ℤ // IsModel ab}

def height (ab : ℤ × ℤ) : ℕ :=
  max (4 * ab.1.natAbs ^ 3) (27 * ab.2.natAbs ^ 2)

noncomputable def curvesBelow (X : ℕ) : Finset Curve := by
  classical
  exact (((Finset.Icc (-(X : ℤ)) X).product (Finset.Icc (-(X : ℤ)) X)).filter
    (fun ab => height ab < X)).subtype IsModel

def jInvariant (E : Curve) : ℚ :=
  1728 * (4 * (E.val.1 : ℚ) ^ 3) / (discriminantFactor E.val : ℚ)

def rationalCMJ : Finset ℚ :=
  {0, 1728, -3375, 8000, -32768, 54000, 287496, -12288000, 16581375, -884736,
    -884736000, -147197952000, -262537412640768000}

def cmCurves : Set Curve := {E | jInvariant E ∈ rationalCMJ}

noncomputable def proportion (family : Set Curve) (X : ℕ) : ℝ := by
  classical
  exact ((curvesBelow X).filter (fun E => E ∈ family)).card / ((curvesBelow X).card : ℝ)

noncomputable def lowerDensity (family : Set Curve) : ℝ :=
  Filter.liminf (proportion family) Filter.atTop

theorem main :
    ∀ previouslyVerified : Set Curve, (66 / 100 : ℝ) < lowerDensity previouslyVerified →
      lowerDensity (previouslyVerified ∪ cmCurves) = lowerDensity previouslyVerified := by sorry

end OMA.S_mo_303035
