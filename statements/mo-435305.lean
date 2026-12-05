import Mathlib

/-!
Source: https://mathoverflow.net/questions/435305
Credit: @joaonevess

Let $\Omega= B(0,1)\setminus\{ (x_1,0): x_1\geq0 \}\subset \mathbb{R}^2$
be the unit ball off a radius.
Question how to show that $\Omega$ is not a $W^{1,1}$-extension domain?

The answer using a product of a horizontal cutoff and a vertical step
settles the question by obstructing the existence of the vertical weak
derivative across the slit. The proof verifies both weak derivatives on
the slit disk and then tests a hypothetical extension against smooth
functions supported in thinner strips around the slit.

The disk is the Euclidean open unit disk, with the nonnegative horizontal
ray removed. The Sobolev data are almost-everywhere representatives of
an integrable function and its two integrable first weak coordinate
derivatives. Weak differentiation uses integration by parts against
globally smooth functions with compact support contained in the domain.
The W¹,¹ norm is the sum of the three L¹ norms. The operator in the
definition of extension domain is a map agreeing almost everywhere
on the domain and satisfying the stated uniform norm bound. The
discussion of removing a full diameter is background for the radial-slit
question.

The scratch check verifies the weak derivative identities on the slit
domain and the positive integral that survives the shrinking strip tests.
-/

open Filter MeasureTheory Set
open scoped Topology ContDiff

namespace OMA.S_mo_435305

abbrev Plane := ℝ × ℝ

def disk : Set Plane := {p | p.1 ^ 2 + p.2 ^ 2 < 1}

def slitDisk : Set Plane := {p ∈ disk | ¬ (0 ≤ p.1 ∧ p.2 = 0)}

noncomputable def directionalDerivative (e : Plane) (φ : Plane → ℝ) (p : Plane) : ℝ :=
  fderiv ℝ φ p e

def WeakPartial (s : Set Plane) (e : Plane) (u g : Plane → ℝ) : Prop :=
  ∀ φ : Plane → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ s →
    (∫ p in s, u p * directionalDerivative e φ p) = -(∫ p in s, g p * φ p)

structure Sobolev (s : Set Plane) where
  value : Plane → ℝ
  dx : Plane → ℝ
  dy : Plane → ℝ
  value_integrable : IntegrableOn value s
  dx_integrable : IntegrableOn dx s
  dy_integrable : IntegrableOn dy s
  weak_x : WeakPartial s (1, 0) value dx
  weak_y : WeakPartial s (0, 1) value dy

noncomputable def sobolevNorm {s : Set Plane} (u : Sobolev s) : ℝ :=
  (∫ p in s, |u.value p|) + (∫ p in s, |u.dx p|) + (∫ p in s, |u.dy p|)

def ExtensionDomain (s : Set Plane) : Prop :=
  ∃ (E : Sobolev s → Sobolev univ) (c : ℝ), 0 < c ∧ ∀ u,
    (E u).value =ᵐ[volume.restrict s] u.value ∧ sobolevNorm (E u) ≤ c * sobolevNorm u

theorem main : ¬ ExtensionDomain slitDisk := by
  sorry

end OMA.S_mo_435305

