import Mathlib

/-!
# When does the map from a normed vector cone to its double dual preserve norms?

Source: https://mathoverflow.net/questions/355043
Credit: @harryxo

For a real vector cone with a monotone norm, is the canonical evaluation map into the
double dual norm-preserving? The author's answer asserts this for all such cones.

`main` states that evaluation at every cone element has its original norm in the
double dual. A disproof would give a monotone cone norm and an element for which
the dual norm of evaluation differs from that norm.

Formalization notes:
* The cone `P` is embedded in its enveloping real vector space `E = P - P`, as in
  the source. Salience expresses that the cone order is a partial order.
* The cone norm is given by its values on `P`. On the cone, the source's order
  `x ≤ y` means `y - x ∈ P`.
* Additive, nonnegative-homogeneous functionals on the cone extend uniquely to
  real linear functionals on `E` by taking differences. The unit dual ball consists
  of those positive functionals bounded by one on the primal unit ball.
* Taking the supremum of evaluation over that dual unit ball is the norm on the
  double dual evaluated at the image of the given element.
-/

namespace OMA.S_mo_355043

structure IsMonotoneConeNorm {E : Type*} [AddCommGroup E] [Module ℝ E]
    (P : PointedCone ℝ E) (ν : E → ℝ) : Prop where
  nonneg : ∀ x ∈ P, 0 ≤ ν x
  eq_zero_iff : ∀ x ∈ P, ν x = 0 ↔ x = 0
  smul : ∀ (c : ℝ), 0 ≤ c → ∀ x ∈ P, ν (c • x) = c * ν x
  add_le : ∀ x ∈ P, ∀ y ∈ P, ν (x + y) ≤ ν x + ν y
  mono : ∀ x ∈ P, ∀ y ∈ P, y - x ∈ P → ν x ≤ ν y

def positiveDualUnitBall {E : Type*} [AddCommGroup E] [Module ℝ E]
    (P : PointedCone ℝ E) (ν : E → ℝ) : Set (E →ₗ[ℝ] ℝ) :=
  {f | (∀ x ∈ P, 0 ≤ f x) ∧ ∀ x ∈ P, ν x ≤ 1 → f x ≤ 1}

theorem main : ∀ (E : Type*) [AddCommGroup E] [Module ℝ E]
    (P : PointedCone ℝ E) (ν : E → ℝ), (P : ConvexCone ℝ E).Salient →
    (∀ x, ∃ a ∈ P, ∃ b ∈ P, x = a - b) →
    IsMonotoneConeNorm P ν → ∀ x ∈ P,
    sSup ((fun f : E →ₗ[ℝ] ℝ => f x) '' positiveDualUnitBall P ν) = ν x := by
  sorry

end OMA.S_mo_355043
