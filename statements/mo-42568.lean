import Mathlib

/-! Source: https://mathoverflow.net/questions/42568 -/

namespace OMA.S_mo_42568

open scoped Quaternion

/-- The denominators outside a central ideal, expressed in the ambient ring. -/
def OutsideCenterIdeal {R : Type} [Ring R] (m : Ideal (Subring.center R)) (r : R) : Prop :=
  ∃ hr : r ∈ Subring.center R, (⟨r, hr⟩ : Subring.center R) ∉ m

/-- The universal property of the localization at the central complement. -/
def CentralLocalization {R K : Type} [Ring R] [Ring K]
    (m : Ideal (Subring.center R)) (j : R →+* K) : Prop :=
  (∀ r, OutsideCenterIdeal m r → IsUnit (j r)) ∧
  ∀ (A : Type) [Ring A] (f : R →+* A),
    (∀ r, OutsideCenterIdeal m r → IsUnit (f r)) → ∃! g : K →+* A, g.comp j = f

/-- A commutative central localization annihilates each commutator after multiplication by a denominator. A product with the quaternion division ring is a noncommutative von Neumann regular example with field localization. -/
theorem main : (∀ {R K : Type} [Ring R] [Field K] (S : Submonoid R) [OreLocalization.OreSet S],
    Nonempty (OreLocalization S R ≃+* K) →
      ∀ a b : R, ∃ s : S, (s : R) * (a * b - b * a) = 0) ∧
(∃ (m : Ideal (Subring.center (ℝ × ℍ[ℝ]))) (j : (ℝ × ℍ[ℝ]) →+* ℝ),
    m.IsMaximal ∧ CentralLocalization m j ∧
    (∀ r : ℝ × ℍ[ℝ], ∃ s : ℝ × ℍ[ℝ], r * s * r = r) ∧
    ∃ a b : ℝ × ℍ[ℝ], a * b ≠ b * a) := by sorry

end OMA.S_mo_42568
