import Mathlib

/-!
The question asks whether polynomials with a common zero modulo every power of the maximal ideal of
a complete noetherian local ring have a common zero in the ring; in the smooth case this is Hensel's
lemma. This file states Hensel's lemma over the p-adic integers: if ‖F(a)‖ < ‖F'(a)‖², then F has a
root z with ‖z − a‖ < ‖F'(a)‖.

Source: https://mathoverflow.net/questions/317368
-/

namespace OMA.S_mo_317368

/-- Hensel's lemma over ℤ_p. -/
theorem main : ∀ (p : ℕ) [Fact p.Prime] (F : Polynomial ℤ_[p]) (a : ℤ_[p]),
    ‖F.aeval a‖ < ‖F.derivative.aeval a‖ ^ 2 →
      ∃ z : ℤ_[p], F.aeval z = 0 ∧ ‖z - a‖ < ‖F.derivative.aeval a‖ := by
  sorry

end OMA.S_mo_317368
