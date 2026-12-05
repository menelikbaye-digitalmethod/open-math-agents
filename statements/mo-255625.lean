import Mathlib

/-! Source: https://mathoverflow.net/questions/255625 -/

open MeasureTheory Set

namespace OMA.S_mo_255625

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

noncomputable def marginal {d e : ℕ} (p : Space d × Space e → ℝ) (t : Space d) : ℝ :=
  ∫ y : Space e, p (t, y)

/-- With a continuous joint density dominated by an integrable envelope on
the fibers, the conditional probability of a Borel event has a continuous
version if every fiber meets the boundary of the event in a null set. -/
theorem main : ∀ (d e : ℕ) (p : Space d × Space e → ℝ)
    (g : Space e → ℝ) (B : Set (Space d × Space e)),
    Continuous p → Integrable p (volume.prod volume) →
    (∫ z, p z ∂(volume.prod volume)) = 1 →
    (∀ t y, 0 ≤ p (t, y) ∧ p (t, y) ≤ g y) →
    Integrable g → (∀ t, 0 < marginal p t) → MeasurableSet B →
    (∀ t : Space d, ∀ᵐ y : Space e ∂volume, (t, y) ∉ frontier B) →
    ∃ q : Space d → ℝ, Continuous q ∧ (∀ t, q t ∈ Icc 0 1) ∧
      ∀ S : Set (Space d), MeasurableSet S →
        (∫ t in S, q t * marginal p t) =
          ∫ z in (S ×ˢ (univ : Set (Space e))) ∩ B, p z ∂(volume.prod volume) := by sorry

end OMA.S_mo_255625
