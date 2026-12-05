import Mathlib

/-! # Is the timelike free boson CFT a valid CFT as per Segal's functorial CFT prescription?
Source: https://mathoverflow.net/questions/408139

Hilbert-space Segal obstruction. A positive-length cylinder must give a bounded
(in fact trace class) map of the circle space. In the oscillator-vacuum sector
of the real timelike boson the momentum wave functions are in L²(dp), with
energy -p² in normalized units. For the unit cylinder, propagation on bounded
momentum packets must thus agree with multiplication by exp(p²). A constant
vacuum energy only rescales the operator by a nonzero scalar. No circle space
containing this sector admits even this one necessary cylinder map.
-/
namespace OMA.S_mo_408139
open MeasureTheory
noncomputable abbrev Packets := Lp ℂ 2 (volume : Measure ℝ)

theorem main : ∀ (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (J : Packets →ₗᵢ[ℂ] H),
    ¬ ∃ A : H →L[ℂ] H, ∀ f : Packets,
      (∃ R : ℝ, ∀ᵐ p : ℝ, R < |p| → f p = 0) →
      ∃ g : Packets, A (J f) = J g ∧
        ∀ᵐ p : ℝ, g p = (Real.exp (p^2) : ℂ) * f p := by sorry

end OMA.S_mo_408139
