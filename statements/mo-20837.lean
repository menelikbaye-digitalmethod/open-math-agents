import Mathlib

/-! # What is this effect in Fourier/additive synthesis called?
Source: https://mathoverflow.net/questions/20837
-/
namespace OMA.S_mo_20837

noncomputable def carrier (f t : ℝ) : ℂ := Complex.exp (↑(2 * Real.pi * f * t) * Complex.I)

/-- Frequency translation by complex modulation, for finite synthesis and convergent series. -/
theorem main : ∀ {ι : Type*} (a f : ι → ℝ) (o t : ℝ),
    (∀ s : Finset ι, (∑ k ∈ s, a k * Real.sin (2 * Real.pi * (f k + o) * t)) =
      (carrier o t * ∑ k ∈ s, (a k : ℂ) * carrier (f k) t).im) ∧
    (∀ z : ℂ, HasSum (fun k => (a k : ℂ) * carrier (f k) t) z →
      HasSum (fun k => a k * Real.sin (2 * Real.pi * (f k + o) * t)) (carrier o t * z).im) := by sorry

end OMA.S_mo_20837
