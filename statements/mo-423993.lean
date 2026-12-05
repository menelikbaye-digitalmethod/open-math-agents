import Mathlib

open InnerProductSpace

/-!
# A harmonic annulus solution with constant boundary data

Source: https://mathoverflow.net/questions/423993

Formalization: AI-generated with Codex (model GPT-6), submitted by @Genbox.

For 0 < r < R, the logarithmic radial interpolant is harmonic on the annulus
and takes the prescribed constant values on its two boundary circles. This
is a concrete annular case, not a general domain well-posedness theorem.
-/
namespace OMA.S_mo_423993

noncomputable def solution (r R a b : ℝ) (z : ℂ) : ℝ :=
  a + ((b-a)/(Real.log R-Real.log r)) * (Real.log ‖z‖ - Real.log r)

theorem main : ∀ (r R a b : ℝ) (hr : 0 < r) (hR : r < R),
    (∀ z : ℂ, r < ‖z‖ → ‖z‖ < R → HarmonicAt (solution r R a b) z) ∧
    (∀ z : ℂ, ‖z‖ = r → solution r R a b z = a) ∧
    (∀ z : ℂ, ‖z‖ = R → solution r R a b z = b) := by
  sorry
end OMA.S_mo_423993
