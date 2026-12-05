import Mathlib

/-! # Almost geodesics in Riemannian manifolds which cannot be loops
https://mathoverflow.net/questions/463707

Counterexamples with target the Euclidean plane (infinite injectivity radius).
The source is an open subset U of the same plane with its induced Euclidean
metric. The segment t ↦ t i is a unit speed straight geodesic in U. We use a
smooth ambient extension of the map on U; its real Fréchet derivative there
is the tangent map. Length is the integral of speed.
-/
namespace OMA.S_mo_463707

theorem main : ∀ ε L : ℝ, 0 < ε → 0 < L →
    ∃ (U : Set ℂ) (f : ℂ → ℂ) (b : ℝ), IsOpen U ∧
    ContDiff ℝ ⊤ f ∧
    (∀ z ∈ U, ∀ v : ℂ, (1-ε)*‖v‖ ≤ ‖fderiv ℝ f z v‖ ∧
      ‖fderiv ℝ f z v‖ ≤ (1+ε)*‖v‖) ∧ 0 < b ∧
    (∀ t ∈ Set.Icc 0 b, (t : ℂ)*Complex.I ∈ U) ∧
    f 0 = f ((b : ℂ)*Complex.I) ∧
    0 < (∫ t in (0:ℝ)..b, ‖deriv (fun s : ℝ => f ((s:ℂ)*Complex.I)) t‖) ∧
    (∫ t in (0:ℝ)..b, ‖deriv (fun s : ℝ => f ((s:ℂ)*Complex.I)) t‖) < L := by sorry
end OMA.S_mo_463707
