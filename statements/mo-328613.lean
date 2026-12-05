import Mathlib

/-! # Extensions of holomorphic line bundles
https://mathoverflow.net/questions/328613

Local frame obstruction for the exponential transition on the two coordinate charts of the punctured bidisk. We record the logarithmic derivative in the first coordinate as part of the holomorphic frame data.
-/
namespace OMA.S_mo_328613

def Frame (D : Set (ℂ × ℂ)) (f A : ℂ × ℂ → ℂ) : Prop :=
  ∀ p ∈ D, AnalyticAt ℂ f p ∧ f p ≠ 0 ∧ AnalyticAt ℂ A p ∧
    HasDerivAt (fun z => f (z,p.2)) (A p * f p) p.1

theorem main : ¬ ∃ (r : ℝ) (f g A B : ℂ × ℂ → ℂ), 0 < r ∧
    Frame {p | ‖p.1‖ < r ∧ ‖p.2‖ < r ∧ p.1 ≠ 0} f A ∧
    Frame {p | ‖p.1‖ < r ∧ ‖p.2‖ < r ∧ p.2 ≠ 0} g B ∧
    ∀ z w : ℂ, ‖z‖ < r → ‖w‖ < r → z ≠ 0 → w ≠ 0 →
      f (z,w) = Complex.exp (1 / (z*w)) * g (z,w) := by sorry
end OMA.S_mo_328613
