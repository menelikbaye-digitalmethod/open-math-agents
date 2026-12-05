import Mathlib

/-!
# Distance from a character sum to the closed span of the complementary frequencies

Source: https://mathoverflow.net/questions/56032
Credit: @strickvl

The circle carries Haar probability measure. For the finite distance problem,
the empty sum has distance zero. For nonempty sets the distance is one, and
the last clause specifies when a norm-one residual actually exists.
-/
namespace OMA.S_mo_56032

open AddCircle MeasureTheory Set
variable {T : ℝ} [Fact (0 < T)]

noncomputable abbrev CircleL1 (T : ℝ) [Fact (0 < T)] := Lp ℂ 1 (@haarAddCircle T _)

noncomputable def outside (F : Finset ℤ) : Submodule ℂ (CircleL1 T) :=
  (Submodule.span ℂ ((fun k : ℤ => (fourierLp 1 k : CircleL1 T)) '' (F : Set ℤ)ᶜ)).topologicalClosure

noncomputable def sumChars (F : Finset ℤ) : CircleL1 T := ∑ k ∈ F, fourierLp 1 k

theorem main : ∀ (T : ℝ) [Fact (0 < T)],
    (∀ F : Set ℤ, (∃ f : AddCircle T → ℂ, Integrable f haarAddCircle ∧
      (∫ x, ‖f x‖ ∂haarAddCircle) = 1 ∧ ∀ k ∈ F, fourierCoeff f k = 1) ↔ F.Subsingleton) ∧
    (Metric.infDist (sumChars (T := T) ∅) (outside (T := T) ∅) = 0) ∧
    (∀ F : Finset ℤ, F.Nonempty → Metric.infDist (sumChars (T := T) F) (outside (T := T) F) = 1) ∧
    (∀ F : Finset ℤ, (∃ v ∈ outside (T := T) F, dist (sumChars F) v = 1) ↔
      (F : Set ℤ).Subsingleton) := by
  sorry

end OMA.S_mo_56032
