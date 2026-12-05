import Mathlib

/-! # Density of test functions in the evolution space
https://mathoverflow.net/questions/130276

We state the necessary scalar case of the proposed density, using representatives and the squared Hilbert graph norm. Test functions have support compactly contained in the open time interval.
-/
namespace OMA.S_mo_130276
open MeasureTheory Set

def Test (T : ℝ) (f : ℝ → ℝ) : Prop :=
  ContDiff ℝ ⊤ f ∧ HasCompactSupport f ∧ tsupport f ⊆ Ioo 0 T

def InGraph (T : ℝ) (u v : ℝ → ℝ) : Prop :=
  MemLp u 2 (volume.restrict (Ioo 0 T)) ∧ MemLp v 2 (volume.restrict (Ioo 0 T)) ∧
  ∀ φ, Test T φ → (∫ x in (0:ℝ)..T, u x * deriv φ x) = -(∫ x in (0:ℝ)..T, v x * φ x)

theorem main : ∀ T : ℝ, 0 < T → ∀ u v, InGraph T u v → ∀ ε : ℝ, 0 < ε →
  ∃ f, Test T f ∧ (∫ x in (0:ℝ)..T, (f x - u x)^2 + (deriv f x - v x)^2) < ε := by sorry
end OMA.S_mo_130276
