import Mathlib

/-! # Multifractal Analysis and Dimension Spectrum of Unions
Source: https://mathoverflow.net/questions/145841

In the Birkhoff-average variant, the dimension spectrum (even together with
which levels are attained) does not determine the dimension of the union of
positive levels. No regularity of the observable is assumed here.
-/
namespace OMA.S_mo_145841

def level {X : Type*} (T : X → X) (f : X → ℝ) (a : ℝ) : Set X :=
  {x | Filter.Tendsto (fun n : ℕ => birkhoffAverage ℝ T f n x)
    Filter.atTop (nhds a)}

/-- Two identity dynamical systems have the same zero-dimensional fibers and
exactly the same attained levels, but their positive-level unions have
Hausdorff dimensions one and two. -/
theorem main : ∃ (f : ℝ → ℝ) (g : (ℝ × ℝ) → ℝ),
    (∀ a : ℝ, dimH (level id f a) = 0 ∧ dimH (level id g a) = 0 ∧
      ((level id f a).Nonempty ↔ (level id g a).Nonempty)) ∧
    dimH (⋃ (a : ℝ) (_ : 0 < a), level id f a) = 1 ∧
    dimH (⋃ (a : ℝ) (_ : 0 < a), level id g a) = 2 := by sorry

end OMA.S_mo_145841
