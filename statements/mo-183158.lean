import Mathlib

/-!
# Smooth surfaces with countably many exceptions to ruling

Source: https://mathoverflow.net/questions/183158

Question Q2 asks whether there is a smooth surface such that exactly countably
infinitely many of its points lie on no complete line contained in the surface.
The proposition `main` asserts existence of such a surface.

Formalization notes:
* The ambient space is the real coordinate space `ℝ × ℝ × ℝ`.
* A smooth surface is modeled as an embedded smooth hypersurface without
  boundary. Locally it is the zero set of a smooth real function with nonzero
  derivative along the surface. The surface need not be a closed subset of
  the ambient space, as clarified in the source discussion.
* A complete affine line through `p` has a nonzero direction `v` and includes
  `p + t • v` for every real parameter `t`.
* The exceptional set consists exactly of surface points on no such line,
  and is required to be both countable and infinite.
-/

namespace OMA.S_mo_183158

abbrev Point := ℝ × ℝ × ℝ

def SmoothSurface (S : Set Point) : Prop :=
  ∀ p ∈ S, ∃ (U : Set Point) (f : Point → ℝ),
    IsOpen U ∧ p ∈ U ∧ ContDiffOn ℝ ⊤ f U ∧
    (∀ q ∈ S ∩ U, fderiv ℝ f q ≠ 0) ∧
    S ∩ U = {q ∈ U | f q = 0}

def HasLine (S : Set Point) (p : Point) : Prop :=
  ∃ v : Point, v ≠ 0 ∧ ∀ t : ℝ, p + t • v ∈ S

def Exceptional (S : Set Point) : Set Point :=
  {p | p ∈ S ∧ ¬ HasLine S p}

theorem main : ∃ S : Set Point, SmoothSurface S ∧
    (Exceptional S).Countable ∧ (Exceptional S).Infinite := by
  sorry

end OMA.S_mo_183158
