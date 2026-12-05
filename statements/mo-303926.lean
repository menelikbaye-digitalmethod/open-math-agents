import Mathlib
/-! # The grazing expression for a single Fourier mode
For x(t)=a cos t+b sin t, its first two derivatives give
x x''-(x')²=-(a²+b²), independently of t. Hence this grazing expression has
no zeros for a nonzero mode, a concrete case of the criterion in the question.
Source: https://mathoverflow.net/questions/303926
Formalization: AI-generated with Codex, submitted by @Genbox.
-/
namespace OMA.S_mo_303926
noncomputable def f (a b t : ℝ) : ℝ := a*Real.cos t+b*Real.sin t
noncomputable def fp (a b t : ℝ) : ℝ := -a*Real.sin t+b*Real.cos t
theorem main : ∀ a b t : ℝ,
  HasDerivAt (f a b) (fp a b t) t ∧ HasDerivAt (fp a b) (-f a b t) t ∧
  f a b t*(-f a b t)-(fp a b t)^2 = -(a^2+b^2) := by sorry
end OMA.S_mo_303926