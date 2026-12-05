import Mathlib

/-!
# Strict area saving versus a uniform relative gap at a smooth boundary
Source: https://mathoverflow.net/questions/436095
Credit: @RGerhardt-Pressmind
-/
namespace OMA.S_mo_436095
/-- Unit circle patch of angular half-width t. Its spanning segment has length
2 sin(t) and its boundary arc has length 2t. The Euclidean cut-off ball
centered at the middle of the arc has radius 2 sin(t/2). -/
noncomputable def arc (t : ℝ) := 2*t
noncomputable def chord (t : ℝ) := 2*Real.sin t
/-- Existence of a first-order area-decreasing variation implies a strict saving. -/

theorem main :
(∀ t : ℝ, 0<t → t<Real.pi/2 → chord t < arc t) ∧
(∀ γ T : ℝ, 0<γ → 0<T → ∃ t : ℝ, 0<t ∧ t<T ∧ t<Real.pi/2 ∧
  (1-γ)*arc t < chord t) ∧
(∀ (area : ℝ → ℝ) (s m : ℝ), HasDerivAt area s 0 → s<0 →
  (∀ t, m≤area t) → m<area 0) := by
  sorry
end OMA.S_mo_436095
