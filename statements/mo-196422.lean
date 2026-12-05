import Mathlib

/-!
# Killing a Feller Process
Source: https://mathoverflow.net/questions/196422

On the deterministic paths `X x t`, expectations under the path law (a point mass) are evaluations. Killing at the first zero retains this evaluation exactly when there is no zero in `[0,t]`.
-/
namespace OMA.S_mo_196422
open Filter Topology

def X (x t : ℝ) := x + t
def P (t : ℝ) (g : ℝ → ℝ) (x : ℝ) := g (X x t)
noncomputable def killed (t : ℝ) (g : ℝ → ℝ) (x : ℝ) : ℝ := by
  classical
  exact if ∃ u ∈ Set.Icc 0 t, X x u = 0 then 0 else P t g x

theorem main :
    (∀ g, P 0 g = g) ∧ (∀ s t g, P s (P t g) = P (s + t) g) ∧
    (∀ t (g : ZeroAtInftyContinuousMap ℝ ℝ), Continuous (P t g) ∧
      Tendsto (P t g) (cocompact ℝ) (𝓝 0)) ∧
    (∀ (g : ZeroAtInftyContinuousMap ℝ ℝ) (ε : ℝ), 0 < ε → ∃ δ > (0 : ℝ),
      ∀ t ∈ Set.Ico 0 δ, ∀ x, dist (P t g x) (g x) < ε) ∧
    ∃ f : ℝ → ℝ, Continuous f ∧ HasCompactSupport f ∧ ¬ Continuous (killed 1 f) := by sorry

end OMA.S_mo_196422
