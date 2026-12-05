import Mathlib

/-!
# A harmonic solution outside L² on the real line

On the complete noncompact bounded-geometry manifold ℝ, u=1 solves u″=0,
while the zero right-hand side is in L² and u is not. This shows that the
stated regularity conclusion needs an additional condition on the chosen
solution. We formalize the L² obstruction, not a Sobolev-space construction.

Source: https://mathoverflow.net/questions/334058
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_334058

open MeasureTheory

theorem main : (∀ x : ℝ, deriv (fun y : ℝ => deriv (fun _ : ℝ => (1:ℝ)) y) x = 0) ∧
  MemLp (fun _ : ℝ => (0:ℝ)) 2 volume ∧ ¬ MemLp (fun _ : ℝ => (1:ℝ)) 2 volume := by sorry

end OMA.S_mo_334058