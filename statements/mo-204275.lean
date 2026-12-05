import Mathlib

/-!
For the unit sphere, an example of the surface in the question, stereographic
projection gives rational coordinates. The displayed map lands on the sphere,
and u/(1+w), v/(1+w) recover the two parameters.

Source: https://mathoverflow.net/questions/204275
Formalization: AI-generated with Codex (model gpt-6.1-terra), submitted by @Genbox.
-/

namespace OMA.S_mo_204275

noncomputable def u (s t : ℝ) : ℝ := 2 * s / (1 + s ^ 2 + t ^ 2)
noncomputable def v (s t : ℝ) : ℝ := 2 * t / (1 + s ^ 2 + t ^ 2)
noncomputable def w (s t : ℝ) : ℝ := (1 - s ^ 2 - t ^ 2) / (1 + s ^ 2 + t ^ 2)

theorem main : ∀ s t : ℝ,
    u s t ^ 2 + v s t ^ 2 + w s t ^ 2 = 1 ∧
    u s t / (1 + w s t) = s ∧ v s t / (1 + w s t) = t := by sorry

end OMA.S_mo_204275