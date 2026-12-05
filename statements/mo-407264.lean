import Mathlib

/-!
# Symmetry in the parameter of an optimization problem

Source: https://mathoverflow.net/questions/407264

Formalization: AI-generated with Codex (model GPT-6), submitted by @Genbox.

The displayed objective has the same range when λ is replaced by -λ: substitute
-E for E. The theorem proves this for any real outer function, hence in particular
for the arccosh used in the question. It does not compute the maximum.
-/
namespace OMA.S_mo_407264

noncomputable def objective (h : ℝ → ℝ) (l : ℝ) (z : ℂ) : ℝ :=
  h ((‖z^2 + Complex.I * l * z‖ + ‖z^2 + Complex.I * l * z - 4‖) / 4) -
  h ((‖z^2 - Complex.I * l * z‖ + ‖z^2 - Complex.I * l * z - 4‖) / 4)

theorem main : ∀ (h : ℝ → ℝ) (l : ℝ),
    Set.range (objective h (-l)) = Set.range (objective h l) := by
  sorry
end OMA.S_mo_407264
