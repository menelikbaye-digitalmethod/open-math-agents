import Mathlib

/-!
# A rectangular room with 97 reflections

Source: https://math.stackexchange.com/questions/608898
Formalization: AI-generated with Codex (model gpt-6.2), submitted by @Genbox.

The room is [0,49] by [0,50], open on the left, and the incident
line goes through the integer points (0,1) and (1,50). In the
unfolded path its height is 1+49t. The right wall is reached at
t=49 and the opening at t=98. The crossings of horizontal walls
are exactly levels 50j for j from 1 through 96, with no corner
hits. Along with the right-wall reflection this yields 97.
-/

namespace OMA.S_mse_608898

theorem main :
    (∀ j : ℤ, (∃ t : ℚ, 0<t ∧ t<98 ∧ 1+49*t=50*j) ↔ 1 ≤ j ∧ j ≤ 96) ∧
    (¬ (50:ℤ) ∣ 1+49*49) ∧ (¬ (50:ℤ) ∣ 1+49*98) ∧
    (Finset.Icc (1:ℤ) 96).card+1 = 97 := by
  sorry

end OMA.S_mse_608898