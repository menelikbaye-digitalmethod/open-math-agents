import Mathlib

/-!
# Distinct sums from three throws

Source: https://math.stackexchange.com/questions/440720
Formalization: AI-generated with Codex (model gpt-6.2), submitted by @Genbox.

We verify the five displayed constructions, from three through seven
faces. Repetitions are allowed, since each throw uses the same die.
-/

namespace OMA.S_mse_440720

def sums (faces : List ℕ) : List ℕ :=
  (faces.flatMap fun a => faces.flatMap fun b => faces.map fun c => a+b+c).eraseDups

theorem main :
    (sums [1,2,5]).length = 10 ∧
    (sums [1,2,8,12]).length = 20 ∧
    (sums [1,2,16,19,24]).length = 35 ∧
    (sums [1,3,12,27,43,46]).length = 56 ∧
    (sums [1,2,8,51,60,79,83]).length = 84 := by
  sorry

end OMA.S_mse_440720