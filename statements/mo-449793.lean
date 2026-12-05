import Mathlib

/-! For one output bit of a uniformly random map on the one-bit cube, the mean squared Walsh coefficients at weights zero and one are both 1/2. The four equally likely Boolean functions are summed explicitly; no higher-dimensional concentration is claimed.
Source: https://mathoverflow.net/questions/449793
Formalization: AI-generated with Codex, submitted by @Genbox. -/
namespace OMA.S_mo_449793
open scoped BigOperators
theorem main :
  (∑ f : Fin 2 → Bool, (((if f 0 then (1 : ℚ) else -1) + (if f 1 then 1 else -1)) / 2) ^ 2) / 4 = 1 / 2 ∧
  (∑ f : Fin 2 → Bool, (((if f 0 then (1 : ℚ) else -1) - (if f 1 then 1 else -1)) / 2) ^ 2) / 4 = 1 / 2 := by sorry
end OMA.S_mo_449793