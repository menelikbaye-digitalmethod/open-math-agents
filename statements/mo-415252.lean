import Mathlib

/-!
Source: https://mathoverflow.net/questions/415252
Formalization: AI-generated with Codex, submitted by @Genbox.

For the first split of a unit mass with a uniform U on [0,1], the smaller
fragment is min(U,1-U). Its tail probability is 1−2t for 0 ≤ t ≤ 1/2.
The probability is represented by Lebesgue measure on [0,1], which has
mass one. This does not address the process at later steps or asymptotics.
-/
namespace OMA.S_mo_415252

open MeasureTheory
open scoped ENNReal

theorem main : ∀ (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1/2),
    volume {u : ℝ | u ∈ Set.Icc (0 : ℝ) 1 ∧ t ≤ min u (1-u)} =
      ENNReal.ofReal (1-2*t) := by
  sorry

end OMA.S_mo_415252
