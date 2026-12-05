import Mathlib

/-!
# A lower bound for the one-dimensional trace constant

On the interval [0,L], the test function u(x)=x−L/2 has boundary sum zero,
boundary squared norm L²/2 and Dirichlet energy L. Therefore any constant
valid for this test function is at least L/2. This does not prove the sharp
inequality for all functions or address unbounded domains.

Source: https://mathoverflow.net/questions/187460
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_187460

open scoped Interval

theorem main : ∀ L C : ℝ, 0 < L →
  (0-L/2)+(L-L/2)=0 ∧
  ((0-L/2)^2+(L-L/2)^2 ≤ C * (∫ x in (0:ℝ)..L, (1:ℝ)^2) → L/2 ≤ C) := by sorry

end OMA.S_mo_187460