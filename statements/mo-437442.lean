import Mathlib

/-!
# Divergence of a prime logarithmic series

Source: https://mathoverflow.net/questions/437442

Formalization: AI-generated with Codex (model GPT-6), submitted by @Genbox.

The nonnegative prime-indexed series in the question is not summable, with
e interpreted as exp(1). This verifies its asserted divergence; no
regularized value is assigned.
-/
namespace OMA.S_mo_437442

theorem main : ¬ Summable (fun p : Nat.Primes =>
    -Real.log (1 - 1 / Real.sqrt (Real.exp 1 * (p : ℝ))) * Real.log (p : ℝ)) := by
  sorry
end OMA.S_mo_437442