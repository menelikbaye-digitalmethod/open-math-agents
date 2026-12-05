import Mathlib

/-!
# A sharp uniform bound for a harmonic-exponent sum

For the sum in the question and all unit complex z, its norm is at most N.
The bound is attained at z = 1, so it is the best bound uniform in z.
Complex powers use Lean's principal logarithm convention.

Source: https://mathoverflow.net/questions/279602
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_279602

noncomputable def H (n : ℕ) : ℝ := ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / k
noncomputable def S (N : ℕ) (z : ℂ) : ℂ := ∑ n ∈ Finset.Icc 1 N, z ^ (H n : ℂ)

theorem main : ∀ N : ℕ, (∀ z : ℂ, ‖z‖ = 1 → ‖S N z‖ ≤ N) ∧ ‖S N 1‖ = N := by sorry

end OMA.S_mo_279602