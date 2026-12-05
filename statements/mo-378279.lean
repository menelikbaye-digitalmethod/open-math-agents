import Mathlib

/-!
# The minimum in an Euler-totient sum

For every natural x ≥ 1, q = 1 is allowed in the minimum in the question.
Its inner sum is empty, giving zero, while every summand for every q is
nonnegative. Thus the minimum, as written, is exactly zero for these x.

Source: https://mathoverflow.net/questions/378279
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_378279

noncomputable def E (x q : ℕ) : ℝ := (x : ℝ) / q *
  ∑ a ∈ Finset.Ico 1 q, if Nat.Coprime a q then
    ∑ b ∈ Finset.Ico 1 a, if Nat.Coprime b a then
      (Nat.totient (a + b*q) : ℝ) / ((a : ℝ) * (a + b*q : ℕ)) else 0
  else 0

theorem main : ∀ x : ℕ, 1 ≤ x → E x 1 = 0 ∧ 1 ≤ Nat.sqrt x ∧
    ∀ q : ℕ, 0 ≤ E x q := by sorry

end OMA.S_mo_378279