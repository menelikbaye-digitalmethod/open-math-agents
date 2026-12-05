import Mathlib

/-!
# Jacobsthal function and its variant restricted to squares

`j n` is the smallest `m` such that among any `m` consecutive integers at least one is coprime
to `n`. `h n` is the smallest `m` such that for every square `a` the numbers `a+1, ..., a+m`
contain one coprime to `n` (the sequence in the question is read as `a+1, ..., a+m`).
The question asks for good upper estimates of `h`, remarking that clearly `h n ≤ j n`.
Formalized here: that remark for all `n ≥ 1`, together with the exact values `j 42 = 6` and
`h 42 = 4`, which show the inequality can be strict. The asymptotic estimates are not covered.

Source: https://mathoverflow.net/questions/70307
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_70307

/-- The Jacobsthal function. -/
noncomputable def jac (n : ℕ) : ℕ :=
  sInf {m : ℕ | 0 < m ∧ ∀ a : ℕ, ∃ i : ℕ, 1 ≤ i ∧ i ≤ m ∧ Nat.Coprime (a + i) n}

/-- The variant restricted to starting points that are squares. -/
noncomputable def jacSq (n : ℕ) : ℕ :=
  sInf {m : ℕ | 0 < m ∧ ∀ s : ℕ, ∃ i : ℕ, 1 ≤ i ∧ i ≤ m ∧ Nat.Coprime (s ^ 2 + i) n}

theorem main : (∀ n : ℕ, 0 < n → jacSq n ≤ jac n) ∧ jac 42 = 6 ∧ jacSq 42 = 4 := by sorry

end OMA.S_mo_70307
