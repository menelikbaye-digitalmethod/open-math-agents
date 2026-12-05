import Mathlib

/-!
# Fibonacci entry point: Salle's bound z(n) <= 2n and its extremal cases
Question: with `z(n) = min {k > 0 : n ∣ F_k}` (the Fibonacci entry point), Salle's result is
`z(n) ≤ 2n` for all `n`, with equality for `n = 6 * 5^k`; the question asks about the density of
`{n : z(n) > n/4}`.

Formalized here: only the finite parts of the facts the question recalls (not the density
question): (1) `z(n) ≤ 2n` for every `n` with `1 ≤ n ≤ 150`, i.e. some `k` with `0 < k ≤ 2n` has
`n ∣ F_k`; (2) for `n = 6 * 5^j` with `j ≤ 3` (so `n = 6, 30, 150, 750`) we have
`z(n) = 2n`: `n ∣ F_{2n}` and `n` divides none of `F_k` for `0 < k < 2n`.

Source: https://mathoverflow.net/questions/351287
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_351287

theorem main : (∀ n : ℕ, 1 ≤ n → n ≤ 150 → ∃ k : ℕ, 0 < k ∧ k ≤ 2 * n ∧ n ∣ Nat.fib k) ∧
    (∀ j : ℕ, j ≤ 3 →
      (6 * 5 ^ j) ∣ Nat.fib (2 * (6 * 5 ^ j)) ∧
      ∀ k : ℕ, 0 < k → k < 2 * (6 * 5 ^ j) → ¬ (6 * 5 ^ j) ∣ Nat.fib k) := by sorry

end OMA.S_mo_351287
