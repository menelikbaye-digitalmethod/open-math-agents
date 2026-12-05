import Mathlib

/-!
# Closed walks on the loop-plus-edge graph satisfy the Fibonacci recurrence

The question observes: for the graph with two vertices `A`, `B`, a loop at `A` and an
undirected edge `{A, B}`, the number `W_n` of closed walks of length `n ≥ 1` starting at `A`
satisfies `W_1 = 1`, `W_2 = 2` and `W_n = W_(n-1) + W_(n-2)` (Fibonacci numbers).
Here the number of walks of length `n` from `A` to `A` is the `(A, A)` entry of the `n`-th
power of the adjacency matrix `!![1, 1; 1, 0]` (row/column `0` is `A`, a loop contributes
`1` on the diagonal). This file formalizes only this stated observation, not the general
question about which recurrences are realizable by walk counts.

Source: https://mathoverflow.net/questions/44068

Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_44068

theorem main : let M : Matrix (Fin 2) (Fin 2) ℕ := !![1, 1; 1, 0]
    (M ^ 1) 0 0 = 1 ∧ (M ^ 2) 0 0 = 2 ∧
      ∀ n : ℕ, 1 ≤ n → (M ^ (n + 2)) 0 0 = (M ^ (n + 1)) 0 0 + (M ^ n) 0 0 := by sorry

end OMA.S_mo_44068
