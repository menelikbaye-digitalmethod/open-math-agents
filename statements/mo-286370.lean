import Mathlib

/-!
# Generalized tennis: P(n,k,p) > P(nk,1,p) and P(n,k,p) > P(k,n,p), small cases

In a generalized 1-set tennis game the winner of the set is the first player to win `n` games
and the winner of each game is the first player to win `k` points. The stronger player wins each
point with probability `p > 1/2`; `P(n,k,p)` is the probability that the stronger player wins the
set. Here `W p a b` is the probability that the player who wins each round independently with
probability `p` wins `a` rounds before the opponent wins `b` rounds, the game win probability is
`g = W p k k` and `P(n,k,p) = W g n n`.

The question states (from a paper) `P(n,k,p) > P(nk,1,p) = P(1,nk,p)` for `n, k > 1` and
`P(n,k,p) > P(k,n,p)` for `n > k > 1`. This formalizes, for every `p` with `1/2 < p < 1`, only the
special cases (n,k) = (2,2), (3,2), (2,3) of the first statement, the equality
`P(nk,1,p) = P(1,nk,p)` for nk = 4 and 6, and the cases (n,k) = (3,2), (4,2) of the second
statement. The general statements and the combinatorial proof asked for are not formalized.

Source: https://mathoverflow.net/questions/286370

Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_286370

/-- Probability of winning `a` rounds before the opponent wins `b` rounds, when each round is
won independently with probability `p`. -/
noncomputable def W (p : ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 1
  | _ + 1, 0 => 0
  | a + 1, b + 1 => p * W p a (b + 1) + (1 - p) * W p (a + 1) b

/-- `P p n k`: probability that the stronger player wins the set (first to `n` games, each game
first to `k` points, point probability `p`). -/
noncomputable def P (p : ℝ) (n k : ℕ) : ℝ := W (W p k k) n n

theorem main : ∀ p : ℝ, 1 / 2 < p → p < 1 →
    (P p 2 2 > P p 4 1 ∧ P p 3 2 > P p 6 1 ∧ P p 2 3 > P p 6 1) ∧
    (P p 4 1 = P p 1 4 ∧ P p 6 1 = P p 1 6) ∧
    (P p 3 2 > P p 2 3 ∧ P p 4 2 > P p 2 4) := by sorry

end OMA.S_mo_286370
