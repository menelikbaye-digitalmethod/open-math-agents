import Mathlib

/-!
# The Sierpiński equation 5/a = 1/b + 1/c + 1/d away from q ≡ 0 (mod 252)

Source: https://arxiv.org/abs/2508.07367 (Bilal Ghermoul, "Almost a Complete Proof of the
Generalized Erdős-Straus Conjecture: 5/a = 1/b + 1/c + 1/d"), Theorem 2.1, the main result
of the abstract.

Sierpiński's conjecture asks that 5/a = 1/b + 1/c + 1/d have a solution in positive integers
b, c, d for every integer a ≥ 2. The paper gives explicit polynomial decompositions for every
a ≢ 1 (mod 5) and for every a = 5q + 1 with q ≢ 0 (mod 252). This file states exactly that:
every a ≥ 2, except those with a ≡ 1 (mod 5) and ⌊a/5⌋ ≡ 0 (mod 252), has such a
representation. The remaining case q ≡ 0 (mod 252), which the paper leaves as a conjecture
about the polynomial z(x(5y−1)−y)−x, is not part of this statement.
-/

namespace OMA.S_arxiv_2508_07367

theorem main : ∀ a : ℕ, 2 ≤ a → ¬ (a % 5 = 1 ∧ a / 5 % 252 = 0) →
    ∃ b c d : ℕ, 0 < b ∧ 0 < c ∧ 0 < d ∧ (5 : ℚ) / a = 1 / b + 1 / c + 1 / d := by
  sorry

end OMA.S_arxiv_2508_07367
