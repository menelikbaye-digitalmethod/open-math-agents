import Mathlib

/-!
# Integer intervals for good form on ruled surfaces

Krishna Hanumanthu, Cyril J. Jacob, Suhas B. N., and Amit Kumar Singh,
*Rationality of Seshadri constants on blow-ups of ruled surfaces*,
the numerical existence claim in the proof of Theorem 3.5, equations (3.9) and (3.10).
https://arxiv.org/abs/2407.18678

The coefficient a is e + 2 in the nonnegative case and 2 − e in the negative case.
In both cases the paper gives an explicit threshold on the number r of points above
which there is a positive integral scale s satisfying both inequalities.
-/

namespace OMA.S_arxiv_2407_18678

theorem main : ∀ a r : ℤ, 2 ≤ a →
    (4 * a - 1) * (8 * a - 1)^2 ≤ 4 * r →
    ∃ s : ℕ, 0 < s ∧ 4 * (s : ℤ)^2 * a - 4 ≥ 4 * r ∧
      4 * r ≥ 4 * (s : ℤ)^2 * a - (s : ℤ)^2 := by
  sorry

end OMA.S_arxiv_2407_18678
