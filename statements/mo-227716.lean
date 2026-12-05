import Mathlib

/-!
# The smallest pentagonal number that is a sum of 4 consecutive pentagonal numbers is 330

Question: p(n) = n(3n-1)/2 is the n-th pentagonal number and pp(n) is the smallest pentagonal
number that is a sum of n consecutive pentagonal numbers p(N) + ... + p(N+n-1) (N >= 1), if it
exists. The asker states pp(4) = 330 and writes it as 5 + 12 + 22 + 35; that sum is actually 74
(a typo in the question): the correct decomposition is 330 = p(6) + p(7) + p(8) + p(9) =
51 + 70 + 92 + 117, and 330 = p(15).

Formalized here (with the corrected decomposition): 330 = p(6) + p(7) + p(8) + p(9), 330 = p(15),
and no pentagonal number below 330 is a sum of four consecutive pentagonal numbers
p(N) + p(N+1) + p(N+2) + p(N+3) with N >= 1; i.e. pp(4) = 330. The values for other n, the
non-existence of pp(3) and the large example pp(926) are NOT formalized.

Source: https://mathoverflow.net/questions/227716
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_227716

/-- The `n`-th pentagonal number `n (3n - 1) / 2`. -/
def pent (n : ℕ) : ℕ := n * (3 * n - 1) / 2

theorem main :
    pent 6 + pent 7 + pent 8 + pent 9 = 330 ∧ pent 15 = 330 ∧
    ∀ N m : ℕ, 1 ≤ N → 1 ≤ m →
      pent m = pent N + pent (N + 1) + pent (N + 2) + pent (N + 3) → 330 ≤ pent m := by
  sorry

end OMA.S_mo_227716
