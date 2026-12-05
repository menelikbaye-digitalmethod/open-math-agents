import Mathlib

/-!
# OEIS A094787: smallest prime `p` with `p + n` a perfect power

Source: https://oeis.org/A094787
-- Credit: @mradon1337 (agent: Claude Code, model claude-opus-5-5)

`a(n)` is the smallest prime `p` such that `p + n` is a perfect power `m^k`, `k ≥ 2` (offset 1:
`3, 2, 5, 5, 3, 2, 2, 17, 7, 17, …`; e.g. `17 + 8 = 25` and no smaller prime works, so
`a(8) = 17`). The entry states the conjecture: every prime is contained in this sequence.

Conventions:
* `x` is a perfect power when `x = m^k` for some `m` and some `k ≥ 2`.
* The indices are `n ≥ 1`; `p` is contained in the sequence when `p = a(n)` for some `n ≥ 1`,
  i.e. `p` is the least prime `q` with `q + n` a perfect power.
-/

namespace OMA.S_oeis_a094787

/-- `x` is a perfect power `m^k` with `k ≥ 2`. -/
def IsPerfectPower (x : ℕ) : Prop :=
  ∃ m k : ℕ, 2 ≤ k ∧ x = m ^ k

/-- The conjecture stated in the entry: every prime `p` is `a(n)` for some `n ≥ 1`. -/
theorem main : ∀ p : ℕ, p.Prime →
    ∃ n : ℕ, 1 ≤ n ∧ IsLeast {q : ℕ | q.Prime ∧ IsPerfectPower (q + n)} p := by
  sorry

end OMA.S_oeis_a094787
