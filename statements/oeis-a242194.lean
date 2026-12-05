import Mathlib

/-!
# OEIS A242194: primitive prime divisors of Euler numbers E_{2n}

Source: https://oeis.org/A242194
Credit: @max-otc

Claim: a(n) is prime for every n > 1, where a(n) is the least prime divisor of E_{2n}
that divides no E_{2k} with k < n, or 1 if there is none.
Conventions: offset 1. The sequence e k stands for E_{2k}. It is pinned down by
e 0 = 1 and sum_{k=0}^{n} C(2n,2k) e k = 0 for n ≥ 1 (the secant number recurrence,
which gives 1, -1, 5, -61, 1385, ...). The conjecture is stated for every such e.
The divisibility test uses natAbs, and k ranges over 0 ≤ k < n.
-/

namespace OMA.S_oeis_a242194

open Classical in
/-- A242194 for a given sequence `e` with `e k = E_{2k}`: the least prime dividing `e n`
and no `e k` with `k < n`, or 1 if no such prime exists. -/
noncomputable def a (e : ℕ → ℤ) (n : ℕ) : ℕ :=
  if h : ∃ p : ℕ, p.Prime ∧ p ∣ (e n).natAbs ∧ ∀ k < n, ¬ p ∣ (e k).natAbs then Nat.find h else 1

theorem main : ∀ e : ℕ → ℤ, e 0 = 1 →
    (∀ n : ℕ, 1 ≤ n → ∑ k ∈ Finset.range (n + 1), (Nat.choose (2 * n) (2 * k) : ℤ) * e k = 0) →
    ∀ n : ℕ, 2 ≤ n → Nat.Prime (a e n) := by
  sorry

end OMA.S_oeis_a242194
