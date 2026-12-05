import Mathlib

/-!
# OEIS A217671: Shevelev's Conjecture 39

Source: https://oeis.org/A217671
Credit: @max-otc

Claim: for every n ≥ 2 there is a prime p such that, for the n consecutive primes q_1 = p < q_2 < ... < q_n, each open interval (q_i/2, q_{i+1}/2) with 1 ≤ i < n contains a prime. This is the conjecture a(n) > 0 for all n ≥ 2 (offset 2).
Conventions: q_(i+1) is Nat.nth Nat.Prime (Nat.count Nat.Prime p + i), and the interval condition is written as q < 2r < q'.
Not stated here: the remark 'if a(N) = 0 then a(n) = 0 for n > N'. It is a trivial consequence of the definition, and it holds vacuously once a(n) > 0 for all n.
-/

namespace OMA.S_oeis_a217671

/-- `p` starts a run of `n` consecutive primes `q_1 = p, ..., q_n` such that for each
`i < n`, the open interval `(q_i/2, q_(i+1)/2)` contains a prime. -/
def Good (n p : ℕ) : Prop :=
  p.Prime ∧ ∀ i : ℕ, i + 1 < n → ∃ r : ℕ, r.Prime ∧
    Nat.nth Nat.Prime (Nat.count Nat.Prime p + i) < 2 * r ∧
    2 * r < Nat.nth Nat.Prime (Nat.count Nat.Prime p + i + 1)

theorem main : ∀ n : ℕ, 2 ≤ n → ∃ p : ℕ, Good n p := by
  sorry

end OMA.S_oeis_a217671
