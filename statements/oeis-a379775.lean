import Mathlib

/-!
# OEIS A379775: permutation of the primes

Source: https://oeis.org/A379775
Credit: @max-otc

Claim: the sequence a(1)=2, with a(n) the smallest prime factor, not yet used, of the first c in c0, 2*c0-1, 2*(2*c0-1)-1, ... that has such a factor (c0 = 2*a(n-1)-1), is a permutation of the primes.
Conventions: offset 1. The k-th candidate is c_k = 2^k*(c0-1)+1. We take the least k such that c_k has an unused prime factor, then the least such prime. The sInf is used for these minima.
Stated as: a is a bijection from {n | n ≥ 1} onto the set of primes.
-/

namespace OMA.S_oeis_a379775

/-- Next term given the set `S` of used terms and the previous term `x`:
with c0 = 2x-1, candidates c_k = 2^k*(c0-1)+1; take the least k such that c_k has a
prime factor outside `S`, then the least such prime. -/
noncomputable def next (S : Finset ℕ) (x : ℕ) : ℕ :=
  sInf {p | p.Prime ∧ p ∣ 2 ^ (sInf {k : ℕ | ∃ q, q.Prime ∧ q ∣ 2 ^ k * (2 * x - 2) + 1 ∧ q ∉ S}) * (2 * x - 2) + 1 ∧ p ∉ S}

/-- The list of the first n+1 terms. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [2]
  | n + 1 => terms n ++ [next (terms n).toFinset ((terms n).getLastD 0)]

/-- A379775 with offset 1. -/
noncomputable def a (n : ℕ) : ℕ := ((terms (n - 1)).getLastD 0)

theorem main : Set.BijOn a (Set.Ici 1) {p | p.Prime} := by
  sorry

end OMA.S_oeis_a379775
