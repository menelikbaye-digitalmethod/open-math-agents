import Mathlib

/-!
# A316348 terms lie in A121707

Source: https://oeis.org/A316348

Credit: @max-otc

Claim: every term a(n) of A316348 (n ≥ 2) belongs to A121707, i.e. a(n) > 1 and a(n)^3 divides Sum_{k=1..a(n)-1} k^a(n).
Conventions: a is defined for n ≥ 2 (OEIS offset 2) as the least k > 1 with gcd(k, m^k - m) = 1 for all 2 ≤ m ≤ n, via sInf. Here m^k - m in ℕ is non-truncating since k ≥ 1.
-/

namespace OMA.S_oeis_a316348

/-- A316348: the smallest k > 1 such that gcd(k, m^k - m) = 1 for all m = 2..n. -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {k : ℕ | 1 < k ∧ ∀ m : ℕ, 2 ≤ m → m ≤ n → Nat.gcd k (m ^ k - m) = 1}

/-- Membership in A121707: N > 1 and N^3 divides Sum_{k=1..N-1} k^N. -/
def InA121707 (N : ℕ) : Prop :=
  1 < N ∧ N ^ 3 ∣ ∑ k ∈ Finset.Ico 1 N, k ^ N

theorem main : ∀ n : ℕ, 2 ≤ n → InA121707 (a n) := by
  sorry

end OMA.S_oeis_a316348
