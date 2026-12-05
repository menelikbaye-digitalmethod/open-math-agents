import Mathlib

/-!
# A141822: Maximum term in the continued fraction of A141821(n)/n.

Source: https://oeis.org/A141822
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A141822 (T. D. Noe, Jul 08 2008), Zaremba conjecture as
quoted in the comment: Zaremba conjectured that a(n)<=5, a bound that is attained for n in
A195901.

Conventions:
* The sequence has offset 2 (data 2, 2, 3, 2, 5, 2, 2, 3, 3, 2, 2, 2, ...).
* For 0 < k < n the continued fraction [0; c_1, ..., c_m] of k/n is produced by the Euclidean
  algorithm: c_1 = n / k and the remaining terms are those of (n mod k)/k. The helper `cfMax k n`
  is the maximum of the c_i (with cfMax 0 n = 0), defined by this recursion.
* a(n) is the minimum of cfMax k n over k < n coprime to n, so a(n) <= 5 says that some such k
  (with k > 0) has cfMax k n <= 5. The range is n >= 2 (the offset). Only the first part of the
  sentence (the bound) is formalized.
-/

namespace OMA.S_oeis_a141822

/-- The largest partial quotient in the continued fraction of k/n (computed by the Euclidean
algorithm); 0 for k = 0. -/
def cfMax (k n : ℕ) : ℕ :=
  match k with
  | 0 => 0
  | k + 1 => max (n / (k + 1)) (cfMax (n % (k + 1)) (k + 1))
termination_by k
decreasing_by exact Nat.mod_lt _ (Nat.succ_pos _)

/-- The conjecture recorded in A141822. -/
theorem main : ∀ n : ℕ, 2 ≤ n → ∃ k : ℕ, 0 < k ∧ k < n ∧ Nat.Coprime k n ∧ cfMax k n ≤ 5 := by
  sorry

end OMA.S_oeis_a141822
