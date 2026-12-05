import Mathlib

/-!
# A191677: Numbers n such that 1^(n-1)+2^(n-1)+...+n^(n-1) == 0 (mod n).

Source: https://oeis.org/A191677
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A191677 (José María Grau Ribas, Jun 10 2011), Giuga
conjecture quoted in the first comment: Related to Giuga's conjecture that the sum is -1 iff n is
prime.

Conventions:
* The sequence has offset 1 (data 1, 4, 8, 12, 16, 20, 24, 28, 32, 35, 36, 40, ...).
* The sum is Giuga's sum 1^(n-1) + 2^(n-1) + ... + (n-1)^(n-1) (over `Finset.Ico 1 n`; the
  additional term n^(n-1) of the present sequence is 0 modulo n); being -1 modulo n is stated as
  the remainder being n - 1. The conjecture is stated for all n >= 2 as an equivalence with
  primality.
-/

namespace OMA.S_oeis_a191677

/-- The conjecture recorded in A191677. -/
theorem main : ∀ n : ℕ, 2 ≤ n → ((∑ i ∈ Finset.Ico 1 n, i ^ (n - 1)) % n = n - 1 ↔ n.Prime) := by
  sorry

end OMA.S_oeis_a191677
