import Mathlib

/-!
# A Sophie Germain prime

The question asks for provable alternatives to the conjecture that there are infinitely many Sophie
Germain primes, primes `p` with `2p + 1` prime. Formalized here: an instance of the definition:
`11` is a Sophie Germain prime, since `11` and `2·11 + 1 = 23` are both prime.

Source: https://mathoverflow.net/questions/503619
-/

namespace OMA.S_mo_503619

theorem main : (11 : ℕ).Prime ∧ (2 * 11 + 1 : ℕ).Prime := by
  sorry

end OMA.S_mo_503619
