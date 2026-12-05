import Mathlib

/-!
# Consecutive p-th power residues modulo q

Source: https://mathoverflow.net/questions/273002
Credit: @jarrettbranch

The question: *Let p > 2 be a prime. Do there exist arbitrarily large primes q ≡ 1 (mod p) for which
the simultaneous congruences a^{(q-1)/p} ≡ (a+1)^{(q-1)/p} ≡ 1 (mod q) have no solutions a ∈ ℤ?*

Conventions:
* The congruences say that `a` and `a+1` are both non-zero `p`-th power residues mod `q`.
* `main` states the negative answer (as suggested by character-sum estimates): for each odd prime
  `p`, every sufficiently large prime `q ≡ 1 (mod p)` admits a solution.
-/

namespace OMA.S_mo_273002

/-- The question of mo-273002, in the negative. -/
theorem main : ∀ p : ℕ, p.Prime → 2 < p → ∃ Q : ℕ, ∀ q : ℕ, q.Prime → Q < q → q % p = 1 →
    ∃ a : ZMod q, a ^ ((q - 1) / p) = 1 ∧ (a + 1) ^ ((q - 1) / p) = 1 := by
  sorry

end OMA.S_mo_273002
