import OMAStatements.S_mse_5008052

/-!
# Reduction of Math Stack Exchange 5008052 (every prime p is n^2 - q with q prime)

`OMA.S_mse_5008052.main` states the conjecture of the source. We split the range:

* `H1`: every prime p ≤ 30000 is n^2 - q with n an integer and q prime. This is a
  finite computation; the step proof checks it in the Lean kernel (one witness per prime, tested against a
  bitset prime sieve).
* `H2`: the same for every prime p > 30000. This is the open part of the question (a special case of the
  Bunyakovsky conjecture for x^2 - p); the asker checked all primes up to 10^6, and no proof is known.
-/

namespace OMA.R_mse_5008052_R1

/-- The verified range. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → p ≤ 30000 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q

/-- The open tail. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 30000 < p → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q

theorem main : H1 → H2 → type_of% @OMA.S_mse_5008052.main := by
  intro h1 h2 p hp
  by_cases h : p ≤ 30000
  · exact h1 p hp h
  · exact h2 p hp (by omega)

end OMA.R_mse_5008052_R1
