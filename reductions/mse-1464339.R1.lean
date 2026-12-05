import OMAStatements.S_mse_1464339

/-!
# Reduction of Math Stack Exchange 1464339 (Rassias: every prime p > 2 has a prime q with (p - 1)q - 1 prime)

`OMA.S_mse_1464339.main` states the conjecture of the source. We split the range:

* `H1`: every prime p with 2 < p ≤ 15000 has a prime q with (p - 1)q - 1 prime. This is a
  finite computation; the step proof checks it in the Lean kernel (one witness per prime, tested against a
  bitset prime sieve).
* `H2`: the same for every prime p > 15000. This is the open part of Rassias' conjecture; the asker
  checked it below 10^9, and no proof is known.
-/

namespace OMA.R_mse_1464339_R1

/-- The verified range. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 2 < p → p ≤ 15000 → ∃ q : ℕ, q.Prime ∧ ((p - 1) * q - 1).Prime

/-- The open tail. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 15000 < p → ∃ q : ℕ, q.Prime ∧ ((p - 1) * q - 1).Prime

theorem main : H1 → H2 → type_of% @OMA.S_mse_1464339.main := by
  intro h1 h2 p hp hp2
  by_cases h : p ≤ 15000
  · exact h1 p hp hp2 h
  · exact h2 p hp (by omega)

end OMA.R_mse_1464339_R1
