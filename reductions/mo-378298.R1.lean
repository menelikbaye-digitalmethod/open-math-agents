import OMAStatements.S_mo_378298

/-!
# Reduction of MathOverflow 378298 (every odd prime p has a prime q > p with (p + q)/2 prime)

`OMA.S_mo_378298.main` states the conjecture of the source. We split the range:

* `H1`: every odd prime p ≤ 36000 has a prime q > p with (p + q)/2 prime. This is a
  finite computation; the step proof checks it in the Lean kernel (one witness per prime, tested against a
  bitset prime sieve).
* `H2`: the same for every prime p > 36000. This is the open part: it is the existence claim the
  question presupposes (a three-term arithmetic progression of primes starting at p), and no proof is known.
-/

namespace OMA.R_mo_378298_R1

/-- The verified range. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → p ≠ 2 → p ≤ 36000 → ∃ q : ℕ, q.Prime ∧ p < q ∧ ((p + q) / 2).Prime

/-- The open tail. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 36000 < p → ∃ q : ℕ, q.Prime ∧ p < q ∧ ((p + q) / 2).Prime

theorem main : H1 → H2 → type_of% @OMA.S_mo_378298.main := by
  intro h1 h2 p hp hp2
  by_cases h : p ≤ 36000
  · exact h1 p hp hp2 h
  · exact h2 p hp (by omega)

end OMA.R_mo_378298_R1
