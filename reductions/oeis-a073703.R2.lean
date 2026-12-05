import OMAStatements.S_oeis_a073703

/-!
# Reduction of OEIS A073703 (for every prime q there is a prime p with p + 2q prime)

`OMA.S_oeis_a073703.main` states the conjecture of the source. We split the range:

* `H1`: for every prime q ≤ 30000 there is a prime p with p + 2q prime. This is a
  finite computation; the step proof checks it in the Lean kernel (one witness per prime, tested against a
  bitset prime sieve).
* `H2`: the same for every prime q > 30000. This is the open part (the entry notes that it follows from
  Polignac's conjecture); no proof is known.
-/

namespace OMA.R_oeis_a073703_R2

/-- The verified range. -/
def H1 : Prop :=
  ∀ q : ℕ, q.Prime → q ≤ 30000 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime

/-- The open tail. -/
def H2 : Prop :=
  ∀ q : ℕ, q.Prime → 30000 < q → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a073703.main := by
  intro h1 h2 q hq
  by_cases h : q ≤ 30000
  · exact h1 q hq h
  · exact h2 q hq (by omega)

end OMA.R_oeis_a073703_R2
