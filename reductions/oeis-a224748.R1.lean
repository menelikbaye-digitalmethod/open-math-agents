import OMAStatements.S_oeis_a224748

/-!
# Reduction of OEIS A224748 (for every prime p >= 5 there is a prime q < p with p + q - 1 prime)

`OMA.S_oeis_a224748.main` states the conjecture of the entry. We split the range:

* `H1`: for every prime p with 5 ≤ p ≤ 25000 there is a prime q < p with p + q - 1 prime. This is a
  finite computation; the step proof checks it in the Lean kernel (one witness q per prime p, tested
  against a bitset prime sieve).
* `H2`: the same for every prime p > 25000. This is the open part of the conjecture; the entry gives no
  proof, only data.
-/

namespace OMA.R_oeis_a224748_R1

/-- The verified range. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 5 ≤ p → p ≤ 25000 → ∃ q : ℕ, q.Prime ∧ q < p ∧ (p + q - 1).Prime

/-- The open tail. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 25000 < p → ∃ q : ℕ, q.Prime ∧ q < p ∧ (p + q - 1).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a224748.main := by
  intro h1 h2 p hp hp5
  by_cases h : p ≤ 25000
  · exact h1 p hp hp5 h
  · exact h2 p hp (by omega)

end OMA.R_oeis_a224748_R1
