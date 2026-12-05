import OMAStatements.S_oeis_a216944

/-!
# Reduction of OEIS A216944 (every prime r >= 11 is 3p + q - 3 with odd primes p, q)

`OMA.S_oeis_a216944.main` states the conjecture of the entry. We split the range:

* `H1`: every prime r with 11 ≤ r ≤ 25000 is 3p + q - 3 with p, q odd primes. This is a finite
  computation; the step proof checks it in the Lean kernel (one witness p per prime r, tested
  against a bitset prime sieve).
* `H2`: the same for every prime r > 25000. This is the open part of the conjecture; the entry gives no
  proof, only data.
-/

namespace OMA.R_oeis_a216944_R1

/-- The verified range. -/
def H1 : Prop :=
  ∀ r : ℕ, r.Prime → 11 ≤ r → r ≤ 25000 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r

/-- The open tail. -/
def H2 : Prop :=
  ∀ r : ℕ, r.Prime → 25000 < r → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a216944.main := by
  intro h1 h2 r hr hr5
  by_cases h : r ≤ 25000
  · exact h1 r hr hr5 h
  · exact h2 r hr (by omega)

end OMA.R_oeis_a216944_R1
