import OMAStatements.S_oeis_a215642

/-!
# Reduction of OEIS A215642 (every prime p > 34613 has D > 0 with p + D, p - D, p + 2D, p - 2D prime)

`OMA.S_oeis_a215642.main` states the conjecture of the source. We split the range:

* `H1`: every prime p with 34613 < p ≤ 56000 has some D > 0 with 2D < p and p + D, p - D, p + 2D,
  p - 2D all prime. This is a
  finite computation; the step proof checks it in the Lean kernel (one witness per prime, tested against a
  bitset prime sieve).
* `H2`: the same for every prime p > 56000. This is the open part of the conjecture that 34613 is the
  last term of the sequence; the entry gives no proof, only data.
-/

namespace OMA.R_oeis_a215642_R1

/-- The verified range. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 34613 < p → p ≤ 56000 → ∃ D : ℕ, 0 < D ∧ 2 * D < p ∧ (p + D).Prime ∧ (p - D).Prime ∧ (p + 2 * D).Prime ∧ (p - 2 * D).Prime

/-- The open tail. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 56000 < p → ∃ D : ℕ, 0 < D ∧ 2 * D < p ∧ (p + D).Prime ∧ (p - D).Prime ∧ (p + 2 * D).Prime ∧ (p - 2 * D).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a215642.main := by
  intro h1 h2 p hp hlo
  by_cases h : p ≤ 56000
  · exact h1 p hp hlo h
  · exact h2 p hp (by omega)

end OMA.R_oeis_a215642_R1
