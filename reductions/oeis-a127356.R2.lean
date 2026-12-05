import OMAStatements.S_oeis_a127356

/-!
# Reduction of OEIS A127356 (for every prime p there is k > 0 with k^2 + p prime)

`OMA.S_oeis_a127356.main` states the conjecture of the source. We split the range:

* `H1`: for every prime p ≤ 35000 there is k > 0 with k^2 + p prime. This is a
  finite computation; the step proof checks it in the Lean kernel (one witness per prime, tested against a
  bitset prime sieve).
* `H2`: the same for every prime p > 35000. This is the open part (the entry notes that it follows from
  the Hardy-Littlewood conjecture F); no proof is known.
-/

namespace OMA.R_oeis_a127356_R2

/-- The verified range. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → p ≤ 35000 → ∃ k : ℕ, 0 < k ∧ (k ^ 2 + p).Prime

/-- The open tail. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 35000 < p → ∃ k : ℕ, 0 < k ∧ (k ^ 2 + p).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a127356.main := by
  intro h1 h2 p hp
  by_cases h : p ≤ 35000
  · exact h1 p hp h
  · exact h2 p hp (by omega)

end OMA.R_oeis_a127356_R2
