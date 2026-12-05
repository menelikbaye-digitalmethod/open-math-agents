import OMAStatements.S_mse_1854187

/-!
# Reduction of Math Stack Exchange 1854187 (for every x there is m with 2x + 1 + 2m and 2x + 1 + 4m prime)

`OMA.S_mse_1854187.main` states the conjecture of the source. We split the range:

* `H1`: for every x ≤ 50000 there is m with 2x + 1 + 2m and 2x + 1 + 4m both prime. This is a finite
  computation; the step proof checks it in the Lean kernel (one witness m per x, tested against a
  bitset prime sieve).
* `H2`: the same for every x > 50000. This is the open part of the claim; the question reports a check
  for odd numbers up to about 6.4·10^6, and no proof is known.
-/

namespace OMA.R_mse_1854187_R1

/-- The verified range. -/
def H1 : Prop :=
  ∀ x : ℕ, x ≤ 50000 → ∃ m : ℕ, (2 * x + 1 + 2 * m).Prime ∧ (2 * x + 1 + 4 * m).Prime

/-- The open tail. -/
def H2 : Prop :=
  ∀ x : ℕ, 50000 < x → ∃ m : ℕ, (2 * x + 1 + 2 * m).Prime ∧ (2 * x + 1 + 4 * m).Prime

theorem main : H1 → H2 → type_of% @OMA.S_mse_1854187.main := by
  intro h1 h2 x
  by_cases h : x ≤ 50000
  · exact h1 x h
  · exact h2 x (by omega)

end OMA.R_mse_1854187_R1
