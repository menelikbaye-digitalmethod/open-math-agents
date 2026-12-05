import OMAStatements.S_mse_4571438

/-!
# Reduction of Math Stack Exchange 4571438 (Coman: every prime q > 7 is 3(p1 - 1) + p2 with odd primes)

`OMA.S_mse_4571438.main` states the conjecture of the source. We split the range:

* `H1`: every prime q ≤ 30000 other than 2, 3, 5, 7 is 3(p₁ - 1) + p₂ with p₁, p₂ odd primes. This is a
  finite computation; the step proof checks it in the Lean kernel (one witness per prime, tested against a
  bitset prime sieve).
* `H2`: the same for every prime q > 30000. This is the open part of the conjecture of the post (Coman);
  no proof is known.
-/

namespace OMA.R_mse_4571438_R1

/-- The verified range. -/
def H1 : Prop :=
  ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 3 → q ≠ 5 → q ≠ 7 → q ≤ 30000 → ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₁ ≠ 2 ∧ p₂.Prime ∧ p₂ ≠ 2 ∧ q = 3 * (p₁ - 1) + p₂

/-- The open tail. -/
def H2 : Prop :=
  ∀ q : ℕ, q.Prime → 30000 < q → ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₁ ≠ 2 ∧ p₂.Prime ∧ p₂ ≠ 2 ∧ q = 3 * (p₁ - 1) + p₂

theorem main : H1 → H2 → type_of% @OMA.S_mse_4571438.main := by
  intro h1 h2 q hq hq2 hq3 hq5 hq7
  by_cases h : q ≤ 30000
  · exact h1 q hq hq2 hq3 hq5 hq7 h
  · exact h2 q hq (by omega)

end OMA.R_mse_4571438_R1
