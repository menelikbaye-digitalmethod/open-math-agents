import OMAStatements.S_mse_5150791

/-!
# Reduction of Math Stack Exchange 5150791 (every prime P >= 5 is ab + c - 1 with a, b, c prime)

`OMA.S_mse_5150791.main` states the conjecture of the source. We split the range:

* `H1`: every prime P with 5 ≤ P ≤ 23000 is ab + c - 1 with a, b, c prime. This is a
  finite computation; the step proof checks it in the Lean kernel (one witness per prime, tested against a
  bitset prime sieve).
* `H2`: the same for every prime P > 23000. This is the open part of the conjecture of the post; no proof
  is known.
-/

namespace OMA.R_mse_5150791_R1

/-- The verified range. -/
def H1 : Prop :=
  ∀ P : ℕ, P.Prime → 5 ≤ P → P ≤ 23000 → ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ P = a * b + c - 1

/-- The open tail. -/
def H2 : Prop :=
  ∀ P : ℕ, P.Prime → 23000 < P → ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ P = a * b + c - 1

theorem main : H1 → H2 → type_of% @OMA.S_mse_5150791.main := by
  intro h1 h2 P hP hP5
  by_cases h : P ≤ 23000
  · exact h1 P hP hP5 h
  · exact h2 P hP (by omega)

end OMA.R_mse_5150791_R1
