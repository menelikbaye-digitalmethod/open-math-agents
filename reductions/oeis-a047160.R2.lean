import OMAStatements.S_oeis_a047160

-- Reduction oeis-a047160.R2 of A047160: For n >= 2, a(n) = smallest number m >= 0 such that n-m and n+m are both primes, or -1 if no such m exists.
-- Credit: @hafidh561
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# A047160: the verified finite range up to 10001, and the open rest

* `H1`: the target for `2 ≤ n ≤ 10001`. A finite statement, checked in the kernel from a packed
  witness table (nine bits per `n`, primality by trial division).
* `H2`: the same for every `n > 10001`. This is binary Goldbach's conjecture.
-/

namespace OMA.R_oeis_a047160_R2

/-- The finite range. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → n ≤ 10001 →
    ∃ m : ℕ, m ≤ n ∧ (n - m).Prime ∧ (n + m).Prime

/-- The open part: binary Goldbach. -/
def H2 : Prop :=
  ∀ n : ℕ, 2 ≤ n → 10001 < n →
    ∃ m : ℕ, m ≤ n ∧ (n - m).Prime ∧ (n + m).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a047160.main := by
  intro h1 h2 n hh0
  by_cases h : n ≤ 10001
  · exact h1 n hh0 h
  · exact h2 n hh0 (by omega)

end OMA.R_oeis_a047160_R2
