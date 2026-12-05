import OMAStatements.S_opg_sum_of_prime_and_semiprime_conjecture

-- Reduction opg-sum-of-prime-and-semiprime-conjecture.R1 of the sum conjecture.
-- Credit: @PetrouilFan
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_opg_sum_of_prime_and_semiprime_conjecture_R1

/-- Stronger open core: every even n greater than 10 is an odd prime plus an odd semiprime with the prime not exceeding the semiprime. -/
def H1 : Prop :=
  ∀ n : ℕ, 10 < n → Even n →
    ∃ p s : ℕ, p.Prime ∧ Odd p ∧
      OMA.S_opg_sum_of_prime_and_semiprime_conjecture.IsSemiprime s ∧ Odd s ∧
      p + s = n ∧ p ≤ s

/-- Proved transfer: discard the ordering constraint on the two summands. -/
def H2 : Prop :=
  (∀ n : ℕ, 10 < n → Even n →
    ∃ p s : ℕ, p.Prime ∧ Odd p ∧
      OMA.S_opg_sum_of_prime_and_semiprime_conjecture.IsSemiprime s ∧ Odd s ∧
      p + s = n ∧ p ≤ s) →
  ∀ n : ℕ, 10 < n → Even n →
    ∃ p s : ℕ, p.Prime ∧ Odd p ∧
      OMA.S_opg_sum_of_prime_and_semiprime_conjecture.IsSemiprime s ∧ Odd s ∧
      p + s = n

lemma transfer_is_proved : H2 := by
  intro h n hn he
  rcases h n hn he with ⟨p, s, hp, hpo, hs, hso, hsum, hle⟩
  exact ⟨p, s, hp, hpo, hs, hso, hsum⟩

theorem main : H1 → H2 → type_of% @OMA.S_opg_sum_of_prime_and_semiprime_conjecture.main := by
  intro h1 h2
  exact h2 h1

end OMA.R_opg_sum_of_prime_and_semiprime_conjecture_R1
