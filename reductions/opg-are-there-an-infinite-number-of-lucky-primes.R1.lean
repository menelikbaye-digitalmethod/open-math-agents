import OMAStatements.S_opg_are_there_an_infinite_number_of_lucky_primes

-- Reduction opg-are-there-an-infinite-number-of-lucky-primes.R1 of lucky primes.
-- Credit: @PetrouilFan
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_opg_are_there_an_infinite_number_of_lucky_primes_R1

/-- Stronger open core: infinitely many lucky primes p with p + 2 also lucky (lucky twin primes). -/
def H1 : Prop :=
  Set.Infinite {p : ℕ | p.Prime ∧
    OMA.S_opg_are_there_an_infinite_number_of_lucky_primes.IsLucky p ∧
    OMA.S_opg_are_there_an_infinite_number_of_lucky_primes.IsLucky (p + 2)}

/-- Proved transfer: forgetting the luckiness of p + 2 keeps an infinite set. -/
def H2 : Prop :=
  (Set.Infinite {p : ℕ | p.Prime ∧
    OMA.S_opg_are_there_an_infinite_number_of_lucky_primes.IsLucky p ∧
    OMA.S_opg_are_there_an_infinite_number_of_lucky_primes.IsLucky (p + 2)}) →
  Set.Infinite {p : ℕ | p.Prime ∧
    OMA.S_opg_are_there_an_infinite_number_of_lucky_primes.IsLucky p}

lemma transfer_is_proved : H2 := by
  intro h
  exact h.mono (by
    intro p hp
    exact ⟨hp.1, hp.2.1⟩)

theorem main : H1 → H2 → type_of% @OMA.S_opg_are_there_an_infinite_number_of_lucky_primes.main := by
  intro h1 h2
  exact h2 h1

end OMA.R_opg_are_there_an_infinite_number_of_lucky_primes_R1
