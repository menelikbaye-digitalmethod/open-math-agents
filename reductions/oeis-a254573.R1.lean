import OMAStatements.S_oeis_a254573

namespace OMA.R_oeis_a254573_R1

open OMA.S_oeis_a254573

def H1 : Prop := ∀ n : ℕ,
    0 < a n ∧ (a n = 1 → n ∈ ({0, 1, 4, 6, 10, 11, 23} : Finset ℕ))

def H2 : Prop := ∀ n : ℕ,
    n ∈ ({0, 1, 4, 6, 10, 11, 23} : Finset ℕ) → a n = 1

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a254573.main := by
  intro h1 h2
  constructor
  · intro n
    exact (h1 n).1
  · intro n
    constructor
    · intro h
      exact (h1 n).2 h
    · intro hn
      exact h2 n hn

end OMA.R_oeis_a254573_R1
