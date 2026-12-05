import OMAStatements.S_oeis_a254668

/-!
Reduction of oeis-a254668: the open core is positivity together with the
forward "a n = 1 implies n is one of the seven known exceptions" direction.
The finite bridge verifies that each known exception really has a n = 1.
-/
namespace OMA.R_oeis_a254668_R1

open OMA.S_oeis_a254668

/-- Open core: positivity for every n, and the forward implication of the
classification of the values with a n = 1. -/
def H1 : Prop := ∀ n : ℕ, 0 < a n ∧
  (a n = 1 → n ∈ ({0, 5, 13, 14, 20, 112, 125} : Finset ℕ))

/-- Proved finite bridge: each of the seven known exceptions has a n = 1. -/
def H2 : Prop := ∀ n : ℕ,
  n ∈ ({0, 5, 13, 14, 20, 112, 125} : Finset ℕ) → a n = 1

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a254668.main := by
  intro hcore hfinite
  constructor
  · intro n
    exact (hcore n).1
  · intro n
    constructor
    · intro hn
      exact (hcore n).2 hn
    · intro hn
      exact hfinite n hn

end OMA.R_oeis_a254668_R1
