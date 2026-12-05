import OMAStatements.S_oeis_a338566

namespace OMA.R_oeis_a338566_R1

open OMA.S_oeis_a338566

/-- The open core: no prime outside the seven known terms has the A338566 property. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → ((p * nextPrime p) % nextPrime (nextPrime p)).Prime →
    p ∈ ({5, 11, 19, 29, 43, 47, 283} : Set ℕ)

/-- The finite check: each of the seven known terms has the A338566 property. -/
def H2 : Prop :=
  ∀ p : ℕ, p ∈ ({5, 11, 19, 29, 43, 47, 283} : Set ℕ) →
    p.Prime ∧ ((p * nextPrime p) % nextPrime (nextPrime p)).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a338566.main := by
  intro h1 h2
  ext p
  constructor
  · intro hp
    exact h1 p hp.1 hp.2
  · intro hp
    exact h2 p hp

end OMA.R_oeis_a338566_R1
