import OMAStatements.S_oeis_a004000
import Mathlib

/-! # Reduction oeis-a004000.R1 - RATS: meet the 1-trajectory or bounded orbit

The RATS conjecture says the orbit of every `m ≥ 1` either meets the orbit of
`1` or is eventually periodic. Split:

* `H1` : the orbit of `m` either meets the orbit of `1` or is bounded. This is
  the open core of the conjecture (an eventually periodic orbit is bounded, so
  `H1` follows from the conjecture).
* `H2` : a bounded orbit under the deterministic map `rats` is eventually
  periodic. Provable by the pigeonhole principle: a bounded orbit takes only
  finitely many values, so two iterates coincide. -/

namespace OMA.R_oeis_a004000_R1

/-- The orbit of `m` either meets the orbit of `1` or is bounded. -/
def H1 : Prop :=
  ∀ m : ℕ, 1 ≤ m →
    (∃ i j : ℕ, (OMA.S_oeis_a004000.rats)^[i] m = (OMA.S_oeis_a004000.rats)^[j] 1) ∨
      (∃ B : ℕ, ∀ i : ℕ, (OMA.S_oeis_a004000.rats)^[i] m ≤ B)

/-- A bounded orbit under `rats` is eventually periodic. -/
def H2 : Prop :=
  ∀ m : ℕ, 1 ≤ m → (∃ B : ℕ, ∀ i : ℕ, (OMA.S_oeis_a004000.rats)^[i] m ≤ B) →
    ∃ i p : ℕ, 0 < p ∧ (OMA.S_oeis_a004000.rats)^[i + p] m = (OMA.S_oeis_a004000.rats)^[i] m

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a004000.main := by
  intro h1 h2 m hm
  rcases h1 m hm with h | hB
  · exact Or.inl h
  · exact Or.inr (h2 m hm hB)

end OMA.R_oeis_a004000_R1
