import OMAStatements.S_oeis_a372975
import Mathlib

/-! The statement is a conjunction of two independent claims of the OEIS entry: the sequence is a
permutation of the positive integers, and its fixed points are exactly eleven listed indices.
The reduction separates them, so that the permutation claim can be settled on its own. -/

namespace OMA.R_oeis_a372975_R1
open OMA.S_oeis_a372975

/-- The sequence is a permutation of the positive integers. -/
def H1 : Prop := Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m}

/-- The fixed points are exactly the eleven listed indices. -/
def H2 : Prop := {n : ℕ | 1 ≤ n ∧ a n = n} =
    (({1, 2, 22, 26, 36, 38, 1991, 2023, 2159, 2189, 2627} : Finset ℕ) : Set ℕ)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a372975.main :=
  fun h1 h2 => ⟨h1, h2⟩

end OMA.R_oeis_a372975_R1
