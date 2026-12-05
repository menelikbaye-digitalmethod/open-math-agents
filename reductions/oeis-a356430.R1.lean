import OMAStatements.S_oeis_a356430
import Mathlib

/-! The statement is a conjunction of two independent claims of the OEIS entry: the sequence is a
permutation of the positive integers, and its only fixed points are `1`, `2` and `9`. The
reduction separates them, so that the permutation claim can be settled on its own. -/

namespace OMA.R_oeis_a356430_R1
open OMA.S_oeis_a356430

/-- The sequence is a permutation of the positive integers. -/
def H1 : Prop := Set.BijOn a {n | 1 ≤ n} {m | 1 ≤ m}

/-- The only indices `n` with `a n = n` are `1`, `2` and `9`. -/
def H2 : Prop := {n | 1 ≤ n ∧ a n = n} = ({1, 2, 9} : Set ℕ)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a356430.main :=
  fun h1 h2 => ⟨h1, h2⟩

end OMA.R_oeis_a356430_R1
