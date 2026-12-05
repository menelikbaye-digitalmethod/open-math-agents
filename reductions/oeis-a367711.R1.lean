import OMAStatements.S_oeis_a367711
import Mathlib

/-! The statement is a conjunction of two independent claims of the OEIS entry: the sequence is a
permutation of the integers greater than `1`, and its only fixed point is `a 9 = 9`. The
reduction separates them, so that the permutation claim can be settled on its own. -/

namespace OMA.R_oeis_a367711_R1
open OMA.S_oeis_a367711

/-- The sequence is a permutation of the integers greater than `1`. -/
def H1 : Prop := Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 2 ≤ m}

/-- The only possible fixed point is at index `9`. -/
def H2 : Prop := ∀ n : ℕ, 1 ≤ n → a n = n → n = 9

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a367711.main :=
  fun h1 h2 => ⟨h1, h2⟩

end OMA.R_oeis_a367711_R1
