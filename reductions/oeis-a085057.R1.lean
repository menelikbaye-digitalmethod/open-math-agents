import OMAStatements.S_oeis_a085057

namespace OMA.R_oeis_a085057_R1

open OMA.S_oeis_a085057

/-- The squarefree part of `(2n)!` is an attained value for every positive `n`. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → sqfreePart (2 * n).factorial ∈ {m : ℕ | IsValue n m}

/-- Every attained value is bounded below by the squarefree part of `(2n)!`. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ m ∈ {m : ℕ | IsValue n m}, sqfreePart (2 * n).factorial ≤ m

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a085057.main := by
  intro h1 h2 n hn
  exact ⟨h1 n hn, fun m hm => h2 n hn m hm⟩

end OMA.R_oeis_a085057_R1
