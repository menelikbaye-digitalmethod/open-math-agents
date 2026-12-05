import OMAStatements.S_oeis_a299439

namespace OMA.R_oeis_a299439_R1

open OMA.S_oeis_a299439

/-- The value `4354` is represented at the parameter `4354`. -/
def H1 : Prop := 4354 ∈ {k : ℕ | Represents k 4354}

/-- No smaller value is represented at the parameter `4354`. -/
def H2 : Prop := ∀ k ∈ {k : ℕ | Represents k 4354}, 4354 ≤ k

/-- No intermediate value strictly between `444` and `4354` is represented by itself. -/
def H3 : Prop :=
  ∀ n : ℕ, 444 < n → n < 4354 → ¬ IsLeast {k : ℕ | Represents k n} n

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a299439.main := by
  intro h1 h2 h3
  exact ⟨⟨h1, h2⟩, h3⟩

end OMA.R_oeis_a299439_R1

