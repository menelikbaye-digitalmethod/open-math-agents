import OMAStatements.S_oeis_a059100

namespace OMA.R_oeis_a059100_R1

open OMA.S_oeis_a059100

/-- The proposed maximal partial denominator occurs for every `n ≥ 2`. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n →
    ((n : ℝ) ^ 2 + 2) ∈ {b : ℝ | ∃ i, (GenContFract.of (s n)).partDens.get? i = some b}

/-- Every partial denominator is bounded by the proposed maximum for every `n ≥ 2`. -/
def H2 : Prop :=
  ∀ n : ℕ, 2 ≤ n →
    ∀ b ∈ {b : ℝ | ∃ i, (GenContFract.of (s n)).partDens.get? i = some b},
      b ≤ (n : ℝ) ^ 2 + 2

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a059100.main := by
  intro h1 h2 n hn
  exact ⟨h1 n hn, fun m hm => h2 n hn m hm⟩

end OMA.R_oeis_a059100_R1
