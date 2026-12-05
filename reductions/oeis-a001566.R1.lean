import OMAStatements.S_oeis_a001566

namespace OMA.R_oeis_a001566_R1

open OMA.S_oeis_a001566

/-- Terms from index `1` onward are squarefree. -/
def H1 : Prop := ∀ n : ℕ, 1 ≤ n → ∀ d : ℕ, 1 < d → ¬ (d ^ 2 ∣ a n)

/-- Every odd-indexed term is divisible by `55`. -/
def H2 : Prop := ∀ k : ℕ, 55 ∣ a (2 * k + 1)

/-- Terms from index `2` onward are heptagonal triangular numbers. -/
def H3 : Prop := ∀ n : ℕ, 2 ≤ n → IsHeptagonalTriangular (a n)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a001566.main := by
  intro h1 h2 h3
  exact ⟨h1, h2, h3⟩

end OMA.R_oeis_a001566_R1
