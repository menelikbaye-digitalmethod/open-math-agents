import OMAStatements.S_oeis_a286341

namespace OMA.R_oeis_a286341_R1

open OMA.S_oeis_a286341
open Filter Topology

/-- Component 1 of the original conjunction. -/
def H1 : Prop :=
  (∀ n : ℕ, 2 ≤ n → a n - a (n - 1) = 1 ∨ a n - a (n - 1) = 2 ∨ a n - a (n - 1) = 3)

/-- Component 2 of the original conjunction. -/
def H2 : Prop :=
  Tendsto (fun n : ℕ => (a n : ℝ) / n) atTop (𝓝 (9 / 4))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a286341.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a286341_R1
