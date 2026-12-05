import OMAStatements.S_oeis_a246600

namespace OMA.R_oeis_a246600_R1

open OMA.S_oeis_a246600
open Filter Topology

/-- Component 1 of the original conjunction. -/
def H1 : Prop :=
  Summable (fun k : ℕ => weight (k+1))

/-- Component 2 of the original conjunction. -/
def H2 : Prop :=
  Tendsto (fun N : ℕ => (∑ k ∈ Finset.range N, (term (k+1) : ℝ)) / N) atTop (𝓝 (1 + ∑' k : ℕ, weight (k+1)))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a246600.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a246600_R1
