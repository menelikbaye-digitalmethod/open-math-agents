import OMAStatements.S_opg_covering_designs

namespace OMA.R_opg_covering_designs_R1

open OMA.S_opg_covering_designs
open Filter
open scoped Topology

/-- Component 1 of the original conjunction. -/
def H1 : Prop :=
  (∀ k t : ℕ, 1 ≤ t → t ≤ k → Tendsto (fun v : ℕ => coveringDensity v k t) atTop (𝓝 1))

/-- Component 2 of the original conjunction. -/
def H2 : Prop :=
  (∀ k t : ℕ, 1 ≤ t → t < k → ∃ (C : ℝ) (N : ℕ), 0 < C ∧ max k 2 ≤ N ∧ ∀ v : ℕ, N ≤ v → coveringDensity v k t ≤ 1 + C * Real.rpow (Real.log (v : ℝ)) (-(1 / ((k.choose t : ℝ) - 1))))

theorem main : H1 → H2 → type_of% @OMA.S_opg_covering_designs.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_opg_covering_designs_R1
