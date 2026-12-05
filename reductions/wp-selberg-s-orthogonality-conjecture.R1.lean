import OMAStatements.S_wp_selberg_s_orthogonality_conjecture

namespace OMA.R_wp_selberg_s_orthogonality_conjecture_R1

open OMA.S_wp_selberg_s_orthogonality_conjecture
open scoped BigOperators Topology

/-- Component 1 of the original conjunction. -/
def H1 : Prop :=
  (∀ F : SelbergSeries, ∃ (m : ℤ) (C : ℝ), (Primitive F → m = 1) ∧ ∀ x : ℕ, 2 ≤ x → ‖primeCorrelation F F x - (m : ℂ) * (Real.log (Real.log x) : ℂ)‖ ≤ C)

/-- Component 2 of the original conjunction. -/
def H2 : Prop :=
  (∀ F G : SelbergSeries, Primitive F → Primitive G → ¬ sameSeries F.value G.value → ∃ C : ℝ, ∀ x : ℕ, 2 ≤ x → ‖primeCorrelation F G x‖ ≤ C)

theorem main : H1 → H2 → type_of% @OMA.S_wp_selberg_s_orthogonality_conjecture.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_wp_selberg_s_orthogonality_conjecture_R1
