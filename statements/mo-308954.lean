import Mathlib
/-! # Basic sequence vs uniform boundedness of projections
https://mathoverflow.net/questions/308954 -/
namespace OMA.S_mo_308954
open Filter Topology
/-- With continuous biorthogonal functionals, convergence of these partial sums on the closed span is equivalent to being a Schauder basis there (the coefficients are forced by biorthogonality). -/
theorem main : ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] (e : ℕ → X) (f : ℕ → X →L[ℝ] ℝ), (∀ i j, f i (e j) = if i = j then 1 else 0) → ((∀ x ∈ (Submodule.span ℝ (Set.range e)).topologicalClosure, Tendsto (fun N => ∑ i ∈ Finset.range N, f i x • e i) atTop (𝓝 x)) ↔ ∃ C : ℝ, ∀ N (x : X), ‖∑ i ∈ Finset.range N, f i x • e i‖ ≤ C * ‖x‖) := by sorry
end OMA.S_mo_308954
