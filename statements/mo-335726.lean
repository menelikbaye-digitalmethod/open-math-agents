import Mathlib

/-!
For a law supported on the nonnegative axis, F(r) is its small-ball mass at zero. The requested strict local power comparison corresponds to the upper local dimension, with the critical endpoint requiring further information. The statement below uses the finite local dimension case and resolves both possible endpoints.
Source: https://mathoverflow.net/questions/335726
-/
namespace OMA.S_mo_335726
noncomputable section
open Real Filter
open scoped Topology
def thick (F : ℝ → ℝ) (q : ℝ) : Prop := ∀ᶠ x in 𝓝[>] (0:ℝ), x^q < F x
def exponent (F : ℝ → ℝ) (x : ℝ) := log (F x) / log x

theorem main : (∀ (F : ℝ → ℝ) (q : ℝ), (∀ᶠ x in 𝓝[>] (0:ℝ), 0 < F x) →
    (thick F q ↔ ∀ᶠ x in 𝓝[>] (0:ℝ), exponent F x < q)) ∧
  (∀ (F : ℝ → ℝ) (d q : ℝ), (∀ᶠ x in 𝓝[>] (0:ℝ), 0 < F x) →
    Tendsto (exponent F) (𝓝[>] (0:ℝ)) (𝓝 d) → q ≠ d → (thick F q ↔ d < q)) ∧
  (∀ d : ℝ, ¬thick (fun x => x^d) d ∧ thick (fun x => 2*x^d) d) := by
  sorry

end
end OMA.S_mo_335726
