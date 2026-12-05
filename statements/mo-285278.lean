import Mathlib
/-! # Stochastic Approximation Algorithms Converging to Local Equilibriums
Source: https://mathoverflow.net/questions/285278
The proposed convergence under the stated assumptions, even in dimension one
with identically zero martingale-difference noise (on a one-point probability
space). We include the multiple-equilibria assumption explicitly. A disproof
of this deterministic special case also disproves the stochastic claim;
additional hypotheses would be necessary.
-/
namespace OMA.S_mo_285278
open Filter
 theorem main :
    ∀ (h : ℝ → ℝ) (α θ : ℕ → ℝ),
    (∃ K, LipschitzWith K h) →
    (∃ a b : ℝ, a ≠ b ∧ h a = 0 ∧ h b = 0) →
    (∀ n, 0 < α n) →
    Tendsto (fun n => ∑ k ∈ Finset.range n, α k) atTop atTop →
    Summable (fun n => (α n)^2) →
    (∀ n, θ (n+1) = θ n + α n * h (θ n)) →
    ∃ z, h z = 0 ∧ Tendsto θ atTop (nhds z) := by sorry
end OMA.S_mo_285278
