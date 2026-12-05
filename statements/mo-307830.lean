import Mathlib
/-! # Is the singular Cauchy operator bounded in Morrey spaces?
https://mathoverflow.net/questions/307830

The unrestricted boundedness assertion includes the oriented real axis Γ = ℝ, constant weight one, and the L¹ Morrey endpoint. This necessary instance is stated using symmetric principal-value truncations, on real-valued data. Disproving it disproves unrestricted boundedness, both unweighted and for arbitrary weights; it does not assert failure for interior Morrey parameters. -/
namespace OMA.S_mo_307830
open MeasureTheory Filter Set
open scoped Topology
noncomputable def trunc (f : ℝ → ℝ) (x ε : ℝ) : ℝ := ∫ t in {t : ℝ | ε < |t-x|}, f t / (t-x)
theorem main : ∃ C : ℝ, ∀ f : ℝ → ℝ, Integrable f → ∃ g : ℝ → ℝ, Integrable g ∧ (∀ᵐ x ∂volume, Tendsto (trunc f x) (𝓝[>] 0) (𝓝 (g x))) ∧ (∫ x, |g x|) ≤ C * ∫ x, |f x| := by sorry
end OMA.S_mo_307830
