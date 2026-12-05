import Mathlib
/-! # Do we have classical Riemann-Hilbert correspondence for infinite dimensional flat vector bundles?
https://mathoverflow.net/questions/261702

Test the local-existence assertion on the trivial polynomial bundle over the real line with polynomial fiber. The connection equation in every scalar evaluation is imposed; this is a necessary condition for a horizontal polynomial-valued section.
-/
namespace OMA.S_mo_261702
open Set Polynomial

theorem main : ∀ (v : ℝ[X]), ∃ (r : ℝ) (p : ℝ → ℝ[X]), 0 < r ∧ p 0 = v ∧
    ∀ t ∈ Ioo (-r) r, ∀ x : ℝ, HasDerivAt (fun s => (p s).eval x) (x * (p t).eval x) t := by sorry
end OMA.S_mo_261702
