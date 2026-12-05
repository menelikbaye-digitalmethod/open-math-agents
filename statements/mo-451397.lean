import Mathlib

/-! When is the reciprocal of an eigenfunction of the Laplacian on a domain integrable?
https://mathoverflow.net/questions/451397 -/

open MeasureTheory Set
namespace OMA.S_mo_451397

/-- Even among bounded flat Dirichlet intervals there is an obstruction at exponent one. -/
theorem main : ∃ (b lam : ℝ) (u : ℝ → ℝ), 0 < b ∧ 0 < lam ∧
    ContDiff ℝ 2 u ∧ u 0 = 0 ∧ u b = 0 ∧
    (∃ x ∈ Ioo 0 b, u x ≠ 0) ∧
    (∀ x ∈ Ioo 0 b, -deriv (deriv u) x = lam * u x) ∧
    ∀ α : ℝ, 0 < α →
      (IntegrableOn (fun x => |u x| ^ (-α)) (Ioo 0 b) volume → α < 1) := by sorry

end OMA.S_mo_451397
