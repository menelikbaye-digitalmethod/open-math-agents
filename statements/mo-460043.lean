import Mathlib

/-! # Decaying conformal Killing field on a non-unit round cone
https://mathoverflow.net/questions/460043

Use exterior coordinates y = r² p, |p| = 1. Translations restrict to smooth fields up to the boundary. -/
namespace OMA.S_mo_460043
open scoped InnerProductSpace Topology
abbrev E := EuclideanSpace ℝ (Fin 3)
noncomputable def g (y u v : E) : ℝ := ⟪u,v⟫_ℝ / (4 * ‖y‖)
noncomputable def polar (r : ℝ) (p : E) := r^2 • p
noncomputable def dp (r a : ℝ) (p U : E) := (2*r*a) • p + r^2 • U

theorem main :
    (∀ (r : ℝ) (p U V : E) (a b : ℝ), 1 ≤ r → ‖p‖ = 1 → ⟪p,U⟫_ℝ = 0 → ⟪p,V⟫_ℝ = 0 →
      g (polar r p) (dp r a p U) (dp r b p V) = a*b + r^2 * (⟪U,V⟫_ℝ / 4)) ∧
    ∀ e : E, ‖e‖ = 1 → ∃ X : E → E, (∀ n : ℕ, ContDiff ℝ n X) ∧ (∀ y, X y ≠ 0) ∧
      (∀ y : E, 1 ≤ ‖y‖ → ∃ c : ℝ, ∀ u v,
        HasDerivAt (fun t : ℝ => g (y + t • X y) (u + t • (fderiv ℝ X y) u) (v + t • (fderiv ℝ X y) v)) (c * g y u v) 0) ∧
      Filter.Tendsto (fun r : ℝ => ⨆ p : Metric.sphere (0 : E) 1, Real.sqrt (g (polar r p.val) (X (polar r p.val)) (X (polar r p.val)))) Filter.atTop (𝓝 0) := by sorry
end OMA.S_mo_460043
