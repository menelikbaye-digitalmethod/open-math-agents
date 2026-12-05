import Mathlib
/-! # Integrability conditions for differential equations on J∞
https://mathoverflow.net/questions/270246

Test local sufficiency at the zero jet on the scalar jet bundle over a line, for the matrix group of positive scalars. There is only one horizontal direction, hence no curvature equations. Cylinders form a neighborhood basis. The total derivative equation is tested along prolonged smooth sections (a necessary condition even without a finite-order restriction on the unknown). -/
namespace OMA.S_mo_270246
open scoped ContDiff
abbrev Jet := ℕ → ℝ
noncomputable def jet (u : ℝ → ℝ) (x : ℝ) : Jet := fun i => iteratedDeriv i u x
def inside (N : ℕ) (r x : ℝ) (j : Jet) := |x| < r ∧ ∀ i < N, |j i| < r
theorem main : ∀ (k : ℕ) (U : (Fin (k+1) → ℝ) → ℝ), ContDiff ℝ ∞ U →
  ∃ (N : ℕ) (r : ℝ), 0 < r ∧ ∃ Φ : ℝ → Jet → ℝ,
    (∀ x j, inside N r x j → 0 < Φ x j) ∧
    ∀ (u : ℝ → ℝ), ContDiff ℝ ∞ u → ∀ x, inside N r x (jet u x) →
      HasDerivAt (fun t => Φ t (jet u t)) (U (fun i => jet u x i.val) * Φ x (jet u x)) x := by sorry
end OMA.S_mo_270246
