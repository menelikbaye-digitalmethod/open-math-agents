import Mathlib
/-! # Schrodinger operator with matrix potential
https://mathoverflow.net/questions/361517

Obstruction to extending (1) as a metric under the stated a.e. hypothesis.
-/
namespace OMA.S_mo_361517
open MeasureTheory
abbrev X (d : ℕ) := Fin d → ℝ
abbrev MatField (d n : ℕ) := X d → Matrix (Fin n) (Fin n) ℝ
noncomputable def pathDist {d : ℕ} (M : MatField d d) (x y : X d) : ℝ :=
 sInf {r | ∃ g : ℝ → X d, AbsolutelyContinuousOnInterval g 0 1 ∧ g 0 = x ∧ g 1 = y ∧ r = ∫ t in (0 : ℝ)..1, Real.sqrt ((deriv g t) ⬝ᵥ ((M (g t)).mulVec (deriv g t)))}
theorem main : ¬ ∃ D : (d n : ℕ) → MatField d n → X d → X d → ℝ,
 (∀ d n, 0 < d → 0 < n → ∀ (M : MatField d n), (∀ᵐ z ∂volume, (M z).PosDef) → ∀ x y, x ≠ y → 0 < D d n M x y) ∧
 (∀ d, 0 < d → ∀ (M : MatField d d), (∀ᵐ z ∂volume, (M z).PosDef) → ∀ x y, D d d M x y = pathDist M x y) := by sorry
end OMA.S_mo_361517
