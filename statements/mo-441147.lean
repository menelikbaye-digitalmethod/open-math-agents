import Mathlib
/-! # A variational problem
https://mathoverflow.net/questions/441147

The claimed implication for the defining action of the general linear group;
`h` gives the pointwise inverse. -/
namespace OMA.S_mo_441147
open scoped ContDiff
abbrev M (n : ℕ) := Matrix (Fin n) (Fin n) ℝ
abbrev V (n : ℕ) := Fin n → ℝ
noncomputable def dt {n} (g : ℝ → ℝ → M n) (s t : ℝ) : M n := fun i j => deriv (fun u => g s u i j) t
noncomputable def ds {n} (g : ℝ → ℝ → M n) (s t : ℝ) : M n := fun i j => deriv (fun u => g u t i j) s
theorem main : ∀ (n : ℕ), 0 < n → ∀ (g h : ℝ → ℝ → M n) (y : ℝ → ℝ → V n) (a : V n),
 (∀ i j, ContDiff ℝ ∞ (fun p : ℝ × ℝ => g p.1 p.2 i j)) →
 (∀ i, ContDiff ℝ ∞ (fun p : ℝ × ℝ => y p.1 p.2 i)) →
 (∀ s t, g s t * h s t = 1 ∧ h s t * g s t = 1) →
 (∀ s, g s 0 = g 0 0 ∧ y s 0 = y 0 0) →
 (∀ s t, 0 ≤ t → ∀ i, deriv (fun u => y s u i) t = ((dt g s t * h s t).mulVec a) i) →
 ∀ t, 0 ≤ t → ∀ i, deriv (fun u => y u t i) 0 = ((ds g 0 t * h 0 t).mulVec a) i := by sorry
end OMA.S_mo_441147
