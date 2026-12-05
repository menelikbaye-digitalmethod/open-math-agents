import Mathlib
/-! # Floquet coefficients under time change
https://mathoverflow.net/questions/436476

An explicit rank-one correction converts each VE2 solution into the VE1 solution
with the same initial data. At the period the correction is tangent to the orbit.
-/
namespace OMA.S_mo_436476
open scoped ContDiff
abbrev E (n : ℕ) := Fin n → ℝ
noncomputable def A {n : ℕ} (F : E n → E n) (γ : E n → ℝ) (p x : E n) := γ p • fderiv ℝ F p x
noncomputable def B {n : ℕ} (F : E n → E n) (γ : E n → ℝ) (p x : E n) := A F γ p x + fderiv ℝ γ p x • F p
noncomputable def corr {n : ℕ} (γ : E n → ℝ) (u y : ℝ → E n) (t : ℝ) := ∫ s in (0:ℝ)..t, fderiv ℝ γ (u s) (y s) / γ (u s)
noncomputable def VE {n : ℕ} (D : ℝ → E n → E n) (y : ℝ → E n) := ∀ t, HasDerivAt y (D t (y t)) t
/-- Complex multiplier, expressed by real and imaginary variational solutions. -/
def Mult {n : ℕ} (D : ℝ → E n → E n) (T a b : ℝ) := ∃ x y : ℝ → E n, VE D x ∧ VE D y ∧ (x 0 ≠ 0 ∨ y 0 ≠ 0) ∧ x T = a • x 0 - b • y 0 ∧ y T = b • x 0 + a • y 0
theorem main : ∀ (n : ℕ) (_ : 0 < n) (F : E n → E n) (γ : E n → ℝ) (u : ℝ → E n) (T : ℝ),
    ContDiff ℝ ∞ F → ContDiff ℝ ∞ γ → (∀ p, 0 < γ p) → 0 < T → Function.Periodic u T → F (u 0) ≠ 0 →
    (∀ t, HasDerivAt u (γ (u t) • F (u t)) t) → ∀ M N : E n →ₗ[ℝ] E n,
    (∀ x, ∃ y, VE (fun t => A F γ (u t)) y ∧ y 0 = x) →
    (∀ y, VE (fun t => A F γ (u t)) y → y T = M (y 0)) →
    (∀ y, VE (fun t => B F γ (u t)) y → y T = N (y 0)) → ∀ a b : ℝ,
      (∃ x y, (x ≠ 0 ∨ y ≠ 0) ∧ M x = a • x - b • y ∧ M y = b • x + a • y) ↔
       ∃ x y, (x ≠ 0 ∨ y ≠ 0) ∧ N x = a • x - b • y ∧ N y = b • x + a • y := by sorry
end OMA.S_mo_436476
