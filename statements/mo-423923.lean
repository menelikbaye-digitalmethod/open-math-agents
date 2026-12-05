import Mathlib
/-! # An equality satisfied by solutions to Kolmogorov forward and backward PDEs
Source: https://mathoverflow.net/questions/423923
The displayed pointwise conservation identity, with the PDE signs as printed.
Smooth extensions impose classical regularity; all coefficient derivatives are bounded.
-/
namespace OMA.S_mo_423923
open scoped ContDiff
noncomputable def dt (w : ℝ × ℝ → ℝ) (t x : ℝ) := deriv (fun s => w (s,x)) t
noncomputable def dx (w : ℝ × ℝ → ℝ) (t x : ℝ) := deriv (fun y => w (t,y)) x
def BD (w : ℝ × ℝ → ℝ) : Prop := ∀ n : ℕ, ∃ C : ℝ, ∀ p, ‖iteratedFDeriv ℝ n w p‖ ≤ C
theorem main : ∀ (b σ u v : ℝ × ℝ → ℝ) (f g : ℝ → ℝ),
 ContDiff ℝ ∞ b → ContDiff ℝ ∞ σ → BD b → BD σ →
 (∃ ε : ℝ, 0 < ε ∧ ∀ p, ε ≤ σ p) →
 ContDiff ℝ ∞ u → ContDiff ℝ ∞ v →
 (∀ x, u (0,x) = f x) → (∀ x, v (0,x) = g x) →
 (∀ t : ℝ, 0 ≤ t → u (t,0) = 0) →
 (∀ t x : ℝ, 0 < t → 0 < x → dt u t x + dx (fun p => b p * u p) t x - dx (fun p => dx (fun q => σ q ^ 2 * u q) p.1 p.2) t x / 2 = 0) →
 (∀ t x : ℝ, 0 < t → dt v t x - b (t,x) * dx v t x - σ (t,x)^2 / 2 * dx (fun p => dx v p.1 p.2) t x = 0) →
 ∀ t x : ℝ, 0 < t → 0 < x →
 dt (fun p => u p * v p) t x + dx (fun p => b p * u p * v p) t x - dx (fun p => dx (fun q => σ q^2 * u q) p.1 p.2 * v p / 2 - σ p^2 * u p * dx v p.1 p.2 / 2) t x = 0 := by sorry
end OMA.S_mo_423923
