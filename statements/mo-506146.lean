import Mathlib
/-! # Rational all-pass interpolation of unitary-valued functions on the circle modulo torus–Weyl action
https://mathoverflow.net/questions/506146
-/
namespace OMA.S_mo_506146
abbrev M (m : ℕ) := Matrix (Fin m) (Fin m) ℂ
/-- Evaluate a matrix polynomial in the delay variable. -/
noncomputable def ev {m d : ℕ} (A : Fin (d+1) → M m) (z : ℂ) : M m := ∑ j : Fin (d+1), (z⁻¹ ^ (j:ℕ)) • A j
/-- Universal interpolation for any unitary representatives of sampled quotient data. -/
theorem main : ∀ (m d : ℕ) (_ : 0 < m) (z : Fin (2*d+1) → ℂ), Function.Injective z → (∀ k, ‖z k‖ = 1) → ∀ V : Fin (2*d+1) → M m, (∀ k, V k ∈ Matrix.unitaryGroup (Fin m) ℂ) → ∃ N D : Fin (d+1) → M m, (∀ w : ℂ, ‖w‖ = 1 → IsUnit (ev D w).det ∧ ev N w * (ev D w)⁻¹ ∈ Matrix.unitaryGroup (Fin m) ℂ) ∧ ∀ k, ev N (z k) * (ev D (z k))⁻¹ = V k := by sorry
end OMA.S_mo_506146
