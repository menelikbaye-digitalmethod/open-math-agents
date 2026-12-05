import Mathlib
/-! # Inductive limits of unitary groups and quantum mechanics
https://mathoverflow.net/questions/321884

For a real diagonal energy sequence (in particular any bounded one), truncate the
Schrödinger phases to a finite diagonal block and extend by the identity.
The squared Hilbert-space error on every state tends to zero uniformly in time.
-/
namespace OMA.S_mo_321884
noncomputable def phase (E : ℕ → ℝ) (t : ℝ) (k : ℕ) : ℂ := Complex.exp (((-t * E k : ℝ) : ℂ) * Complex.I)
noncomputable def block (E : ℕ → ℝ) (n : ℕ) (t : ℝ) (k : ℕ) : ℂ := if k < n then phase E t k else 1

theorem main : ∀ (E : ℕ → ℝ), (∀ t k, ‖phase E t k‖ = 1) ∧ (∀ n t k, ‖block E n t k‖ = 1) ∧ ∀ (x : ℕ → ℂ), Summable (fun k => ‖x k‖ ^ 2) → ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ t : ℝ, (∑' k, ‖block E n t k * x k - phase E t k * x k‖ ^ 2) < ε := by sorry
end OMA.S_mo_321884
