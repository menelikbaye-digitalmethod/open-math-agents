import Mathlib
/-! # Multi-podal points
Source: https://mathoverflow.net/questions/207552 -/
namespace OMA.S_mo_207552

def vertex {n : ℕ} (a : Fin n → ℝ) (s : Finset (Fin n)) : Fin n → ℝ := fun j => if j ∈ s then |a j| else -|a j|

def Multipodal {n k : ℕ} (x : Fin k → Fin n → ℝ) : Prop := (∀ i i' j, |x i j| = |x i' j|) ∧ (∀ j, (∃ i, x i j ≠ 0) → ∃! i, 0 < x i j)

theorem main : ∀ (n k : ℕ), 3 ≤ k → ∀ (f : (Fin n → ℝ) → ℝ),
 (∀ x : Fin k → Fin n → ℝ, Multipodal x → ∑ i, f (x i) = 0) ↔
 (∀ a : Fin n → ℝ, (∀ s : Finset (Fin n), f (vertex a s) = f (vertex a ∅) + ∑ j ∈ s, (f (vertex a {j}) - f (vertex a ∅))) ∧ (k : ℝ) * f (vertex a ∅) + ∑ j, (f (vertex a {j}) - f (vertex a ∅)) = 0) := by sorry
end OMA.S_mo_207552
