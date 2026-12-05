import Mathlib
/-! # Gradient elliptic estimate
https://mathoverflow.net/questions/165473 -/
namespace OMA.S_mo_165473
abbrev E (n : ℕ) := Fin (n+1) → ℝ
def t {n} (x : E n) := x (Fin.last n)
def shift {n} (x : E n) (i : Fin (n+1)) (h : ℝ) : E n := fun j => x j + if j=i then h else 0
/-- Centered differences for the classical Laplacian of a twice differentiable function. -/
noncomputable def diff {n} (u : E n → ℝ) (x : E n) (h : ℝ) := (∑ i, (u (shift x i h) + u (shift x i (-h)) - 2*u x)) / h^2
theorem main : ∃ C : ℝ → ℝ, ∀ (n : ℕ) (u : E n → ℝ) (f : ℝ → ℝ → ℝ) (g : ℝ → ℝ) (M : ℝ), M = sSup (u '' {x | 0 < t x}) → (∀ x, 0 < t x → 0 < u x ∧ u x ≤ M) → ContDiffOn ℝ 2 u {x | 0 < t x} → ContinuousOn u {x | 0 ≤ t x} → (∀ x, t x = 0 → u x = 0) → (∀ T : ℝ, 0 ≤ T → ∃ K : NNReal, ∀ s ∈ Set.Icc 0 T, LipschitzOnWith K (f s) (Set.Icc 0 M)) → (∀ x, 0 < t x → f (t x) (u x) ≤ g (u x) ∧ g (u x) < 0) → (∀ x, 0 < t x → Filter.Tendsto (diff u x) (nhdsWithin 0 (Set.Ioi 0)) (nhds (-f (t x) (u x)))) → ∀ x, 0 < t x → Real.sqrt (∑ i, (deriv (fun h => u (shift x i h)) 0)^2) ≤ C (sSup ((fun y => f (t y) (u y)) '' {y | 0 < t y})) := by sorry
end OMA.S_mo_165473
