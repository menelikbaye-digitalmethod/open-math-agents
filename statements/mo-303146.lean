import Mathlib
/-! Definition of timelike: https://mathoverflow.net/questions/303146 . At the fixed point use ordered characteristic roots. Polynomiality of the homogeneous degree-m symbol is expressed along affine lines: the coefficient of order m is the symbol on the direction vector. -/
namespace OMA.S_mo_303146
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
noncomputable def symbol {n m : ℕ} (r : Fin m → E n → ℝ) (t : ℝ) (x : E n) := ∏ i, (t - r i x)
theorem main : ∀ (n m : ℕ), 0 < n → 0 < m → ∀ (r : Fin m → E n → ℝ),
  (∀ b y v w, ∃ p : Polynomial ℝ, p.natDegree ≤ m ∧ p.coeff m = symbol r v w ∧ ∀ s : ℝ, p.eval s = symbol r (b+s*v) (y+s • w)) →
  (∀ i, Continuous (r i)) → (∀ i (a : ℝ) x, 0 ≤ a → r i (a • x) = a * r i x) →
  (∀ x, x ≠ 0 → Function.Injective (fun i => r i x)) →
  ∀ (v : ℝ) (w : E n), w ≠ 0 →
  (∀ t x, x ≠ 0 → symbol r t x = 0 → |t| / ‖x‖ < |v| / ‖w‖) →
  ∀ (b : ℝ) (y : E n), (¬ ∃ a : ℝ, b = a*v ∧ y = a • w) →
  ∃ p : Polynomial ℝ, (∀ s : ℝ, p.eval s = symbol r (b+s*v) (y+s • w)) ∧ p.natDegree = m ∧ ∃ s : Fin m → ℝ, Function.Injective s ∧ ∀ i, p.eval (s i) = 0 := by sorry
end OMA.S_mo_303146
