import Mathlib
/-! # Notion of distance between linear programs
https://mathoverflow.net/questions/368270

Compare the budget shadow prices via the reduced dual objectives (box multipliers minimized out). The uniform vertical perturbation is bounded by the total added profit. Even in the presence of ties a noisy optimal price can be chosen no smaller than any specified old optimal price; there is no uniform small-change guarantee even for one tiny added item.
-/
namespace OMA.S_mo_368270

def penalty {n : ℕ} (a c : Fin n → ℝ) (t : ℝ) := ∑ i, max (c i - a i * t) 0

def price (f : ℝ → ℝ) (t : ℝ) : Prop := 0 ≤ t ∧ ∀ u, 0 ≤ u → f t ≤ f u

theorem main : (∀ (n m : ℕ) (B : ℝ) (_ : 0 < B) (a c : Fin n → ℝ) (b d : Fin m → ℝ), (∀ i, 0 ≤ a i) → (∀ i, 0 ≤ c i) → (∀ i, 0 ≤ b i) → (∀ i, 0 ≤ d i) → let f := fun t => B*t + penalty a c t; let g := fun t => f t + penalty b d t; (∀ t, 0 ≤ t → 0 ≤ g t - f t ∧ g t - f t ≤ ∑ i, d i) ∧ (∀ s t, price f s → price g t → price g (max s t))) ∧ (∀ ε R : ℝ, 0 < ε → 0 < R → ∃ B w v : ℝ, 0 < B ∧ 0 < w ∧ w ≤ ε ∧ 0 < v ∧ v ≤ ε ∧ (∀ t, price (fun u => B*u + max (0-0*u) 0) t ↔ t = 0) ∧ (∀ t, price (fun u => B*u + max (0-0*u) 0 + max (v-w*u) 0) t ↔ t = R)) := by sorry
end OMA.S_mo_368270
