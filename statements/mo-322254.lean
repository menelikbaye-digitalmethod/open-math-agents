import Mathlib
/-! # Inverse theorems for Gowers norms for unbounded functions
Source: https://mathoverflow.net/questions/322254

The proposed L² relaxation fails already over F₂. We give arbitrarily small
correlation with every unit-modulus phase, while the normalized U³ eighth
power and the L² second moment are both one. Real nonnegative functions
are viewed as complex functions when taking correlations.
-/
namespace OMA.S_mo_322254
abbrev V (n : ℕ) := Fin n → ZMod 2
noncomputable def moment {n : ℕ} (f : V n → ℝ) : ℝ :=
  (∑ x, f x ^ 2) / Fintype.card (V n)
noncomputable def cube {n : ℕ} (f : V n → ℝ) : ℝ :=
  (∑ x, ∑ a, ∑ b, ∑ c,
    f x * f (x+a) * f (x+b) * f (x+c) *
    f (x+a+b) * f (x+a+c) * f (x+b+c) * f (x+a+b+c)) /
    (Fintype.card (V n) : ℝ)^4
noncomputable def correlation {n : ℕ} (f : V n → ℝ) (p : V n → ℂ) : ℝ :=
  ‖(∑ x, (f x : ℂ) * star (p x)) / (Fintype.card (V n) : ℂ)‖
theorem main : ∀ ε : ℝ, 0 < ε → ∃ n : ℕ, ∃ f : V n → ℝ,
    (∀ x, 0 ≤ f x) ∧ moment f = 1 ∧ cube f = 1 ∧
    ∀ p : V n → ℂ, (∀ x, ‖p x‖ = 1) → correlation f p < ε := by sorry
end OMA.S_mo_322254
