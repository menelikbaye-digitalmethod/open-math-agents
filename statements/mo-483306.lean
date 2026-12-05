import Mathlib

/-! # Eigenvalues of Laplace operator and Schrödinger operator
https://mathoverflow.net/questions/483306

The displayed unit-constant estimate is false, even for a smooth positive
constant potential c on the square torus with periods 2π. We use its normalized
Fourier representation: L² coefficients are in ℓ²(ℤ²), -Δ has symbol |k|²,
-Δ+c has symbol |k|²+c, and the squared H⁻⁴ norm has weight (1+|k|²)⁻⁴.
The right side below is exactly the proposed Schrödinger spectral sum.
-/
namespace OMA.S_mo_483306
abbrev Mode := ℤ × ℤ
def lap (k : Mode) : ℝ := (k.1 : ℝ)^2 + (k.2 : ℝ)^2
noncomputable def q (t x : ℝ) : ℂ := (Complex.exp (((-(t*x) : ℝ) : ℂ) * Complex.I) - 1) / (t : ℂ)
noncomputable def diff (c a b : ℝ) (u : Mode → ℂ) (k : Mode) := (q a (lap k+c) - q b (lap k+c))*u k

theorem main : ∀ c : ℝ, 0 < c → ¬ (∀ (u : Mode → ℂ), Memℓp u 2 → ∀ a b : ℝ, a ≠ 0 → b ≠ 0 →
 (∑' k, ‖diff c a b u k‖^2 / (1+lap k)^4) ≤
 (∑' k, ‖diff c a b u k‖^2 / (1+(lap k+c))^2)) := by sorry
end OMA.S_mo_483306
