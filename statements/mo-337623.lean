import Mathlib

/-! # Modular forms that are not Γ₁(N)
https://mathoverflow.net/questions/337623

We use the transformation law on the open complex upper half-plane. Boundedness
at the cusps is expressed in rational positive-determinant cusp coordinates
(the constant determinant factor in the slash operator does not affect boundedness).
-/
namespace OMA.S_mo_337623

def principal (N : ℕ) (a b c d : ℤ) : Prop :=
  (N : ℤ) ∣ a-1 ∧ (N : ℤ) ∣ b ∧ (N : ℤ) ∣ c ∧ (N : ℤ) ∣ d-1

def gammaOne (N : ℕ) (a _b c d : ℤ) : Prop :=
  (N : ℤ) ∣ a-1 ∧ (N : ℤ) ∣ c ∧ (N : ℤ) ∣ d-1

def IsForm (G : ℤ → ℤ → ℤ → ℤ → Prop) (k : ℤ) (f : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ f {z : ℂ | 0 < z.im} ∧
  (∀ a b c d : ℤ, a*d-b*c = 1 → G a b c d → ∀ z : ℂ, 0 < z.im →
    f ((a*z+b)/(c*z+d)) = (c*z+d)^k * f z) ∧
  (∀ a b c d : ℚ, 0 < a*d-b*c → ∃ Y M : ℝ, ∀ z : ℂ, Y < z.im → 0 < z.im →
    ‖f ((a*z+b)/(c*z+d)) / (c*z+d)^k‖ ≤ M)

def Expansion (h : ℕ) (u : ℕ → ℚ) (f : ℂ → ℂ) : Prop :=
  ∀ z : ℂ, 0 < z.im → HasSum (fun m : ℕ => (u m : ℂ) *
    Complex.exp (2 * Real.pi * Complex.I * z / h) ^ m) (f z)

theorem main : ∀ (N : ℕ), 0 < N → ∀ (k : ℤ) (f : ℂ → ℂ) (u : ℕ → ℚ),
    IsForm (principal N) k f → Expansion N u f →
    ∃ g : ℂ → ℂ, IsForm (gammaOne (N^2)) k g ∧ Expansion 1 u g ∧
      ∀ z : ℂ, 0 < z.im → f z = g (z / N) := by sorry
end OMA.S_mo_337623
