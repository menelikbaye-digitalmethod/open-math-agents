import Mathlib
/-! # Integral of product of zeroth-order Bessel functions times cosine
https://mathoverflow.net/questions/462443 -/
namespace OMA.S_mo_462443
noncomputable def b (a : ℝ) (n : ℕ) : ℝ := (-(a^2)/4)^n / (n.factorial : ℝ)^2
/-- Bessel function of the first kind of order zero, by its defining series. -/
noncomputable def J₀ (z : ℝ) := ∑' n, b z n
noncomputable def c (k : ℝ) (n : ℕ) : ℝ := (-1)^n * k^(2*n) / ((2*n).factorial : ℝ)
abbrev I := (ℕ × ℕ) × ℕ
def d (i : I) := 2*i.1.1 + 2*i.1.2 + 2*i.2
noncomputable def A (a b' k : ℝ) (i : I) := b a i.1.1 * b b' i.1.2 * c k i.2
theorem main : ∀ a β k x : ℝ, HasDerivAt (fun y : ℝ => ∑' i : I, A a β k i * y^(d i + 1) / (d i + 1 : ℝ)) (J₀ (a*x) * J₀ (β*x) * Real.cos (k*x)) x := by sorry
end OMA.S_mo_462443
