import Mathlib

namespace OMA.S_mo_164284
open Filter Topology MeasureTheory

abbrev Torus := AddCircle (1 : ℝ)
instance : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩

noncomputable def energy (s : ℝ) (a : ℤ → ℂ) (k : ℤ) : ℝ :=
  Real.rpow (1 + (2 * Real.pi * (k : ℝ)) ^ 2) s * ‖a k‖ ^ 2

def Sobolev (s : ℝ) (a : ℤ → ℂ) : Prop := Summable (energy s a)

noncomputable def normSq (s : ℝ) (a : ℤ → ℂ) : ℝ := ∑' k, energy s a k

noncomputable def kernelOp (K : Torus → Torus → ℂ) (u : Torus → ℂ) (x : Torus) : ℂ :=
  ∫ y, K x y * u y ∂AddCircle.haarAddCircle

/-- Convergence of Schwartz Kernels, https://mathoverflow.net/questions/164284.
On the unit circle, a sequence of smooth integral kernels gives smoothing
operators converging strongly to zero on every Fourier Sobolev space, with
operator norms at most one, but the kernels need not converge on the diagonal.
Smoothness is tested on the lift to the covering plane. -/
theorem main :
    ∃ (K : ℕ → Torus → Torus → ℂ) (P : ℕ → (ℤ → ℂ) → (ℤ → ℂ)),
      (∀ n, ContDiff ℝ ⊤ (fun z : ℝ × ℝ => K n (z.1 : Torus) (z.2 : Torus))) ∧
      (∀ n u, fourierCoeff (kernelOp (K n) u) = P n (fourierCoeff u)) ∧
      (∀ n s a, Sobolev s a → Sobolev s (P n a) ∧ normSq s (P n a) ≤ normSq s a) ∧
      (∀ s a, Sobolev s a → Tendsto (fun n => normSq s (P n a)) atTop (𝓝 0)) ∧
      ¬ Tendsto (fun n => K n 0 0) atTop (𝓝 0) := by
  sorry
end OMA.S_mo_164284
