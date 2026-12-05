import Mathlib

/-!
# Spatial derivative identities for the mixed heat kernels

Stefano Marchesani and Stefano Olla, *On the existence of L²-valued thermodynamic
entropy solutions for a hyperbolic system with boundary conditions*,
equations (4.26) and (4.27), using the series (4.28) and (4.29).
https://arxiv.org/abs/1811.05300

The sine and cosine heat kernels use the odd frequencies nπ/2. At positive
time and viscosity, a derivative in the first spatial argument of either
kernel equals the negative derivative in the second argument of the other.
The series give smooth extensions in the spatial variables at the endpoints.
-/

namespace OMA.S_arxiv_1811_05300

noncomputable def frequency (n : ℕ) : ℝ :=
  ((2 * n + 1 : ℕ) : ℝ) * (Real.pi / 2)

noncomputable def heatWeight (δ t : ℝ) (n : ℕ) : ℝ :=
  Real.exp (- (t * δ) * frequency n ^ 2) / 2

noncomputable def kernel (trig : ℝ → ℝ) (δ t x y : ℝ) : ℝ :=
  ∑' n : ℕ, heatWeight δ t n * trig (frequency n * x) * trig (frequency n * y)

theorem main : ∀ (δ t x y : ℝ), 0 < δ → 0 < t →
    x ∈ Set.Icc (0 : ℝ) 1 → y ∈ Set.Icc (0 : ℝ) 1 →
    deriv (fun z => kernel Real.sin δ t z y) x =
        -deriv (fun z => kernel Real.cos δ t x z) y ∧
    deriv (fun z => kernel Real.cos δ t z y) x =
        -deriv (fun z => kernel Real.sin δ t x z) y := by
  sorry

end OMA.S_arxiv_1811_05300
