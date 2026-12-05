import Mathlib

/-!
# Exponential form of the channel Green kernel

Hao Jia, *Linear inviscid damping in Gevrey spaces*, equation (A.15).
https://arxiv.org/abs/1904.01188

The product of hyperbolic sines in the explicit Dirichlet Green kernel
is rewritten as four exponentials involving the absolute Fourier mode.
This separates the diagonal dependence on the distance between the two
arguments from the remaining dependence on their sum.
-/

namespace OMA.S_arxiv_1904_01188

noncomputable def greenKernel (k y z : ℝ) : ℝ :=
  Real.sinh (k * (1 - max y z)) * Real.sinh (k * min y z) / (k * Real.sinh k)

theorem main :
    ∀ (k : ℤ), k ≠ 0 → ∀ (y z : ℝ), y ∈ Set.Icc (0 : ℝ) 1 → z ∈ Set.Icc 0 1 →
    greenKernel (k : ℝ) y z =
      (Real.exp |(k : ℝ)| * Real.exp (-|(k : ℝ)| * |y - z|) +
        Real.exp (-|(k : ℝ)|) * Real.exp (|(k : ℝ)| * |y - z|) -
        Real.exp |(k : ℝ)| * Real.exp (-|(k : ℝ)| * (y + z)) -
        Real.exp (-|(k : ℝ)|) * Real.exp (|(k : ℝ)| * (y + z))) /
        (4 * |(k : ℝ)| * Real.sinh |(k : ℝ)|) := by
  sorry

end OMA.S_arxiv_1904_01188
