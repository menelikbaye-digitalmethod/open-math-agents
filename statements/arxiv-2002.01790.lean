import Mathlib

/-!
# The Gaussian property (α+) constant satisfies K ≥ √(π/2) > 1

Source: https://arxiv.org/abs/2002.01790 (Radosław Adamczak, Rafał Latała, Rafał Meller,
Moments of Gaussian chaoses in Banach spaces, Section 2.1 (Two-sided estimates in special classes
of Banach spaces), the Remark after the definition of the Gaussian property (α+))

> there exists a constant K=K(F) such that for any n ∈ ℕ and any matrix (b_{i,j})_{i,j≤n} with
> values in F, E‖∑_{i,j} b_{i,j} g_{i,j}‖ ≤ K E‖∑_{i,j} b_{i,j} g_i g'_j‖.
> [...]
> Remark. By considering n=1 it is easy to see that K ≥ √(π/2) > 1.

What is stated: the remark, for every nontrivial real normed space F: if a real number K satisfies
the displayed condition for every n and every F-valued n × n matrix, then K ≥ √(π/2), and
√(π/2) > 1. (F nontrivial is implicit in the source: for F = {0} every K works.)

Conventions: (g_{i,j}), (g_i) and (g'_j) are independent families of i.i.d. standard Gaussian
variables 𝒩(0,1) (`gaussianReal 0 1`). Accordingly, E‖∑ b_{i,j} g_{i,j}‖ is the integral over
ℝ^{[n]×[n]} with respect to the product measure `Measure.pi` of copies of `gaussianReal 0 1`, and
E‖∑ b_{i,j} g_i g'_j‖ is the integral over ℝ^{[n]} × ℝ^{[n]} with respect to the product of two such
product measures; indices range over `Fin n`.
-/

namespace OMA.S_arxiv_2002_01790

open MeasureTheory ProbabilityTheory

/-- The Gaussian property (α+) for the constant K on the normed space F. -/
def GaussianAlphaPlus (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] (K : ℝ) : Prop :=
  ∀ (n : ℕ) (b : Fin n → Fin n → F),
    ∫ g, ‖∑ i, ∑ j, g (i, j) • b i j‖ ∂(Measure.pi fun _ : Fin n × Fin n => gaussianReal 0 1) ≤
      K * ∫ p, ‖∑ i, ∑ j, (p.1 i * p.2 j) • b i j‖
        ∂((Measure.pi fun _ : Fin n => gaussianReal 0 1).prod
          (Measure.pi fun _ : Fin n => gaussianReal 0 1))

theorem main :
    ∀ (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] [Nontrivial F] (K : ℝ),
      GaussianAlphaPlus F K → Real.sqrt (Real.pi / 2) ≤ K ∧ 1 < Real.sqrt (Real.pi / 2) := by
  sorry

end OMA.S_arxiv_2002_01790
