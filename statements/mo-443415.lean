import Mathlib

/-!
# Upper semicontinuity of planar logarithmic potentials

Source: https://mathoverflow.net/questions/443415
Credit: @joaonevess

Question: My question is about the regularity of $U$ in dimension $n=2$.
We have $E_2=\frac{1}{2\pi}\log\lvert x\rvert$ which changes sign. The
previous argument shows that $U$ can be written as the difference of
two upper semicontinuous functions. Is it possible to do better than this?

The score-2 answer explains that subtracting a finite local bound from
the logarithmic kernel allows the upper semicontinuity argument in the
plane. The proof uses the equivalent approach of integrating continuous
lower truncations and taking their decreasing infimum.

The distribution is a real continuous linear functional on smooth
compactly supported test functions on the plane. Its distributional
Laplacian is given by the locally finite positive measure $\mu$, as in
the question. The ball is open. The value of $\log |x-y|$ at $x=y$ is
minus infinity. The extended integral defining $U$ is expressed as
the infimum of the integrals with kernel truncated below at $-n$.
For each fixed $x$, the kernel is bounded above on the ball, which has
finite $\mu$-measure, so this convention gives its extended Lebesgue
integral by monotone convergence. Upper semicontinuity is for this
pointwise extended-real potential, on the whole plane.
There are no numerical source data.
-/

namespace OMA.S_mo_443415

open MeasureTheory Metric

abbrev Plane := EuclideanSpace ℝ (Fin 2)
abbrev Test := TestFunction (⊤ : TopologicalSpace.Opens Plane) ℝ ⊤
abbrev PlaneDistribution := Distribution (⊤ : TopologicalSpace.Opens Plane) ℝ ⊤

def IsLaplacian (u : PlaneDistribution) (μ : Measure Plane) : Prop :=
  ∀ φ : Test, (LineDeriv.laplacianCLM ℝ Plane PlaneDistribution u : PlaneDistribution) φ =
    ∫ x, φ x ∂μ

noncomputable def logKernel (x y : Plane) : EReal :=
  if x = y then ⊥ else ↑(Real.log (dist x y) / (2 * Real.pi))

noncomputable def potential (μ : Measure Plane) (c : Plane) (r : ℝ) (x : Plane) : EReal :=
  ⨅ n : ℕ, (↑((∫ y in ball c r, (max (Real.toEReal (-(n : ℝ))) (logKernel x y)).toReal ∂μ) : ℝ) : EReal)

theorem main :
    ∀ (u : PlaneDistribution) (μ : Measure Plane) [IsLocallyFiniteMeasure μ],
      IsLaplacian u μ → ∀ (c : Plane) (r : ℝ), 0 < r →
      UpperSemicontinuous (potential μ c r) := by
  sorry

end OMA.S_mo_443415
