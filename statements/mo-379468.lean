import Mathlib

/-!
# Parabolic Sobolev inequality in Sobolev mixed norm spaces

Guohuan Zhao asks whether, under the stated parabolic scaling relation,
the mixed norm of the spatial gradient is bounded by a constant times the
sum of the mixed norms of the time derivative and the spatial Hessian.
The constant may depend on the dimension and the four exponents and must
work for every smooth, compactly supported test function.
[Source](https://mathoverflow.net/questions/379468)

The opening assumptions use finite real exponents, with strict lower bounds
on p and q and inclusive lower bounds on r and s. The dimension d of ℝᵈ is
a natural number. The sentence introducing u and B₁ is represented by the
smooth real-valued zero extension to ℝ × ℝᵈ, with compact topological
support contained in the open cylinder. The spatial norm defining B₁ is
Euclidean.

In the displayed inequality, the mixed norm uses Lebesgue measure on the
cylinder, with space integrated first and time second. Derivatives vary
only the indicated variable. The pointwise norms are absolute value for
the time derivative, Euclidean length for the gradient, and the Frobenius
norm for the spatial Hessian. C denotes a positive real constant.

As controls, exact rational arithmetic checked the scaling equality for
(d, p, q, r, s) equal to (1, 3/2, 3/2, 3, 3), (1, 2, 3/2, 2, 6), and
(3, 2, 2, 6, 2). For each tuple, midpoint quadrature with 24 and 48 cells
per coordinate compared the gradient norm with the sum of the derivative
norms on a product bump. Each factor is exp(−1/(1−y²)) for |y| < 1 and
zero elsewhere, with y = 4(t−1/2) in time and y = 2xᵢ in space. The ratios
at the two resolutions were approximately 0.1592 and 0.1547, 0.1475 and
0.1456, and 0.1055 and 0.1044, respectively.
-/

namespace OMA.S_mo_379468

open MeasureTheory Set
open scoped ContDiff

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

def cylinder (d : ℕ) : Set (ℝ × Space d) :=
  Set.Ioo (0 : ℝ) 1 ×ˢ Metric.ball (0 : Space d) 1

noncomputable def mixedNorm {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    (p q : ℝ) (f : ℝ → Space d → E) : ℝ :=
  lpNorm
    (fun t => lpNorm (f t) (ENNReal.ofReal p) (volume.restrict (Metric.ball 0 1)))
    (ENNReal.ofReal q) (volume.restrict (Set.Ioo 0 1))

noncomputable def spatialHessian {d : ℕ} (u : ℝ × Space d → ℝ)
    (t : ℝ) (x : Space d) : EuclideanSpace ℝ (Fin d × Fin d) :=
  WithLp.toLp 2 (fun ij =>
    iteratedFDeriv ℝ 2 (fun y => u (t, y)) x
      ![EuclideanSpace.basisFun (Fin d) ℝ ij.1, EuclideanSpace.basisFun (Fin d) ℝ ij.2])

theorem main :
    ∀ (d : ℕ) (p q r s : ℝ),
      1 < p → 1 < q → p ≤ r → q ≤ s →
      1 < (d : ℝ) / p + 2 / q →
      (d : ℝ) / p + 2 / q = 1 + (d : ℝ) / r + 2 / s →
      ∃ C : ℝ, 0 < C ∧
        ∀ u : ℝ × Space d → ℝ,
          ContDiff ℝ ∞ u → HasCompactSupport u → tsupport u ⊆ cylinder d →
          mixedNorm r s (fun t x => gradient (fun y => u (t, y)) x) ≤
            C * (mixedNorm p q (fun t x => deriv (fun τ => u (τ, x)) t) +
              mixedNorm p q (spatialHessian u)) := by
  sorry

end OMA.S_mo_379468

