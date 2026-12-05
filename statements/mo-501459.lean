import Mathlib

/-!
# MathOverflow 501459: Nemytskii operator on $L^2$ space

Source: https://mathoverflow.net/questions/501459
Credit: @YevhenDiachenko0

Setting of the post: `(Ω, μ)` is a measure space, `f : ℝ × Ω → ℝ` is such that `ω ↦ f(·, ω)` is
strongly `μ`-measurable with values in the bounded continuous functions `BC(ℝ)` (here
`AEStronglyMeasurable`, the almost everywhere limit of simple functions, as described in the
post), `D ⊆ ℝⁿ` is bounded and open, `X = L²(D)`, and `[F(u, ω)](x) = f(u(x), ω)`.
The post asks whether S1 and S2 are true:
S1: for fixed `u ∈ X` the map `ω ↦ F(u, ω)` is strongly `μ`-measurable with values in `X`;
S2: if `u ↦ F(u, ω)` is Lipschitz (on `X`) for `μ`-almost every `ω`, then there are `a(ω)`,
`b(ω)` with `F(u, ω) = a(ω) + b(ω) u`.
Answer: S1 is true and S2 is false, so the statement is `S1 ∧ ¬ S2`.
Conventions. `F(u, ω)` is the element `y ω` of `L²(D)` that is almost everywhere equal to
`x ↦ f ω (u x)`. The Lipschitz hypothesis is written with `eLpNorm`. In S2 the conclusion is read
in its weakest form (for almost every `ω`, `a(ω)` is any element of `X` and `b(ω)` is any
real-linear map `X → X`, which covers a real scalar and a multiplication operator), so that its
refutation covers the stronger readings as well. S2 fails for `f(s, ω) = sin s`.
-/

namespace OMA.S_mo_501459

open MeasureTheory

theorem main :
    (∀ (n : ℕ) (D : Set (EuclideanSpace ℝ (Fin n))), IsOpen D → Bornology.IsBounded D →
      ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) (f : Ω → BoundedContinuousFunction ℝ ℝ),
        AEStronglyMeasurable f μ →
        ∀ u : Lp ℝ 2 (volume.restrict D),
          ∃ y : Ω → Lp ℝ 2 (volume.restrict D),
            (∀ ω, (y ω : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict D]
              fun x => f ω (u x)) ∧
            AEStronglyMeasurable y μ) ∧
    ¬ (∀ (n : ℕ) (D : Set (EuclideanSpace ℝ (Fin n))), IsOpen D → Bornology.IsBounded D →
      ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) (f : Ω → BoundedContinuousFunction ℝ ℝ),
        AEStronglyMeasurable f μ →
        (∀ᵐ ω ∂μ, ∃ K : ℝ, ∀ u v : Lp ℝ 2 (volume.restrict D),
          eLpNorm (fun x => f ω (u x) - f ω (v x)) 2 (volume.restrict D) ≤
            ENNReal.ofReal K * eLpNorm (fun x => u x - v x) 2 (volume.restrict D)) →
        ∀ᵐ ω ∂μ, ∃ (a : Lp ℝ 2 (volume.restrict D))
            (b : Lp ℝ 2 (volume.restrict D) →ₗ[ℝ] Lp ℝ 2 (volume.restrict D)),
          ∀ u : Lp ℝ 2 (volume.restrict D),
            (fun x => f ω (u x)) =ᵐ[volume.restrict D] fun x => a x + b u x) := by
  sorry

end OMA.S_mo_501459
