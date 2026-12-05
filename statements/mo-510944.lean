import Mathlib

/-!
# Boundary version of weak Harnack inequality

Source: https://mathoverflow.net/questions/510944
Credit: @dzako

Let $u \in H^1(B_1)$ satisfy $\operatorname{div}(A(x) \nabla u) \ge 0$ in the unit ball
$B_1 \subset \mathbb{R}^n$ ($n \ge 2$), where $A(x)$ is symmetric and uniformly elliptic with
$0 < \lambda I \le A(x) \le \Lambda I$.

The question asks whether, if $u \le 1$ in $B_1$ and
$\mathcal{H}^{n-1}(\{u \le 0\} \cap \partial B_1) \ge \delta > 0$,
there necessarily exists a constant $c = c(\delta, n, \lambda, \Lambda) > 0$ depending only on
$\delta, n, \lambda, \Lambda$ such that $u \le 1 - c$ in $B_{1/2}$.
-/

namespace OMA.S_mo_510944

open MeasureTheory Set

/-- The `i`-th partial derivative of `f : EuclideanSpace ℝ (Fin n) → ℝ` at `x`. -/
noncomputable def partialDeriv {n : ℕ} (i : Fin n) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  fderiv ℝ f x (EuclideanSpace.single i (1 : ℝ))

/-- `A` is a smooth symmetric uniformly elliptic matrix field on the open unit ball `B₁ ⊂ ℝⁿ`
with ellipticity bounds `λ I ≤ A(x) ≤ Λ I`. -/
def IsUniformlyElliptic {n : ℕ} (lam Lam : ℝ)
    (A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ i j : Fin n, ContDiffOn ℝ 1 (fun x => A x i j) (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)) ∧
  (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1, ∀ i j : Fin n, A x i j = A x j i) ∧
  (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1, ∀ ξ : Fin n → ℝ,
    lam * (∑ i : Fin n, ξ i ^ 2) ≤ (∑ i : Fin n, ∑ j : Fin n, A x i j * ξ i * ξ j) ∧
    (∑ i : Fin n, ∑ j : Fin n, A x i j * ξ i * ξ j) ≤ Lam * (∑ i : Fin n, ξ i ^ 2))

/-- `u ∈ C(B̄₁) ∩ C²(B₁) ∩ H¹(B₁)` is a subsolution of `div(A ∇u) ≥ 0` in `B₁`. -/
def IsH1Subsolution {n : ℕ} (A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ContinuousOn u (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) ∧
  ContDiffOn ℝ 2 u (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) ∧
  IntegrableOn (fun x => u x ^ 2) (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) volume ∧
  IntegrableOn (fun x => ‖fderiv ℝ u x‖ ^ 2) (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) volume ∧
  (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1,
    0 ≤ ∑ i : Fin n, partialDeriv i (fun y => ∑ j : Fin n, A y i j * partialDeriv j u y) x)

theorem main :
    ∀ (n : ℕ), 2 ≤ n →
    ∀ (lam Lam δ : ℝ), 0 < lam → lam ≤ Lam → 0 < δ →
      ENNReal.ofReal δ <
        Measure.hausdorffMeasure ((n - 1 : ℕ) : ℝ)
          (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) →
      ∃ c : ℝ, 0 < c ∧
        ∀ (A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
          (u : EuclideanSpace ℝ (Fin n) → ℝ),
          IsUniformlyElliptic lam Lam A →
          IsH1Subsolution A u →
          (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1, u x ≤ 1) →
          ENNReal.ofReal δ ≤
            Measure.hausdorffMeasure ((n - 1 : ℕ) : ℝ)
              {x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 | u x ≤ 0} →
          ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2), u x ≤ 1 - c := by
  sorry

end OMA.S_mo_510944
