import Mathlib

/-
Source: https://mathoverflow.net/questions/311811
Credit: @joaonevess

The question gives Δv = 0 and
v = u − (mean of ∇u over B₄) · x − (mean of u over B₄) on ∂B₄, then asks:
I would like to see a proof of
∫_{B₄} |∇v|² ≤ ∫_{B₄} |∇u − (mean of ∇u over B₄)|².

The score-2 answer settles the comparison by the Dirichlet principle in
W¹,²(B₄). The proof here derives the energy comparison from weak harmonicity
by orthogonality. B₄ is the radius-four ball about the origin in Euclidean
n-space, and all integrals use Lebesgue measure on this ball. The bars
denote averages over B₄ and the vector magnitudes are Euclidean norms.

A W¹,² function consists of its L² value and L² weak gradient. The
weak gradient identity is integration by parts against every smooth
compactly supported test in the ball. The equation Δv = 0 is in the
weak sense. Equality of the given boundary values means that the
difference of the two functions belongs to W¹,²₀(B₄), the closure of the
smooth compactly supported functions in the norm of the value and
gradient together. The affine term has constant gradient equal to the
average gradient of u. The earlier Poisson equation, maximal-function
estimates, and bound by c₁ are background for this requested comparison
between the harmonic replacement and the boundary-data function.
There are no numerical data to check.
-/

open Set MeasureTheory Metric
open scoped ContDiff Topology RealInnerProductSpace

namespace OMA.S_mo_311811

abbrev Ambient (n : ℕ) := EuclideanSpace ℝ (Fin n)

def B₄ (n : ℕ) : Set (Ambient n) :=
  ball 0 4

noncomputable def ballMeasure (n : ℕ) : Measure (Ambient n) :=
  volume.restrict (B₄ n)

instance finiteBallMeasure (n : ℕ) : IsFiniteMeasure (ballMeasure n) :=
  isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne

def IsTest (n : ℕ) (φ : Ambient n → ℝ) : Prop :=
  ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ B₄ n

structure SobolevFunction (n : ℕ) where
  value : Lp ℝ 2 (ballMeasure n)
  weakGrad : Lp (Ambient n) 2 (ballMeasure n)
  weakDeriv :
    ∀ (φ : Ambient n → ℝ) (e : Ambient n), IsTest n φ →
      (∫ x, value x * fderiv ℝ φ x e ∂ballMeasure n) =
      -(∫ x, ⟪weakGrad x, e⟫ * φ x ∂ballMeasure n)

noncomputable def meanGrad {n : ℕ} (u : SobolevFunction n) : Ambient n :=
  ⨍ x, u.weakGrad x ∂ballMeasure n

noncomputable def meanValue {n : ℕ} (u : SobolevFunction n) : ℝ :=
  ⨍ x, u.value x ∂ballMeasure n

noncomputable def affineValue {n : ℕ} (u : SobolevFunction n) : Lp ℝ 2 (ballMeasure n) :=
  let f : Ambient n → ℝ := fun x => ⟪meanGrad u, x⟫ + meanValue u
  let h : MemLp f 2 (ballMeasure n) := by
    have hc : Continuous f := (continuous_const.inner continuous_id).add continuous_const
    refine MemLp.of_bound hc.aestronglyMeasurable (‖meanGrad u‖ * 4 + ‖meanValue u‖) ?_
    filter_upwards [ae_restrict_mem (μ := volume) (s := B₄ n) measurableSet_ball] with x hx
    have hnorm : ‖x‖ ≤ 4 := (by simpa only [B₄, mem_ball, dist_zero_right] using hx : ‖x‖ < 4).le
    exact (norm_add_le _ _).trans (add_le_add
      ((norm_inner_le_norm (𝕜 := ℝ) (meanGrad u) x).trans
        (mul_le_mul_of_nonneg_left hnorm (norm_nonneg _))) le_rfl)
  h.toLp f

noncomputable def affineGrad {n : ℕ} (u : SobolevFunction n) :
    Lp (Ambient n) 2 (ballMeasure n) :=
  (memLp_const (meanGrad u)).toLp (fun _ => meanGrad u)

def testPairs (n : ℕ) : Set (Lp ℝ 2 (ballMeasure n) × Lp (Ambient n) 2 (ballMeasure n)) :=
  {p | ∃ φ, IsTest n φ ∧
    p.1 =ᵐ[ballMeasure n] φ ∧ p.2 =ᵐ[ballMeasure n] gradient φ}

def IsWeaklyHarmonic {n : ℕ} (v : SobolevFunction n) : Prop :=
  ∀ φ : Ambient n → ℝ, IsTest n φ →
    (∫ x, ⟪v.weakGrad x, gradient φ x⟫ ∂ballMeasure n) = 0

def HasBoundaryData {n : ℕ} (v u : SobolevFunction n) : Prop :=
  (u.value - affineValue u - v.value, u.weakGrad - affineGrad u - v.weakGrad) ∈
    closure (testPairs n)

theorem main :
    ∀ (n : ℕ) (u v : SobolevFunction n), IsWeaklyHarmonic v → HasBoundaryData v u →
      (∫ x, ‖v.weakGrad x‖ ^ 2 ∂ballMeasure n) ≤
      (∫ x, ‖u.weakGrad x - meanGrad u‖ ^ 2 ∂ballMeasure n) := by
  sorry

end OMA.S_mo_311811
