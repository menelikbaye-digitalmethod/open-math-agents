import Mathlib

/-!
# The cube conjecture for Brownian exit-time moments

Conjecture 5.4 of Bañuelos, Mariano and Wang, https://arxiv.org/html/2003.06867.
Brownian motion starts at zero and is translated by the starting point.
The principal Dirichlet eigenvalue is given by the infimum of the Rayleigh
quotient over nonzero smooth functions with compact support in the domain.
The coordinate symmetries are the individual sign changes in Lemma 5.1.
-/

namespace OMA.S_arxiv_2003_06867

open MeasureTheory ProbabilityTheory
open scoped ContDiff ENNReal NNReal

abbrev Space (d : ℕ) := Fin d → ℝ

/-- A continuous standard Brownian motion from zero, with covariance
`(t - s) I` for each increment from `s` to `t`. -/
def IsStandardBrownianMotion {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (μ : Measure Ω) (B : ℝ≥0 → Ω → Space d) : Prop :=
  IsProbabilityMeasure μ ∧
  (∀ t, Measurable (B t)) ∧
  (∀ᵐ sample ∂μ, B 0 sample = 0 ∧ Continuous (fun t => B t sample)) ∧
  (∀ s t, s ≤ t →
    Measure.map (fun sample => B t sample - B s sample) μ =
      Measure.pi (fun _ : Fin d => gaussianReal 0 (t - s))) ∧
  (∀ (m : ℕ) (t : Fin (m + 1) → ℝ≥0), StrictMono t →
    iIndepFun (fun (i : Fin m) sample => B (t i.succ) sample - B (t i.castSucc) sample) μ)

def IsSymmetricConvexDomain {d : ℕ} (D : Set (Space d)) : Prop :=
  D.Nonempty ∧ IsOpen D ∧ Bornology.IsBounded D ∧ Convex ℝ D ∧
    ∀ x ∈ D, ∀ i, Function.update x i (-x i) ∈ D

def cube (d : ℕ) : Set (Space d) := {x | ∀ i, |x i| < 1}

/-- Rayleigh's variational definition using test functions on the ambient space. -/
noncomputable def firstDirichletEigenvalue {d : ℕ} (D : Set (Space d)) : ℝ :=
  sInf {r | ∃ u : Space d → ℝ, u ≠ 0 ∧ ContDiff ℝ ∞ u ∧
    HasCompactSupport u ∧ tsupport u ⊆ D ∧
    r = (∫ x, ∑ i : Fin d, (fderiv ℝ u x (Pi.single i 1)) ^ 2) /
        (∫ x, (u x) ^ 2)}

noncomputable def exitTime {d : ℕ} (D : Set (Space d)) (x : Space d)
    (path : ℝ≥0 → Space d) : ℝ≥0∞ :=
  ⨅ t : {t : ℝ≥0 // x + path t ∉ D}, (t.val : ℝ≥0∞)

noncomputable def exitMoment {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (μ : Measure Ω) (B : ℝ≥0 → Ω → Space d) (p : ℝ) (D : Set (Space d))
    (x : Space d) : ℝ≥0∞ :=
  ∫⁻ sample, (exitTime D x (fun t => B t sample)).rpow p ∂μ

theorem main : ∀ (d : ℕ), 2 ≤ d → ∀ p : ℝ, 0 < p →
    ∀ (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) (B : ℝ≥0 → Ω → Space d),
      IsStandardBrownianMotion μ B →
      (⨆ D : {D : Set (Space d) // IsSymmetricConvexDomain D},
        ENNReal.ofReal (Real.rpow (firstDirichletEigenvalue D.val) p) *
          (⨆ x : D.val, exitMoment μ B p D.val x.val)) =
      ENNReal.ofReal (Real.rpow (firstDirichletEigenvalue (cube d)) p) *
        exitMoment μ B p (cube d) 0 := by
  sorry

end OMA.S_arxiv_2003_06867
