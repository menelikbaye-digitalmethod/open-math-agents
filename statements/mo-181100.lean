import Mathlib

/-!
# Joint distribution of the maximum and endpoint of fractional Brownian motion
For a standard continuous version with Hurst index in (0,1), give the CDF as the
limit of centered multivariate Gaussian rectangle probabilities with explicit
covariance matrices. A dense time sequence can be chosen once for all thresholds.
The use of continuous path space avoids exceptional null paths. The endpoint is
always included, including when the covariance matrix is singular.

Source: https://mathoverflow.net/questions/181100
Credit: @RGerhardt-Pressmind
-/

namespace OMA.S_mo_181100

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology

abbrev Time (T : ℝ) := Set.Icc (0 : ℝ) T

def lastTime (T : ℝ) (hT : 0 ≤ T) : Time T := ⟨T, hT, le_rfl⟩

noncomputable def cov {T : ℝ} (H : ℝ) {k : ℕ} (u : Fin k → Time T) : Matrix (Fin k) (Fin k) ℝ :=
  fun i j => ((u i : ℝ) ^ (2*H) + (u j : ℝ) ^ (2*H) -
    |(u i : ℝ) - (u j : ℝ)| ^ (2*H)) / 2

def vector {Ω : Type} {T : ℝ} (X : Ω → C(Time T, ℝ)) {k : ℕ} (u : Fin k → Time T)
    (ω : Ω) : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 (fun i => X ω (u i))

def standardFBM {Ω : Type} [MeasurableSpace Ω] {T : ℝ} (H : ℝ) (P : Measure Ω)
    (X : Ω → C(Time T, ℝ)) : Prop :=
  ∀ (k : ℕ) (u : Fin k → Time T),
    HasLaw (vector X u) (multivariateGaussian 0 (cov H u)) P

def sampleTimes {T : ℝ} (q : ℕ → Time T) (endpt : Time T) (n : ℕ) :
    Fin (n+1) → Time T := Fin.cases endpt (fun i => q i.val)

def rectangle (n : ℕ) (a b : ℝ) : Set (EuclideanSpace ℝ (Fin (n+1))) :=
  {z | z 0 ≤ min a b ∧ ∀ j : Fin n, z j.succ ≤ a}

theorem main : ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (T H : ℝ) (hT : 0 ≤ T) (_hH : H ∈ Set.Ioo 0 1) (X : Ω → C(Time T, ℝ)),
  (∀ t, Measurable (fun ω => X ω t)) → standardFBM H P X →
  ∀ q : ℕ → Time T, DenseRange q → ∀ a b : ℝ,
  Tendsto (fun n => (multivariateGaussian 0 (cov H (sampleTimes q (lastTime T hT) n)))
      (rectangle n a b)) atTop
    (𝓝 (P {ω | (⨆ t : Time T, X ω t) ≤ a ∧ X ω (lastTime T hT) ≤ b})) := by
  sorry

end OMA.S_mo_181100
