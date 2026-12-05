import Mathlib
/-! # Well-definedness on C₀∞(ℝⁿ)
Source: https://mathoverflow.net/questions/235791
We use the quadratic mean oscillation characterization of BMO (equivalent
to the usual characterization by John–Nirenberg). The operator can be any
bounded linear operator on L²; the kernel is not needed. Local integrability
means the commutator also defines a distribution.
-/
open MeasureTheory Set Metric
namespace OMA.S_mo_235791
abbrev X (n : ℕ) := EuclideanSpace ℝ (Fin n)
noncomputable def ballMean {n : ℕ} (b : X n → ℝ) (x : X n) (r : ℝ) : ℝ :=
  (volume (ball x r)).toReal⁻¹ * ∫ y in ball x r, b y
def BMO {n : ℕ} (b : X n → ℝ) : Prop :=
  AEStronglyMeasurable b volume ∧ ∃ C : ℝ, ∀ (x : X n) (r : ℝ), 0 < r →
    (∫⁻ y in ball x r, ‖b y - ballMean b x r‖ₑ ^ (2 : ℝ) ∂volume)
      ≤ ENNReal.ofReal (C ^ 2) * volume (ball x r)
theorem main : ∀ {n : ℕ} (T : Lp ℝ 2 (volume : Measure (X n)) →L[ℝ]
    Lp ℝ 2 (volume : Measure (X n))) (b f : X n → ℝ),
    BMO b → ContDiff ℝ (⊤ : ℕ∞) f → HasCompactSupport f →
    ∃ (hf : MemLp f 2 volume) (hbf : MemLp (fun x ↦ b x * f x) 2 volume),
      LocallyIntegrable (fun x ↦ b x * (T (hf.toLp f)) x -
        (T (hbf.toLp (fun y ↦ b y * f y))) x) volume := by sorry
end OMA.S_mo_235791
