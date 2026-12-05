import Mathlib

namespace OMA.S_mo_325679

open MeasureTheory ProbabilityTheory

noncomputable def quad {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, S⁻¹ i j * (x i * x j)

def bound {n : ℕ} (T : Matrix (Fin n) (Fin n) ℝ) : ℝ := ∑ i, ∑ j, |T i j|

/-- One fair bit switches a uniform sign vector on or off. -/
def sample {n : ℕ} (on : Bool) (s : Fin n → Bool) (i : Fin n) : ℝ :=
  if on then (if s i then 1 else -1) else 0

noncomputable def avg {n : ℕ} (f : Bool → (Fin n → Bool) → ℝ) : ℝ :=
  (∑ b, ∑ s, f b s) / (2 * 2 ^ n)

theorem main :
    (∀ (n : ℕ) (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (X : Fin n → Ω → ℝ) (S : Matrix (Fin n) (Fin n) ℝ), S.PosDef →
      (∀ i, AEMeasurable (X i) μ) → (∀ᵐ w ∂μ, ∀ i, |X i w| ≤ 1) →
      (∀ i, ∫ w, X i w ∂μ = 0) → (∀ i j, covariance (X i) (X j) μ = S i j) →
      ∀ t : ℝ, 0 < t →
        μ {w | t ≤ |quad S (fun i => X i w) - n|} ≤
          ENNReal.ofReal ((bound S⁻¹ - n) * n / t ^ 2)) ∧
    (∀ n : ℕ, let S : Matrix (Fin n) (Fin n) ℝ := (2 : ℝ)⁻¹ • 1
      (∀ b s (i : Fin n), |sample b s i| ≤ 1) ∧ (∀ i, avg (n := n) (fun b s => sample b s i) = 0) ∧
      (∀ i j : Fin n, avg (fun b s => sample b s i * sample b s j) = S i j) ∧
      ∀ b s, |quad S (sample b s) - n| = n) := by
  sorry

end OMA.S_mo_325679
