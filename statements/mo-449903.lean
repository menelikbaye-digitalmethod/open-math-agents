import Mathlib

/-!
# Log Sobolev inequality for log concave perturbations of uniform measure

Source: https://mathoverflow.net/questions/449903
Let Omega be a convex bounded open set in R^n, let mu be the uniform probability measure
on Omega, and let d nu = (e^{-V} / Z) d mu where V is a convex function on Omega
(continuous on Omega since Omega is open and convex). Does nu satisfy a logarithmic
Sobolev inequality with the same constant as mu?
-/

open MeasureTheory

namespace OMA.S_mo_449903

noncomputable def unifMeasure {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    Measure (EuclideanSpace ℝ (Fin n)) :=
  (volume Ω)⁻¹ • volume.restrict Ω

noncomputable def logConcaveMeasure {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (V : EuclideanSpace ℝ (Fin n) → ℝ) : Measure (EuclideanSpace ℝ (Fin n)) :=
  let μ := unifMeasure Ω
  let Z := ∫ x, Real.exp (-V x) ∂μ
  μ.withDensity (fun x => ENNReal.ofReal (Real.exp (-V x) / Z))

noncomputable def entropy {n : ℕ} (ν : Measure (EuclideanSpace ℝ (Fin n)))
    (g : EuclideanSpace ℝ (Fin n) → ℝ) : ℝ :=
  (∫ x, g x * Real.log (g x) ∂ν) - (∫ x, g x ∂ν) * Real.log (∫ x, g x ∂ν)

def SatisfiesLSI {n : ℕ} (ν : Measure (EuclideanSpace ℝ (Fin n))) (c : ℝ) : Prop :=
  ∀ f : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ 1 f →
    entropy ν (fun x => (f x) ^ 2) ≤
      c * ∫ x, (∑ i : Fin n, (fderiv ℝ f x (WithLp.toLp 2 (Pi.single i 1))) ^ 2) ∂ν

theorem main :
    ∀ (n : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin n))),
      1 ≤ n → IsOpen Ω → Convex ℝ Ω → Bornology.IsBounded Ω → Ω.Nonempty →
      ∀ (V : EuclideanSpace ℝ (Fin n) → ℝ), ConvexOn ℝ Ω V → ContinuousOn V Ω →
      ∀ (c : ℝ), 0 < c →
        SatisfiesLSI (unifMeasure Ω) c → SatisfiesLSI (logConcaveMeasure Ω V) c := by
  sorry

end OMA.S_mo_449903
