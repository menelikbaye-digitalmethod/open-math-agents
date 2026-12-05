import Mathlib

namespace OMA.S_arxiv_2002_01884

open MeasureTheory ProbabilityTheory Set Filter Topology

noncomputable def median (μ : Measure ℝ) : ℝ :=
  sInf {x : ℝ | 1 / 2 ≤ μ.real (Iic x)}

noncomputable def linearGamma (k a b : ℝ) : Measure ℝ :=
  ((gammaMeasure k 1).prod (gammaMeasure k 1)).map
    (fun p : ℝ × ℝ => a * p.1 + b * p.2)

noncomputable def vgMedian (r θ σ : ℝ) : ℝ :=
  let t := Real.sqrt (θ ^ 2 + σ ^ 2)
  median (linearGamma (r / 2) (t + θ) (θ - t))

noncomputable def mcKayMedian (m φ c : ℝ) : ℝ :=
  median (linearGamma (m + 1 / 2) (φ * (c - 1) / c) (φ * (c + 1) / c))

theorem main :
    (∀ r θ : ℝ, 0 < r → 0 < θ →
      StrictAntiOn (vgMedian r θ) (Ioi 0) ∧
      Tendsto (vgMedian r θ) atTop (𝓝 (if 1 < r then (r - 1) * θ else 0)) ∧
      ∀ σ : ℝ, 0 < σ →
        vgMedian r θ σ < median (gammaMeasure (r / 2) (2 * θ)⁻¹) ∧
        (r - 1) * θ < vgMedian r θ σ ∧
        vgMedian r θ σ < r * θ * Real.exp (-2 / (3 * r)) ∧
        r * θ * Real.exp (-2 / (3 * r)) < (r - 2 / 3 + 2 / (9 * r)) * θ ∧
        (2 ≤ r → vgMedian r θ σ ≤ (r + 2 * Real.log 2 - 2) * θ)) ∧
    (∀ m φ : ℝ, -(1 / 2) < m → 0 < φ →
      StrictMonoOn (mcKayMedian m φ) (Ioi 1) ∧
      ∀ c : ℝ, 1 < c →
        let z := mcKayMedian m φ c
        let k := 2 * m + 1
        median (gammaMeasure (m + 1 / 2) (2 * φ)⁻¹) < z ∧
        z < median (gammaMeasure k φ⁻¹) ∧
        (k - Real.log 2) * φ < k * φ * Real.exp (-Real.log 2 / k) ∧
        k * φ * Real.exp (-Real.log 2 / k) < z ∧
        z < k * φ * Real.exp (-1 / (3 * k)) ∧
        k * φ * Real.exp (-1 / (3 * k)) < (2 * m + 2 / 3 + 1 / (18 * k)) * φ ∧
        (1 / 2 ≤ m → (2 * m + 1 / 3) * φ < z ∧ z ≤ (2 * m + Real.log 2) * φ)) := by sorry

end OMA.S_arxiv_2002_01884
