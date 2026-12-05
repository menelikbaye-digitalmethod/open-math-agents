import Mathlib

namespace OMA.S_arxiv_2609_30235

open Filter
open scoped Topology

private noncomputable def omega : ℂ :=
  Complex.exp (((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I)

/-- The gasket centered at the origin, using addresses in the three
contractions with fixed points `1`, `omega`, and `omega ^ 2`. -/
private noncomputable def gasket : Set ℂ :=
  Set.range fun address : ℕ → Fin 3 =>
    ∑' n : ℕ, omega ^ (address n).val / (2 : ℂ) ^ (n + 1)

private noncomputable def rotationFactor (theta : ℝ) : ℂ :=
  Complex.exp ((theta : ℂ) * Complex.I)

/-- The minimum number of closed balls of radius `2 ^ (-k)` covering `S`. -/
private noncomputable def dyadicCoverCount (S : Set ℂ) (k : ℕ) : ℕ :=
  sInf {m | ∃ centers : Fin m → ℂ,
    S ⊆ ⋃ i, Metric.closedBall (centers i) (1 / (2 : ℝ) ^ k)}

/-- Neroli, arXiv:2609.30235, Conjecture 4.1
(https://arxiv.org/abs/2609.30235).
At every nonresonant angle, the Hausdorff and box dimensions of the
intersection with the rotated gasket equal twice the gasket's Hausdorff
dimension minus two. The limit of the dyadic covering exponents asserts
the existence and value of the box dimension. -/
theorem main :
    ∀ theta ∈ Set.Icc 0 (Real.pi / 3),
      (¬ ∃ a b : ℚ, rotationFactor theta = (a : ℂ) + (b : ℂ) * omega) →
      let overlap := gasket ∩ (fun z => rotationFactor theta * z) '' gasket
      let target := 2 * (dimH gasket).toReal - 2
      dimH overlap = ENNReal.ofReal target ∧
        Tendsto (fun k : ℕ => Real.log (dyadicCoverCount overlap k : ℝ) /
          ((k : ℝ) * Real.log 2)) atTop (𝓝 target) := by
  sorry

end OMA.S_arxiv_2609_30235
