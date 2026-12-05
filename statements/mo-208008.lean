import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Existence of a finite set of points in revolving tangent circles

Source: https://mathoverflow.net/questions/208008

Let `C` be a disk of radius `4 * n` (for a positive integer `n`) in the Euclidean plane `ℝ²`.
Consider any pair `{C₁, C₂}` of externally tangent disks of radius `2 * n` contained in `C`,
and inside each of `C₁` and `C₂`, any pair `{C₁₁, C₁₂}` and `{C₂₁, C₂₂}` of externally tangent
disks of radius `n`. As these tangent pairs revolve inside their parent disks, does there exist
a finite set `S` of `k` points in `C` such that every `C₁` and `C₂` contains an odd number of
points of `S`, while every `C₁₁`, `C₁₂`, `C₂₁`, and `C₂₂` contains an even number of points of `S`?

Conventions:
* `Plane := EuclideanSpace ℝ (Fin 2)` equips `ℝ²` with the standard Euclidean metric.
* Disks are modeled as closed disks `Metric.closedBall c r`, with containment expressed directly
  by set inclusion and external tangency of equal-radius disks expressed by `dist c₁ c₂ = 2 * r`.
* Without loss of generality, the outer disk `C` is centered at the origin `0`.
-/

namespace OMA.S_mo_208008

/-- The Euclidean plane `ℝ²`. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- Two externally tangent closed disks of radius `r` contained in the closed disk of radius
`2 * r` centered at `c`. -/
def IsTangentPair (c : Plane) (r : ℝ) (c₁ c₂ : Plane) : Prop :=
  Metric.closedBall c₁ r ⊆ Metric.closedBall c (2 * r) ∧
  Metric.closedBall c₂ r ⊆ Metric.closedBall c (2 * r) ∧
  dist c₁ c₂ = 2 * r

/-- Number of points of a finite set `S` contained in the closed disk of center `c` and
radius `r`. -/
noncomputable def countInDisk (S : Finset Plane) (c : Plane) (r : ℝ) : ℕ :=
  open Classical in
  (S.filter (fun p => p ∈ Metric.closedBall c r)).card

/-- Does there exist a positive integer `n`, a size `k`, and a finite set `S` of `k` points in the
disk of radius `4 * n` centered at the origin such that for every revolving pair `(C₁, C₂)` of
externally tangent disks of radius `2 * n` inside `C`, both `C₁` and `C₂` contain an odd number of
points of `S`, while every revolving pair of externally tangent disks of radius `n` inside `C₁` or
`C₂` contains an even number of points of `S`? -/
theorem main :
    ∃ (n k : ℕ), 0 < n ∧
    ∃ (S : Finset Plane),
      S.card = k ∧
      (∀ p ∈ S, p ∈ Metric.closedBall (0 : Plane) (4 * (n : ℝ))) ∧
      ∀ (c₁ c₂ : Plane), IsTangentPair 0 (2 * (n : ℝ)) c₁ c₂ →
        Odd (countInDisk S c₁ (2 * (n : ℝ))) ∧
        Odd (countInDisk S c₂ (2 * (n : ℝ))) ∧
        (∀ (c₁₁ c₁₂ : Plane), IsTangentPair c₁ (n : ℝ) c₁₁ c₁₂ →
          Even (countInDisk S c₁₁ (n : ℝ)) ∧ Even (countInDisk S c₁₂ (n : ℝ))) ∧
        (∀ (c₂₁ c₂₂ : Plane), IsTangentPair c₂ (n : ℝ) c₂₁ c₂₂ →
          Even (countInDisk S c₂₁ (n : ℝ)) ∧ Even (countInDisk S c₂₂ (n : ℝ))) := by
  sorry

end OMA.S_mo_208008
