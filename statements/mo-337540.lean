import Mathlib

/-!
# MathOverflow 337540: Is an orthogonal projection of a Lipschitz domain still a Lipschitz domain?

Source: https://mathoverflow.net/questions/337540
Credit: @YevhenDiachenko0

For a Lipschitz domain `X ⊆ ℝ^n` and a matrix `W ∈ ℝ^(n×k)`, `2 < k < n`, with orthonormal columns,
the question asks whether the projection `Y = Wᵀ X = {Wᵀ x | x ∈ X}` is again a Lipschitz domain.
Conventions:
* Dimensions are written `n + 1` and `k + 1` so that the last coordinate can be split off; the
  hypotheses `2 < k + 1` and `k + 1 < n + 1` are the question's `2 < k < n`.
* A Lipschitz domain is an open connected set (the standard meaning of domain) satisfying the
  boundary condition written in the question: for every boundary point `x` there are `r > 0`, a
  Lipschitz `F : ℝ^m → ℝ` and an orthogonal change of coordinates `Q` (a linear isometry, covering
  rotations and relabelings of coordinates) with
  `X ∩ B_r(x) = {x' | F(x'_1, ..., x'_m) < x'_(m+1)} ∩ B_r(x)`, where `x' = Q x`.
* Orthonormal columns: `Wᵀ W = 1`. Euclidean norms throughout (`EuclideanSpace`).
-/

namespace OMA.S_mo_337540

/-- `X ⊆ ℝ^(m+1)` is a Lipschitz domain: an open connected set such that near every boundary point
`x`, after an orthogonal change of coordinates `Q` (rotations and relabelings of coordinates), the
set coincides inside a ball `B_r(x)` with the region `{F(x'_1, ..., x'_m) < x'_(m+1)}` above the
graph of a Lipschitz function `F : ℝ^m → ℝ`. -/
def IsLipschitzDomain {m : ℕ} (X : Set (EuclideanSpace ℝ (Fin (m + 1)))) : Prop :=
  IsOpen X ∧ IsConnected X ∧
  ∀ x ∈ frontier X, ∃ r : ℝ, 0 < r ∧ ∃ (F : EuclideanSpace ℝ (Fin m) → ℝ) (K : NNReal),
    LipschitzWith K F ∧
    ∃ Q : EuclideanSpace ℝ (Fin (m + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (m + 1)),
      X ∩ Metric.ball x r =
        {y | F (WithLp.toLp 2 fun i : Fin m => Q y i.castSucc) < Q y (Fin.last m)} ∩
          Metric.ball x r

theorem main : ∀ (n k : ℕ), 2 < k + 1 → k + 1 < n + 1 →
    ∀ X : Set (EuclideanSpace ℝ (Fin (n + 1))), IsLipschitzDomain X →
    ∀ W : Matrix (Fin (n + 1)) (Fin (k + 1)) ℝ, W.transpose * W = 1 →
      IsLipschitzDomain ((fun x : EuclideanSpace ℝ (Fin (n + 1)) =>
        (WithLp.toLp 2 (W.transpose.mulVec (WithLp.ofLp x)) : EuclideanSpace ℝ (Fin (k + 1)))) ''
          X) := by
  sorry

end OMA.S_mo_337540
