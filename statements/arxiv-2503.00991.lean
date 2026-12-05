import Mathlib

/-!
# Rotation identities for primitive-equation advection

Quyuan Lin, Rongchang Liu, and Vincent R. Martinez,
*Averaging principle for the stochastic primitive equations in the large rotation limit*,
Lemma A.4, including (A.1).
https://arxiv.org/abs/2503.00991

The pointwise identities use the values of the vector fields and their horizontal derivatives.
For (A.1), the horizontal divergences of the velocity and its perpendicular are functions of
the vertical coordinate, and the vector at height z is the vertical derivative of the velocity.
-/

namespace OMA.S_arxiv_2503_00991

def perpendicular (v : ℝ × ℝ) : ℝ × ℝ := (-v.2, v.1)

noncomputable def rotate (θ : ℝ) (v : ℝ × ℝ) : ℝ × ℝ :=
  (Real.cos θ * v.1 - Real.sin θ * v.2, Real.sin θ * v.1 + Real.cos θ * v.2)

def advect (u vx vy : ℝ × ℝ) : ℝ × ℝ := u.1 • vx + u.2 • vy

def divergence (ux uy : ℝ × ℝ) : ℝ := ux.1 + uy.2

noncomputable def verticalVelocity (div : ℝ → ℝ) (z : ℝ) : ℝ := -(∫ t in 0..z, div t)

theorem main :
    (∀ (α β : ℝ) (u vx vy : ℝ × ℝ),
      advect (rotate α u) (rotate β vx) (rotate β vy) =
        (1 / 2 : ℝ) • rotate (α + β)
          (advect u vx vy - advect (perpendicular u) (perpendicular vx) (perpendicular vy)) +
        (1 / 2 : ℝ) • rotate (β - α)
          (advect u vx vy + advect (perpendicular u) (perpendicular vx) (perpendicular vy))) ∧
    (∀ (α β : ℝ) (ux uy v : ℝ × ℝ),
      divergence (rotate α ux) (rotate α uy) • rotate β v =
        (1 / 2 : ℝ) • rotate (α + β)
          (divergence ux uy • v - divergence (perpendicular ux) (perpendicular uy) • perpendicular v) +
        (1 / 2 : ℝ) • rotate (β - α)
          (divergence ux uy • v + divergence (perpendicular ux) (perpendicular uy) • perpendicular v)) ∧
    (∀ (α z : ℝ) (d dp : ℝ → ℝ) (vz : ℝ × ℝ),
      IntervalIntegrable d MeasureTheory.volume 0 z → IntervalIntegrable dp MeasureTheory.volume 0 z →
      verticalVelocity (fun t => Real.cos α * d t - Real.sin α * dp t) z • vz =
        (1 / 2 : ℝ) • rotate (-α)
          (verticalVelocity d z • vz - verticalVelocity dp z • perpendicular vz) +
        (1 / 2 : ℝ) • rotate α
          (verticalVelocity d z • vz + verticalVelocity dp z • perpendicular vz)) := by
  sorry

end OMA.S_arxiv_2503_00991
