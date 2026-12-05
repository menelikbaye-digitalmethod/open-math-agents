import Mathlib

/-!
# Cubic spline of a two-variable function

Source: https://mathoverflow.net/questions/9311
Credit: @marcusbuffett

Run the univariate spline algorithm on the cardinal data for each
axis. For arbitrary data on the rectangular grid, the tensor-product
formula interpolates the data, is twice continuously differentiable,
and has a bicubic polynomial on every grid rectangle.
-/

open scoped BigOperators ContDiff

namespace OMA.S_mo_9311

def CubicPieces {m : ℕ} (x : Fin m → ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ i i' : Fin m, i'.val = i.val + 1 →
    ∃ a : Fin 4 → ℝ, ∀ t ∈ Set.Icc (x i) (x i'), f t = ∑ r, a r * t ^ r.val

def CardinalSplines {m : ℕ} (x : Fin m → ℝ) (B : Fin m → ℝ → ℝ) : Prop :=
  (∀ i j, B i (x j) = if i = j then 1 else 0) ∧
    ∀ i, ContDiff ℝ 2 (B i) ∧ CubicPieces x (B i)

def interpolate {m n : ℕ} (B : Fin m → ℝ → ℝ) (C : Fin n → ℝ → ℝ)
    (data : Fin m → Fin n → ℝ) (z : ℝ × ℝ) : ℝ :=
  ∑ i, ∑ j, data i j * (B i z.1 * C j z.2)

theorem main : ∀ (m n : ℕ) (x : Fin m → ℝ) (y : Fin n → ℝ)
    (B : Fin m → ℝ → ℝ) (C : Fin n → ℝ → ℝ) (data : Fin m → Fin n → ℝ),
    CardinalSplines x B → CardinalSplines y C →
      (∀ i j, interpolate B C data (x i, y j) = data i j) ∧
      ContDiff ℝ 2 (interpolate B C data) ∧
      (∀ (i i' : Fin m) (j j' : Fin n), i'.val = i.val + 1 → j'.val = j.val + 1 →
        ∃ a : Fin 4 → Fin 4 → ℝ, ∀ u ∈ Set.Icc (x i) (x i'),
          ∀ v ∈ Set.Icc (y j) (y j'), interpolate B C data (u, v) =
            ∑ r, ∑ s, a r s * (u ^ r.val * v ^ s.val)) := by
  sorry

end OMA.S_mo_9311
