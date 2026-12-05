import Mathlib

/-!
# A sufficient condition for invertibility of a sampling matrix

Source: https://mathoverflow.net/questions/422139 (sqrt6, CC BY-SA 4.0)

For an N by N grid with nonzero steps in both directions, it suffices for the
sampled function to be a polynomial in the product of the two coordinates
with nonzero coefficients in degrees zero through N - 1.
-/

namespace OMA.S_mo_422139

def grid {n : ℕ} (start step : ℝ) (i : Fin n) : ℝ :=
  start + ((i.val : ℝ) + 1) * step

theorem main : ∀ (n : ℕ) (f : ℝ × ℝ → ℂ) (a b dx dy : ℝ),
    dx ≠ 0 → dy ≠ 0 → ∀ c : Fin n → ℂ, (∀ k, c k ≠ 0) →
    (∀ x y : ℝ, f (x, y) = ∑ k : Fin n, c k * ((x : ℂ) * (y : ℂ)) ^ k.val) →
    IsUnit (Matrix.of (fun i j : Fin n => f (grid a dx i, grid b dy j))) := by
  sorry

end OMA.S_mo_422139
