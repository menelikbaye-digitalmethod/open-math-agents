import Mathlib

/-!
# First integrals for the four cubic centers and the linear center

Sonia Isabel Renteria Alva and Pedro Iván Suárez Navarro,
*Crossing limit cycles of discontinuous piecewise differential systems
with Pleshkan’s isochronous centers*, first integrals in equations (3) and (4).
https://arxiv.org/abs/2605.05010

Each displayed rational first integral has zero derivative along its
canonical cubic vector field wherever its denominator is nonzero.
The displayed quadratic first integral has zero derivative along the
canonical linear center on the whole plane.
-/

namespace OMA.S_arxiv_2605_05010

def firstIntegral (H P Q : ℝ → ℝ → ℝ) (domain : ℝ → ℝ → Prop) : Prop :=
  ∀ (x y : ℝ → ℝ) (t : ℝ), domain (x t) (y t) →
    HasDerivAt x (P (x t) (y t)) t →
    HasDerivAt y (Q (x t) (y t)) t →
    HasDerivAt (fun u ↦ H (x u) (y u)) 0 t

theorem main :
    firstIntegral (fun x y ↦ (x ^ 2 + y ^ 2) / (1 + 2 * x * y))
      (fun x y ↦ -y + x ^ 3 - x * y ^ 2) (fun x y ↦ x + x ^ 2 * y - y ^ 3)
      (fun x y ↦ 1 + 2 * x * y ≠ 0) ∧
    firstIntegral (fun x y ↦ (x ^ 2 + y ^ 2) ^ 2 / (1 + 4 * x * y))
      (fun x y ↦ -y + x ^ 3 - 3 * x * y ^ 2) (fun x y ↦ x + 3 * x ^ 2 * y - y ^ 3)
      (fun x y ↦ 1 + 4 * x * y ≠ 0) ∧
    firstIntegral (fun x y ↦ (x ^ 2 + y ^ 2 - 4 * x ^ 4 + 4 * x ^ 6) / (-1 + 3 * x ^ 2) ^ 3)
      (fun x y ↦ -y + 3 * x ^ 2 * y) (fun x y ↦ x - 2 * x ^ 3 + 9 * x * y ^ 2)
      (fun x _ ↦ -1 + 3 * x ^ 2 ≠ 0) ∧
    firstIntegral (fun x y ↦ (x ^ 2 + y ^ 2 + 4 * x ^ 4 + 4 * x ^ 6) / (1 + 3 * x ^ 2) ^ 3)
      (fun x y ↦ -y - 3 * x ^ 2 * y) (fun x y ↦ x + 2 * x ^ 3 - 9 * x * y ^ 2)
      (fun _ _ ↦ True) ∧
    ∀ (A B C D ω : ℝ), 0 < D → 0 < ω →
      firstIntegral (fun x y ↦ 4 * (D * x + A * y) ^ 2 + 8 * D * (C * x - B * y) + y ^ 2 * ω ^ 2)
        (fun x y ↦ -A * x - (4 * A ^ 2 + ω ^ 2) / (4 * D) * y + B)
        (fun x y ↦ D * x + A * y + C) (fun _ _ ↦ True) := by
  sorry

end OMA.S_arxiv_2605_05010
