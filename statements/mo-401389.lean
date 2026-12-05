import Mathlib

/-! Source: https://mathoverflow.net/questions/401389 -/

namespace OMA.S_mo_401389

/-- The physicists' Hermite polynomials, evaluated at a real argument. -/
def hermite : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, x => 2 * x
  | n + 2, x => 2 * x * hermite (n + 1) x - 2 * (n + 1 : ℕ) * hermite n x

/-- The Hermite Christoffel–Darboux kernel with its diagonal value filled in. -/
noncomputable def boundary (n : ℕ) (x y : ℝ) : ℝ :=
  if x = y then
    ((n + 1 : ℕ) * hermite n x ^ 2 - n * hermite (n - 1) x * hermite (n + 1) x) /
      (2 ^ n * n.factorial)
  else
    (hermite (n + 1) x * hermite n y - hermite n x * hermite (n + 1) y) /
      (2 ^ (n + 1) * n.factorial * (x - y))

/-- A finite weighted Christoffel–Darboux formula for the Hermite kernel. -/
theorem main : ∀ (N : ℕ) (x y t : ℝ),
    (∑ n ∈ Finset.range (N + 1),
        t ^ n * hermite n x * hermite n y / (2 ^ n * n.factorial)) =
      t ^ N * boundary N x y +
        (1 - t) * ∑ n ∈ Finset.range N, t ^ n * boundary n x y := by sorry

end OMA.S_mo_401389
