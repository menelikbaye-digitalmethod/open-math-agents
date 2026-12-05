import Mathlib

/-!
# Deterministic unisolvence for unsymmetric thin-plate spline Kansa collocation

Source: https://arxiv.org/abs/2403.06646v2
Credit: @marcusbuffett

The open question in the introduction asks for sufficient geometric conditions on the
centers. Here every center has a unique farthest center, and these farthest centers
form a permutation. Each farthest distance is less than one. These conditions imply
unisolvence for all sufficiently high thin-plate spline orders, without random sampling.
The center index includes both interior and boundary centers, with the Boolean
selecting the Laplacian rows in equations (7)–(8).
-/

namespace OMA.S_arxiv_2403_06646

def distanceSquared (x y : ℝ × ℝ) : ℝ :=
  (x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2

/-- The thin-plate spline matrix of order `k + 2`, with the radial kernels expressed
using squared distance. Both formulas also give the prescribed zero at the center. -/
noncomputable def kansa {N : ℕ} (interior : Fin N → Bool)
    (centers : Fin N → ℝ × ℝ) (k : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  fun i j =>
    let d := distanceSquared (centers i) (centers j)
    let ν : ℝ := (k : ℝ) + 2
    if interior i then
      4 * ν ^ 2 * d ^ (k + 1) * (Real.log d / 2 + ν⁻¹)
    else
      d ^ (k + 2) * (Real.log d / 2)

theorem main :
    ∀ {N : ℕ} (interior : Fin N → Bool) (centers : Fin N → ℝ × ℝ)
      (farthest : Equiv.Perm (Fin N)),
      (∀ i, 0 < distanceSquared (centers i) (centers (farthest i))) →
      (∀ i, distanceSquared (centers i) (centers (farthest i)) < 1) →
      (∀ i j, j ≠ farthest i →
        distanceSquared (centers i) (centers j) <
          distanceSquared (centers i) (centers (farthest i))) →
      ∀ᶠ k : ℕ in Filter.atTop, (kansa interior centers k).det ≠ 0 := by
  sorry

end OMA.S_arxiv_2403_06646
