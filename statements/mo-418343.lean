import Mathlib

/-!
# Weighted W^{2,p} estimates for the Laplacian

Source: https://mathoverflow.net/questions/418343

Question: Let `Ω` be a bounded smooth domain and `u ∈ W^{2,p}(Ω) ∩ H^1_0(Ω)` with `p ≥ 1`.
Given a smooth function `g`, with weighted norm `‖u‖_{L^p(Ω, |g|)} = (∫_Ω |u|^p |g| dx)^{1/p}`,
does the weighted elliptic estimate
`‖∇² u‖_{L^p(Ω, |g|)} ≤ C ‖Δ u‖_{L^p(Ω, |g|)}`
always hold for a constant `C` independent of `u`?

Answer formalized here: No. For every `p ≥ 1` on the bounded smooth open disk
`Ω = {x ∈ ℝ² | x₁² + x₂² < 4}`, there exists a smooth weight `g : ℝ × ℝ → ℝ` (strictly
positive on `ℝ² \ {0}`) such that no constant `C : ℝ` bounds the weighted `L^p` norm of the
Hessian `fderiv ℝ (fderiv ℝ u)` by `C` times the weighted `L^p` norm of the Laplacian
`Δ u` over all smooth functions `u : ℝ × ℝ → ℝ` vanishing on `∂Ω`.
-/

namespace OMA.S_mo_418343

open MeasureTheory

/-- The open disk of radius `2` in `ℝ²`. -/
def disk : Set (ℝ × ℝ) :=
  {x : ℝ × ℝ | x.1 ^ 2 + x.2 ^ 2 < 4}

/-- The Laplacian `∂₁₁ u + ∂₂₂ u` of a function `u : ℝ × ℝ → ℝ`, defined via its second
Fréchet derivative. -/
noncomputable def laplacian (u : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : ℝ :=
  fderiv ℝ (fderiv ℝ u) x (1, 0) (1, 0) + fderiv ℝ (fderiv ℝ u) x (0, 1) (0, 1)

/-- For every `p ≥ 1`, there exists a smooth weight `g` (strictly positive away from `0`) on
the open disk `disk` of radius `2` such that no constant `C` satisfies the weighted `L^p`
Hessian-vs-Laplacian inequality for all smooth functions `u` vanishing on the boundary of
`disk`. -/
theorem main :
    ∀ p : ℝ, 1 ≤ p →
      ∃ g : ℝ × ℝ → ℝ,
        ContDiff ℝ ⊤ g ∧ (∀ x : ℝ × ℝ, x ≠ 0 → 0 < g x) ∧
        ∀ C : ℝ, ∃ u : ℝ × ℝ → ℝ,
          ContDiff ℝ ⊤ u ∧
          (∀ x : ℝ × ℝ, x.1 ^ 2 + x.2 ^ 2 = 4 → u x = 0) ∧
          C * (∫ x in disk, |laplacian u x| ^ p * |g x|) ^ (1 / p) <
            (∫ x in disk, ‖fderiv ℝ (fderiv ℝ u) x‖ ^ p * |g x|) ^ (1 / p) := by
  sorry

end OMA.S_mo_418343
