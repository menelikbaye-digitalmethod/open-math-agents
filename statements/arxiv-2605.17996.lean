import Mathlib

namespace OMA.S_arxiv_2605_17996

abbrev Space (n : ℕ) := EuclideanSpace ℂ (Fin n)

/-- Theorem 2, equations (16)–(19), of arXiv:2605.17996. An orthogonal
projector P represents the span of the fixed full-rank frame. X and Y solve
the full and Galerkin-projected Schrödinger equations, respectively. -/
theorem main : ∀ (n m : ℕ) (H P : Space n →L[ℂ] Space n)
    (R : Space n →L[ℂ] Space m) (X Y : ℝ → Space n) (u : ℝ → Space m)
    (ε : ℝ → ℝ) (T : ℝ), 0 ≤ T → IsSelfAdjoint H → IsSelfAdjoint P → P * P = P →
    Y 0 = P (X 0) →
    (∀ s ∈ Set.Icc 0 T, HasDerivAt X ((-Complex.I) • H (X s)) s) →
    (∀ s ∈ Set.Icc 0 T, HasDerivAt Y ((-Complex.I) • P (H (Y s))) s) →
    (∀ s ∈ Set.Icc 0 T, ‖u s - R (X s)‖ ≤ ε s) →
    ∀ t ∈ Set.Icc 0 T,
      let δ := ‖X 0 - P (X 0)‖ + ∫ s in (0:ℝ)..t, ‖H (Y s) - P (H (Y s))‖
      ‖X t - Y t‖ ≤ δ ∧ ‖u t - R (Y t)‖ ≤ ε t + ‖R‖ * δ := by sorry

end OMA.S_arxiv_2605_17996
