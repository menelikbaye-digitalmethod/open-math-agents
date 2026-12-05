import Mathlib

namespace OMA.S_arxiv_2610_06141

noncomputable def projectionConstant {N : ℕ} (V : Submodule ℝ (Fin N → ℝ)) : ℝ :=
  sInf {r : ℝ | ∃ P : (Fin N → ℝ) →L[ℝ] V,
    (∀ v : V, P (v : Fin N → ℝ) = v) ∧ ‖P‖ = r}

noncomputable def distanceToSupSpace {N : ℕ} (V : Submodule ℝ (Fin N → ℝ)) : ℝ :=
  sInf {r : ℝ | ∃ T : V ≃L[ℝ] (Fin (Module.finrank ℝ V) → ℝ),
    ‖T.toContinuousLinearMap‖ * ‖T.symm.toContinuousLinearMap‖ = r}

/-- Conjecture 1.1 on the projection constant and Banach–Mazur distance. -/
theorem main :
    ∀ (N : ℕ) (V : Submodule ℝ (Fin N → ℝ)), V ≠ ⊥ →
      let lam := projectionConstant V
      lam < (4 / 3 : ℝ) → distanceToSupSpace V ≤ lam / (4 - 3 * lam) := by
  sorry

end OMA.S_arxiv_2610_06141
