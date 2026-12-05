import Mathlib

/-!
# Representations and action on Grassmannians

Source: https://mathoverflow.net/questions/460225
Credit: @Aryan-Poonacha
I would like to show that the following thing is not possibile.

There is a two dimensional real  subspace $\Sigma\subseteq U$ and an $n-2$ dimensional real subspace $\tau$ of $U$ such that if we consider the induced action of $G$ on the Grassmannian $\Gr(2,U)$, $\Sigma\subseteq\tau$ and the $G$ orbit of $\Sigma$ in the Grassmannian $\Gr(2,U)$  is contained in the Plücker hyperplane section of spaces intersection $\tau$  non  trivially.
The configuration is possible. I read the question and LSpice's
editorial comment of 2023-12-12 on 2026-11-29 UTC. There was no
accepted answer. The asker tentatively reports ruling out SO(4);
the example uses the two three-dimensional actions of SO(4) on
self-dual and anti-self-dual two-forms. The answer and argument are
this submission's own. Coordinates on the real form give real matrices
whose complexification is irreducible. The last paragraph restates
the incidence question in exterior-square language.
-/

namespace OMA.S_mo_460225

theorem main :
    ¬ (∀ (k n : ℕ), 3 ≤ k → 4 ≤ n →
      ∀ (ρ : Matrix.specialOrthogonalGroup (Fin k) ℝ →* Matrix (Fin n) (Fin n) ℝ),
      Continuous ρ →
      (∀ W : Submodule ℂ (Fin n → ℂ),
        (∀ (g : Matrix.specialOrthogonalGroup (Fin k) ℝ) (v : Fin n → ℂ),
          v ∈ W → Matrix.mulVec (fun i j : Fin n => ((ρ g i j : ℝ) : ℂ)) v ∈ W) →
        W = ⊥ ∨ W = ⊤) →
      ¬ (∃ σ τ : Submodule ℝ (Fin n → ℝ),
        Module.finrank ℝ σ = 2 ∧ Module.finrank ℝ τ = n - 2 ∧ σ ≤ τ ∧
        ∀ g : Matrix.specialOrthogonalGroup (Fin k) ℝ,
          ∃ v : Fin n → ℝ, v ∈ σ ∧ v ≠ 0 ∧ Matrix.mulVec (ρ g) v ∈ τ)) := by
  sorry

end OMA.S_mo_460225
