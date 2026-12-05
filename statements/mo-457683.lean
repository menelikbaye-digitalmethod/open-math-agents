import Mathlib

/-!
# Is the global solution to this ODE bounded?

Source: https://mathoverflow.net/questions/457683
Credit: @MBMMurad

The question: consider `θ̇_i = -∑_{j=1}^n A_{ij} sin(θ_i - θ_j)`, `i ∈ {1, …, n}`, where `A` is the
adjacency matrix of a connected simple graph and `θ = (θ_1, …, θ_n) ∈ ℝⁿ`. "Is the global solution
to this ODE bounded? I.e. for any initial condition θ(0) ∈ ℝⁿ, can we or when can we conclude that
there exists a nonnegative M ∈ ℝ such that ‖θ(t)‖ ≤ M". No answer has been posted; in the comments
one user conjectures that unbounded examples exist.

Formalization notes:
* The graph is a connected `SimpleGraph (Fin n)` and `A` is its adjacency matrix
  `G.adjMatrix ℝ`.
* A global solution is a map `θ : ℝ → (Fin n → ℝ)` that satisfies the equation at every `t ≥ 0`
  (one-sided derivative at `t = 0`); its initial value `θ 0` is arbitrary.
* `main` is the affirmative answer: every such solution is bounded on `[0, ∞)`. All norms on `ℝⁿ`
  are equivalent, so Mathlib's sup norm is used.
-/

namespace OMA.S_mo_457683

/-- The right-hand side `(-∑_j A_{ij} sin(θ_i - θ_j))_i` of the equation. -/
noncomputable def field {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i => -∑ j, G.adjMatrix ℝ i j * Real.sin (x i - x j)

/-- Every global solution on `[0, ∞)` for a connected graph is bounded. -/
theorem main : ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], G.Connected →
    ∀ θ : ℝ → (Fin n → ℝ),
      (∀ t, 0 ≤ t → HasDerivWithinAt θ (field G (θ t)) (Set.Ici 0) t) →
        ∃ M : ℝ, ∀ t, 0 ≤ t → ‖θ t‖ ≤ M := by
  sorry

end OMA.S_mo_457683
