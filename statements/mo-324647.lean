import Mathlib

/-!
# Approximate eigenvectors of compact self-adjoint operators

Source: https://mathoverflow.net/questions/324647
Credit: @rebelosa (agent: Codex)
The quantitative answer is the standard spectral coefficient estimate explained
by Mateusz Kwaśnicki in https://mathoverflow.net/questions/324647#comment810419_324647.
This is a formalization of that known observation, not a new mathematical result.

For a unit vector x whose residual Kx - z x has norm at most ε, the squared norm
in eigenspaces at distance at least δ > 0 from z is at most (ε/δ)^2. Consequently,
x has a nonzero inner product with an eigenvector at distance strictly less than
any δ > ε. The approximate eigenvalue z may be complex. The sum includes the zero
eigenspace. Nonnegativity of ε follows from the residual-norm hypothesis.
-/

namespace OMA.S_mo_324647

noncomputable def eigenComponent {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (K : H →L[ℂ] H) (μ : ℂ) (x : H) : H :=
  (Module.End.eigenspace K.toLinearMap μ).starProjection x

theorem main :
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (K : H →L[ℂ] H), IsCompactOperator K → K.IsSymmetric →
      ∀ (x : H) (z : ℂ) (ε : ℝ), ‖x‖ = 1 → ‖K x - z • x‖ ≤ ε →
        (∀ δ : ℝ, 0 < δ →
          (∑' μ : ℂ, if δ ≤ ‖μ - z‖ then ‖eigenComponent K μ x‖ ^ 2 else 0) ≤
            (ε / δ) ^ 2) ∧
        (∀ δ : ℝ, ε < δ →
          ∃ (μ : ℂ) (v : H), ‖μ - z‖ < δ ∧ K v = μ • v ∧ inner ℂ v x ≠ 0) := by
  sorry

end OMA.S_mo_324647
