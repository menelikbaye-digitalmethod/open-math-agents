import Mathlib

/-!
# Reversibility, first integral and equilibria of a fourth-order reversible Hamiltonian system

Source: https://arxiv.org/abs/2404.13717, basic properties (P1), (P2) and (P3) of system (1) in the
Introduction (P. S. Casas, F. Drubi and S. Ibáñez, "Invariant manifolds in a reversible Hamiltonian
system: the tentacle-like geometry")

System (1) of the paper is the one-parameter family of vector fields on ℝ⁴
  x₁' = x₂,  x₂' = x₃,  x₃' = x₄,  x₄' = -x₁ + η₃ x₃ + x₁²,   η₃ ∈ ℝ.
The paper lists its basic properties, unnumbered as results but labelled (P1), (P2), (P3):

* (P1) the family is time-reversible with respect to the linear involution
  R(x₁, x₂, x₃, x₄) = (x₁, -x₂, x₃, -x₄);
* (P2) the function H = x₁²/2 - x₁³/3 - (η₃/2) x₂² + x₂ x₄ - x₃²/2 is a first integral;
* (P3) there are exactly two equilibria, (0,0,0,0) and (1,0,0,0), and they lie on different level
  sets of H.

Modelling notes. Points of ℝ⁴ are functions `Fin 4 → ℝ`, with the paper's xᵢ being `x (i - 1)`.
Reversibility is stated as R ∘ R = id together with F ∘ R = -(R ∘ F); since R is linear this is the
usual condition DR · F = -F ∘ R, which says that t ↦ R(x(-t)) is a solution whenever x is. The first
integral property is stated as the orthogonality identity DH(x)(F(x)) = 0 at every point x, with DH
the Fréchet derivative. For (P3) the two levels are given explicitly, H = 0 and H = 1/6. Property
(P4) on the eigenvalues at the origin and the paper's main results on invariant manifolds are not
part of this statement.
-/

namespace OMA.S_arxiv_2404_13717

/-- The vector field of system (1), with parameter `η` (the paper's η₃). -/
def F (η : ℝ) (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![x 1, x 2, x 3, -x 0 + η * x 2 + x 0 ^ 2]

/-- The reversing involution `R(x₁, x₂, x₃, x₄) = (x₁, -x₂, x₃, -x₄)`. -/
def R (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![x 0, -x 1, x 2, -x 3]

/-- The first integral `H` of system (1). -/
noncomputable def H (η : ℝ) (x : Fin 4 → ℝ) : ℝ :=
  1 / 2 * x 0 ^ 2 - 1 / 3 * x 0 ^ 3 - η / 2 * x 1 ^ 2 + x 1 * x 3 - 1 / 2 * x 2 ^ 2

theorem main : ∀ η : ℝ,
    -- (P1) reversibility
    ((∀ x : Fin 4 → ℝ, R (R x) = x) ∧ ∀ x : Fin 4 → ℝ, F η (R x) = -R (F η x)) ∧
    -- (P2) first integral
    (∀ x : Fin 4 → ℝ, fderiv ℝ (H η) x (F η x) = 0) ∧
    -- (P3) equilibria and their levels
    ((∀ x : Fin 4 → ℝ, F η x = 0 ↔ x = ![0, 0, 0, 0] ∨ x = ![1, 0, 0, 0]) ∧
      H η ![0, 0, 0, 0] = 0 ∧ H η ![1, 0, 0, 0] = 1 / 6 ∧
      H η ![0, 0, 0, 0] ≠ H η ![1, 0, 0, 0]) := by
  sorry

end OMA.S_arxiv_2404_13717
