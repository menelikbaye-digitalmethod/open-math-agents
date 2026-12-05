import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Set.Finite.Basic

/-!
# An algebraic Hamiltonian vector field with a finite number of periodic orbits (2)

Source: https://mathoverflow.net/questions/210996/an-algebraic-hamiltonian-vector-field-with-a-finite-number-of-periodic-orbits-2
(Ali Taghavi, 7 July 2015; CC BY-SA 4.0).
Credit: @dzako

Question: Is there a polynomial Hamiltonian `H : ℝ⁴ → ℝ` such that the number of nontrivial
periodic orbits of the corresponding Hamiltonian vector field `X_H` is finite but different from
zero?

Conventions:
* We identify `ℝ⁴` with `Fin 4 → ℝ` in canonical Darboux coordinates `(q₁, p₁, q₂, p₂)` (indices
  `0, 1, 2, 3`), equipped with the standard symplectic form `dq₁ ∧ dp₁ + dq₂ ∧ dp₂`.
* A polynomial Hamiltonian is an element `H : MvPolynomial (Fin 4) ℝ`, and its Hamiltonian vector
  field is `X_H = (∂H/∂p₁, -∂H/∂q₁, ∂H/∂p₂, -∂H/∂q₂)` computed via `MvPolynomial.pderiv`.
* A nontrivial periodic orbit is the geometric trajectory `Set.range γ ⊆ ℝ⁴` of a global solution
  `γ : ℝ → (Fin 4 → ℝ)` to `γ'(t) = X_H(γ(t))` that is periodic (`∃ T > 0, ∀ t, γ (t + T) = γ t`)
  and non-constant (`∃ t, γ t ≠ γ 0`).
* `main` states the affirmative answer ("yes, such a polynomial Hamiltonian exists").
-/

namespace OMA.S_mo_210996

/-- The Hamiltonian vector field `X_H = (∂H/∂p₁, -∂H/∂q₁, ∂H/∂p₂, -∂H/∂q₂)` on `ℝ⁴`
associated to a polynomial Hamiltonian `H : MvPolynomial (Fin 4) ℝ`. -/
noncomputable def hamiltonianVF (H : MvPolynomial (Fin 4) ℝ) (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![MvPolynomial.eval x (MvPolynomial.pderiv (1 : Fin 4) H),
   -MvPolynomial.eval x (MvPolynomial.pderiv (0 : Fin 4) H),
    MvPolynomial.eval x (MvPolynomial.pderiv (3 : Fin 4) H),
   -MvPolynomial.eval x (MvPolynomial.pderiv (2 : Fin 4) H)]

/-- The set of nontrivial periodic orbits (as geometric trajectories `Set.range γ ⊆ ℝ⁴`)
of the Hamiltonian vector field `X_H`. -/
def nontrivialPeriodicOrbits (H : MvPolynomial (Fin 4) ℝ) : Set (Set (Fin 4 → ℝ)) :=
  {O | ∃ γ : ℝ → (Fin 4 → ℝ),
    (∀ t : ℝ, HasDerivAt γ (hamiltonianVF H (γ t)) t) ∧
    (∃ T : ℝ, 0 < T ∧ ∀ t : ℝ, γ (t + T) = γ t) ∧
    (∃ t : ℝ, γ t ≠ γ 0) ∧
    O = Set.range γ}

/-- There exists a polynomial Hamiltonian `H : ℝ⁴ → ℝ` whose Hamiltonian vector field `X_H` has a
finite, nonempty set of nontrivial periodic orbits. -/
theorem main :
    ∃ H : MvPolynomial (Fin 4) ℝ,
      (nontrivialPeriodicOrbits H).Finite ∧
      (nontrivialPeriodicOrbits H).Nonempty := by
  sorry

end OMA.S_mo_210996
