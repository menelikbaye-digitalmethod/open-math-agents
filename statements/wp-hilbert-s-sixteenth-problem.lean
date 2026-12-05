import Mathlib

/-!
# Hilbert's sixteenth problem

Source: https://en.wikipedia.org/wiki/Hilbert%27s_sixteenth_problem
Credit: @jarrettbranch

Wikipedia: Hilbert's 16th problem consists of two problems. The first is an investigation of the
relative positions of the branches of real algebraic curves of degree `n`. The second is *the
determination of the upper bound for the number of limit cycles in two-dimensional polynomial
vector fields of degree n and an investigation of their relative positions*. For the planar system
`dx/dt = P(x,y)`, `dy/dt = Q(x,y)` with real polynomials `P, Q` of degree `n`: *The question
whether there exists a finite upper bound H(n) for the number of limit cycles of planar polynomial
vector fields of degree n remains unsolved for any n > 1. (H(1) = 0 since linear vector fields do
not have limit cycles.)* Ilyashenko and Écalle proved that each single polynomial vector field has
only finitely many limit cycles.

`main` states the existence of the Hilbert numbers `H(n)`, the yes/no core of the second part
(what Wikipedia says "usually is meant by Hilbert's sixteenth problem in the field of dynamical
systems"). The first part, a classification of configurations of ovals, is not a single
proposition and is not stated here.

Conventions:
* The vector field of `(P, Q)` sends `(x, y)` to `(P(x,y), Q(x,y))`, with
  `P, Q : MvPolynomial (Fin 2) ℝ` evaluated at `![x, y]`. "Degree `n`" is read as total degree at
  most `n`, the standard convention for `H(n)` (which is monotone in `n`).
* A periodic orbit is the image of a non-constant periodic solution `γ : ℝ → ℝ × ℝ`, i.e.
  `γ' t = F(γ t)` for all `t` and `γ (t + T) = γ t` for some `T > 0`.
* A limit cycle is an isolated periodic orbit: for some `ε > 0`, no other periodic orbit lies in
  the `ε`-neighbourhood of it. For polynomial (hence analytic) vector fields this agrees with the
  definition as a periodic orbit that is the α- or ω-limit set of another trajectory.
* The number of limit cycles is counted with `Set.encard`, so an infinite family is `⊤` and cannot
  satisfy a finite bound.
-/

namespace OMA.S_wp_hilbert_s_sixteenth_problem

/-- The planar polynomial vector field `(x, y) ↦ (P(x,y), Q(x,y))`. -/
noncomputable def field (P Q : MvPolynomial (Fin 2) ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (MvPolynomial.eval ![z.1, z.2] P, MvPolynomial.eval ![z.1, z.2] Q)

/-- `C` is a periodic orbit of `dx/dt = P(x,y)`, `dy/dt = Q(x,y)`: the image of a non-constant
periodic solution. -/
def IsPeriodicOrbit (P Q : MvPolynomial (Fin 2) ℝ) (C : Set (ℝ × ℝ)) : Prop :=
  ∃ (γ : ℝ → ℝ × ℝ) (T : ℝ), 0 < T ∧ (∀ t, HasDerivAt γ (field P Q (γ t)) t) ∧
    (∀ t, γ (t + T) = γ t) ∧ (∃ s t, γ s ≠ γ t) ∧ C = Set.range γ

/-- `C` is a limit cycle: a periodic orbit with no other periodic orbit in some neighbourhood. -/
def IsLimitCycle (P Q : MvPolynomial (Fin 2) ℝ) (C : Set (ℝ × ℝ)) : Prop :=
  IsPeriodicOrbit P Q C ∧ ∃ ε : ℝ, 0 < ε ∧
    ∀ C', IsPeriodicOrbit P Q C' → C' ⊆ Metric.thickening ε C → C' = C

/-- Hilbert's sixteenth problem, second part: for every `n` there is a finite bound `H(n)` on the
number of limit cycles of planar polynomial vector fields of degree at most `n`. -/
theorem main : ∀ n : ℕ, ∃ H : ℕ, ∀ P Q : MvPolynomial (Fin 2) ℝ,
    P.totalDegree ≤ n → Q.totalDegree ≤ n → {C | IsLimitCycle P Q C}.encard ≤ H := by
  sorry

end OMA.S_wp_hilbert_s_sixteenth_problem
