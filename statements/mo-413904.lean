import Mathlib
open Filter Asymptotics
open scoped Topology

namespace OMA.S_mo_413904

/-- A classical Neumann eigenpair on the shrinking interval `(-t,t)` for
`-u'' + c*u`. The leading coefficient is the constant 1, so the operator
is uniformly elliptic; `c=0` is its frozen principal part. -/
def NeumannEigenpair (t c μ : ℝ) (u : ℝ → ℝ) : Prop :=
  ContDiff ℝ ⊤ u ∧ (∃ x ∈ Set.Ioo (-t) t, u x ≠ 0) ∧
  deriv u (-t) = 0 ∧ deriv u t = 0 ∧
  ∀ x ∈ Set.Ioo (-t) t, -deriv (deriv u) x + c * u x = μ * u x

/-- Eigenvalues of an elliptic operator on shrinking domains.
Source: https://mathoverflow.net/questions/413904

The unqualified asymptotic equivalence in the question fails for a Neumann
zero mode. On every homothetic interval `(-t,t)`, `-u''+u` has the smooth
constant eigenfunction with eigenvalue 1, whereas its frozen principal part
`-u''` has the same eigenfunction with eigenvalue 0. These eigenvalues are
not asymptotically equivalent to `0/t²`. This does not refute the weaker
(and different) assertion that `t² * λ_t` converges to the frozen eigenvalue.
-/
theorem main : ∃ (u : ℝ → ℝ) (μ ν : ℝ),
    (∀ t : ℝ, 0 < t → t ≤ 1 →
      NeumannEigenpair t 1 μ u ∧ NeumannEigenpair t 0 ν u) ∧
    ¬ Asymptotics.IsEquivalent (𝓝[>] (0 : ℝ))
      (fun _ : ℝ => μ) (fun t : ℝ => ν / t^2) := by
  sorry

end OMA.S_mo_413904
