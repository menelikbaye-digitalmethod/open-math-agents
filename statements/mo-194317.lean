import Mathlib

namespace OMA.S_mo_194317

/--
# Functional equations for spectral zeta function
Source: https://mathoverflow.net/questions/194317

An affirmative example for the question about spaces with symmetries:
the round circle of circumference `2π`. Its positive Laplace eigenvalues
are `(n+1)^2`, each of multiplicity two. The first identity below is its
spectral Dirichlet series, not a definition by the Riemann zeta function.
The second identifies its continuation. The last two identities give a
completion (with gamma factor `Gammaℝ (2s) = π^(-s) Γ(s)`) and its functional
equation under `s ↦ 1/2-s`. Completion is matched to the convergent series
on its convergence half-plane; the functional equation holds everywhere
with Mathlib's convention for values at poles.
-/
theorem main :
    ∃ Z C : ℂ → ℂ,
      (∀ s : ℂ, 1 / 2 < s.re →
        Z s = ∑' n : ℕ, (2 : ℂ) / (((n : ℂ) + 1) ^ (2 : ℕ)) ^ s) ∧
      (∀ s : ℂ, Z s = 2 * riemannZeta (2 * s)) ∧
      (∀ s : ℂ, 1 / 2 < s.re → C s = (2 * s).Gammaℝ * Z s) ∧
      (∀ s : ℂ, C (1 / 2 - s) = C s) := by
  sorry

end OMA.S_mo_194317
