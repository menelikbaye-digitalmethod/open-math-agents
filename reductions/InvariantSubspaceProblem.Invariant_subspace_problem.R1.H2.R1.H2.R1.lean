import OMAReductions.R_InvariantSubspaceProblem_Invariant_subspace_problem_R1_H2_R1

-- Reduction InvariantSubspaceProblem.Invariant_subspace_problem.R1.H2.R1.H2.R1 of step InvariantSubspaceProblem.Invariant_subspace_problem.R1.H2.R1.H2
-- Credit: @Oceanswave

/-!
# Polynomial Spectral Factorization & Cyclic-Vector Reduction of the Invariant Subspace Problem

Eliminates `InvariantSubspaceProblem.ClosedInvariantSubspace` from
`OMA.R_InvariantSubspaceProblem_Invariant_subspace_problem_R1_H2_R1.H2` and upgrades the linear
spectral hypothesis `∀ z : ℂ, Injective (T - z • id) ∧ DenseRange (T - z • id)` to all nonzero
complex polynomials `p : ℂ[X]`:

* `H1`: **Polynomial Factorization & Non-Cyclic Subspace Construction** — for any bounded operator
  `T : ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ)` whose shifts `T - z • id` are all injective with dense range:
  1. Every nonzero polynomial `p : ℂ[X]` acts injectively with dense range (`Polynomial.aeval T p`),
     by factoring `p` over the algebraically closed field `ℂ` into linear factors `X - C r`.
  2. Any nonzero vector `x : ℓ²(ℕ, ℂ)` whose closed cyclic subspace
     `(Submodule.span ℂ (Set.range fun n : ℕ => (T ^ n) x)).topologicalClosure` is proper (`≠ ⊤`)
     directly yields a `ClosedInvariantSubspace T`.
* `H2`: **Cyclic-Vector Core** — every unit-norm operator `T : ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ)` for which
  every nonzero polynomial `Polynomial.aeval T p` is injective with dense range admits a nonzero
  non-cyclic vector `x`.
-/

namespace OMA.R_InvariantSubspaceProblem_Invariant_subspace_problem_R1_H2_R1_H2_R1

open Polynomial
open scoped lp

/-- Polynomial spectral factorization and cyclic-subspace bridge for `T : ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ)`. -/
def H1 : Prop :=
  ∀ T : ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ),
    (∀ z : ℂ, Function.Injective (T - z • ContinuousLinearMap.id ℂ ℓ²(ℕ, ℂ)) ∧
      DenseRange (T - z • ContinuousLinearMap.id ℂ ℓ²(ℕ, ℂ))) →
    (∀ p : ℂ[X], p ≠ 0 →
      Function.Injective (Polynomial.aeval T p) ∧ DenseRange (Polynomial.aeval T p)) ∧
    ((∃ x : ℓ²(ℕ, ℂ), x ≠ 0 ∧
        (Submodule.span ℂ (Set.range fun n : ℕ => (T ^ n) x)).topologicalClosure ≠ ⊤) →
      Nonempty (InvariantSubspaceProblem.ClosedInvariantSubspace T))

/-- Non-cyclic vector existence core for unit-norm operators on `ℓ²(ℕ, ℂ)` with injective,
dense-range nonzero polynomial calculus. -/
def H2 : Prop :=
  ∀ T : ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ), ‖T‖ = 1 →
    (∀ p : ℂ[X], p ≠ 0 →
      Function.Injective (Polynomial.aeval T p) ∧ DenseRange (Polynomial.aeval T p)) →
    ∃ x : ℓ²(ℕ, ℂ), x ≠ 0 ∧
      (Submodule.span ℂ (Set.range fun n : ℕ => (T ^ n) x)).topologicalClosure ≠ ⊤

theorem main : H1 → H2 →
    OMA.R_InvariantSubspaceProblem_Invariant_subspace_problem_R1_H2_R1.H2 := by
  intro h1 h2 T hnorm hspec
  obtain ⟨hpoly, hcyc⟩ := h1 T hspec
  exact hcyc (h2 T hnorm hpoly)

end OMA.R_InvariantSubspaceProblem_Invariant_subspace_problem_R1_H2_R1_H2_R1
