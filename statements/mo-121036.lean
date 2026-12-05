import Mathlib.Dynamics.Ergodic.Ergodic
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.Topology.MetricSpace.Isometry

/-!
Problem: mo-121036 — Do ergodic isometries have discrete spectrum?
Source: https://mathoverflow.net/questions/121036
LeftToSolve: https://lefttosolve.com/p/mo-121036

Let `(X, d)` be a separable metric space, `μ` a Borel probability measure on `X`,
and `T : X → X` an ergodic measure-preserving isometry.
The question asks whether `(X, μ, T)` has pure discrete spectrum (i.e. the Koopman
eigenfunctions span a dense subspace of `L²(X, μ; ℂ)`) and is measure-theoretically
isomorphic to a minimal isometry on a compact metric space.
-/

namespace OMA.S_mo_121036

open MeasureTheory

/-- A measure-preserving map `T : X → X` on `(X, μ)` has pure discrete spectrum if the
complex linear span of the Koopman eigenfunctions in `L²(X, μ; ℂ)` is dense in `L²(X, μ; ℂ)`. -/
def HasDiscreteSpectrum {X : Type} [MeasurableSpace X] {μ : Measure X}
    {T : X → X} (hmp : MeasurePreserving T μ μ) : Prop :=
  (Submodule.span ℂ
    {f : Lp ℂ 2 μ | ∃ lam : ℂ, Lp.compMeasurePreserving T hmp f = lam • f}
  ).topologicalClosure = ⊤

/--
Every ergodic measure-preserving isometry `T` on a separable metric space `(X, d)` with a
Borel probability measure `μ`:
1. has pure discrete spectrum in `L²(X, μ; ℂ)`, and
2. is measure-theoretically isomorphic to a minimal surjective isometry `R` on a compact
   metric space `(K, ν)` (via a measure-preserving map `π : X → K` that is injective and
   equivariant on a full-measure Borel set `S ⊆ X` and induces an isomorphism of measure
   algebras).
-/
theorem main :
    ∀ (X : Type) [MetricSpace X] [SecondCountableTopology X]
      [MeasurableSpace X] [BorelSpace X]
      (μ : Measure X) [IsProbabilityMeasure μ]
      (T : X → X) (_ : Isometry T) (hErg : Ergodic T μ),
      HasDiscreteSpectrum hErg.toMeasurePreserving ∧
      ∃ (K : Type) (_ : MetricSpace K) (_ : CompactSpace K)
        (_ : MeasurableSpace K) (_ : BorelSpace K)
        (ν : Measure K) (_ : IsProbabilityMeasure ν)
        (R : K → K),
        Isometry R ∧ Function.Surjective R ∧
        (∀ y : K, DenseRange (fun n : ℕ => R^[n] y)) ∧
        ∃ (π : X → K) (S : Set X),
          MeasurableSet S ∧ μ Sᶜ = 0 ∧
          MeasurePreserving π μ ν ∧
          Set.InjOn π S ∧
          (∀ x ∈ S, π (T x) = R (π x)) ∧
          (∀ E : Set X, MeasurableSet E → ∃ F : Set K, MeasurableSet F ∧ E =ᵐ[μ] π ⁻¹' F) := by
  sorry

end OMA.S_mo_121036
