import Mathlib

/-!
# Equivariant zero dimensional extension recovering a given measure

Source: https://mathoverflow.net/questions/136201
Credit: @lucataco

The question: let `X` be a compact metrizable space and `α : ℤ^d ↷ X` a continuous group
action. It is well known that there are a zero dimensional compact space `Y`, an action
`β : ℤ^d ↷ Y` and a continuous surjection `F : Y → X` with `α_v ∘ F = F ∘ β_v` for all
`v ∈ ℤ^d`. Suppose now that `X` possesses an `α`-invariant, faithful probability measure `μ`.
The asker quotes the fact (obtained from a C*-algebraic construction) that then there exist
`Y, β, F` as above together with a `β`-invariant probability measure `ν` on `Y` such that
`F_* ν = μ`, i.e. the integral of `f ∘ F` against `ν` equals the integral of `f` against `μ` for
all continuous `f` on `X`, and asks: does there exist a direct proof of this fact, using basic
topology and some measure theory?

Status on the page: no answer.

What `main` states: the quoted fact itself.
* `ℤ^d` is `Fin d → ℤ`; the actions are additive actions (`AddAction`) by homeomorphisms
  (`ContinuousConstVAdd`, i.e. each `v +ᵥ ·` is continuous, which is what a continuous action
  of a discrete group means).
* `X` is compact and metrizable with its Borel σ-algebra; `μ` is a Borel probability measure,
  invariant (`μ.map (v +ᵥ ·) = μ` for every `v`) and faithful (every nonempty open set has
  positive measure, `IsOpenPosMeasure`).
* The conclusion asks for a compact Hausdorff space `Y` that is zero dimensional in the sense
  that the clopen sets form a basis of its topology (for compact Hausdorff spaces this is
  equivalent to total disconnectedness), with its Borel σ-algebra, an action of `ℤ^d` on `Y`
  by homeomorphisms, a continuous surjection `F : Y → X` with `F (v +ᵥ y) = v +ᵥ F y`, and a
  Borel probability measure `ν` on `Y`, invariant under every `v +ᵥ ·`, whose push-forward
  `ν.map F` is `μ`. Equality of push-forward measures is the meaning of `ν_* = μ` in the
  question (for Borel probability measures on a compact metrizable space it is equivalent to
  the displayed identity for all continuous `f`).
* `Y` is also required to be metrizable. The question does not say so in words, but `X` is
  compact metrizable and the zero dimensional extensions it calls well known are compact
  metrizable (Cantor-type) systems; without metrizability the claim would be much weaker.
Nothing else in the question is left out; the request for a direct proof is answered by
the nature of the proof, not by the statement.
-/

namespace OMA.S_mo_136201

open MeasureTheory TopologicalSpace

universe u

theorem main : ∀ (d : ℕ) (X : Type u) [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X]
    [MeasurableSpace X] [BorelSpace X]
    [AddAction (Fin d → ℤ) X] [ContinuousConstVAdd (Fin d → ℤ) X]
    (μ : Measure X) [IsProbabilityMeasure μ],
    (∀ v : Fin d → ℤ, μ.map (fun x => v +ᵥ x) = μ) →
    μ.IsOpenPosMeasure →
    ∃ (Y : Type u) (_ : TopologicalSpace Y) (_ : MeasurableSpace Y)
      (_ : AddAction (Fin d → ℤ) Y),
      BorelSpace Y ∧ CompactSpace Y ∧ T2Space Y ∧ MetrizableSpace Y ∧
      IsTopologicalBasis {s : Set Y | IsClopen s} ∧
      ContinuousConstVAdd (Fin d → ℤ) Y ∧
      ∃ F : Y → X, Continuous F ∧ Function.Surjective F ∧
        (∀ (v : Fin d → ℤ) (y : Y), F (v +ᵥ y) = v +ᵥ F y) ∧
        ∃ ν : Measure Y, IsProbabilityMeasure ν ∧
          (∀ v : Fin d → ℤ, ν.map (fun y => v +ᵥ y) = ν) ∧ ν.map F = μ := by
  sorry

end OMA.S_mo_136201
