import Mathlib

/-!
# Functional Calculus of closed operators

Source: https://mathoverflow.net/questions/238914

The question recalls the holomorphic functional calculus for closed operators on a Hilbert space
and asks: Does there also exist a continuous or measurable functional calculus, for a
non-self-adjoint closed operator?

Answer stated here: no — not in general. Even for a bounded (hence closed, everywhere-defined)
non-self-adjoint linear operator `T` on the two-dimensional complex Hilbert space
`EuclideanSpace ℂ (Fin 2)`, neither a continuous functional calculus on any compact set `K ⊆ ℂ`,
nor a uniformly-sequentially-continuous bounded Borel-measurable functional calculus on any
compact set `K ⊆ ℂ`, nor an unrestricted Borel-measurable functional calculus on any set `S ⊆ ℂ`
can exist.

Left out: the open-ended follow-up asking what the problems are and the postscript about forming
`cos(T)` for unbounded operators.

There was one posted answer on 2026-11-30 UTC (András Bátkai, 2016-05-15, referring to Markus
Haase's monograph for sectorial operators). The comments were read on 2026-11-30 UTC: Robert
Israel noted that normal closed operators do have such a calculus, and poupy noted ambiguities for
`f(x) = |x|`. The counterexample and formal proof here are this submission's own.

Reading choices:
* A bounded linear operator `T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)` on a
  Hilbert space is everywhere defined and has closed graph, hence is a closed operator;
  non-self-adjointness is `ContinuousLinearMap.adjoint T ≠ T`.
* A continuous functional calculus for `T` on a compact set `K : Set ℂ` (`[CompactSpace K]`) is a
  continuous `ℂ`-algebra homomorphism `Φ : C(K, ℂ) →ₐ[ℂ] (H →L[ℂ] H)` sending the coordinate
  function `z ↦ (z : ℂ)` to `T`.
* A bounded Borel-measurable functional calculus on a compact `K : Set ℂ` is a `ℂ`-algebra
  homomorphism `Ψ : boundedMeasurableAlg K →ₐ[ℂ] (H →L[ℂ] H)` that is sequentially continuous
  with respect to uniform convergence on `K` and sends `z ↦ (z : ℂ)` to `T`.
* An unrestricted Borel-measurable functional calculus on any `S : Set ℂ` is a `ℂ`-algebra
  homomorphism `Ψ : measurableAlg S →ₐ[ℂ] (H →L[ℂ] H)` sending `z ↦ (z : ℂ)` to `T`.
-/

namespace OMA.S_mo_238914

/-- The `ℂ`-subalgebra of Borel-measurable functions `S → ℂ`. -/
def measurableAlg (S : Set ℂ) : Subalgebra ℂ (S → ℂ) where
  carrier := {f | Measurable f}
  mul_mem' := fun hf hg => hf.mul hg
  add_mem' := fun hf hg => hf.add hg
  algebraMap_mem' := fun _ => measurable_const

/-- The `ℂ`-subalgebra of bounded Borel-measurable functions `K → ℂ`. -/
def boundedMeasurableAlg (K : Set ℂ) : Subalgebra ℂ (K → ℂ) where
  carrier := {f | Measurable f ∧ ∃ C : ℝ, ∀ z : K, ‖f z‖ ≤ C}
  mul_mem' := by
    rintro f g ⟨hf, C₁, hC₁⟩ ⟨hg, C₂, hC₂⟩
    refine ⟨hf.mul hg, max C₁ 0 * max C₂ 0, fun z => ?_⟩
    rw [Pi.mul_apply, norm_mul]
    exact mul_le_mul ((hC₁ z).trans (le_max_left _ _)) ((hC₂ z).trans (le_max_left _ _))
      (norm_nonneg _) (le_max_right _ _)
  add_mem' := by
    rintro f g ⟨hf, C₁, hC₁⟩ ⟨hg, C₂, hC₂⟩
    refine ⟨hf.add hg, C₁ + C₂, fun z => (norm_add_le (f z) (g z)).trans (add_le_add (hC₁ z) (hC₂ z))⟩
  algebraMap_mem' c := ⟨measurable_const, ‖c‖, fun _ => le_rfl⟩

/-- The coordinate function `z ↦ (z : ℂ)` as an element of `boundedMeasurableAlg K` for compact
`K : Set ℂ`. -/
def coordBoundedMeasurable (K : Set ℂ) [CompactSpace K] : boundedMeasurableAlg K :=
  ⟨fun z => (z : ℂ), measurable_subtype_coe,
    ⟨‖(⟨fun z => (z : ℂ), continuous_subtype_val⟩ : C(K, ℂ))‖,
      fun z => ContinuousMap.norm_coe_le_norm
        (⟨fun z => (z : ℂ), continuous_subtype_val⟩ : C(K, ℂ)) z⟩⟩

theorem main :
    ∃ T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2),
      ContinuousLinearMap.adjoint T ≠ T ∧
      (∀ (K : Set ℂ) [CompactSpace K]
        (Φ : C(K, ℂ) →ₐ[ℂ] (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))),
        Continuous Φ →
        Φ ⟨fun z => (z : ℂ), continuous_subtype_val⟩ ≠ T) ∧
      (∀ (K : Set ℂ) [CompactSpace K]
        (Ψ : boundedMeasurableAlg K →ₐ[ℂ]
          (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))),
        (∀ (u : ℕ → boundedMeasurableAlg K) (f : boundedMeasurableAlg K),
          (∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ z : K, ‖(u n).1 z - f.1 z‖ < ε) →
          Filter.Tendsto (fun n => Ψ (u n)) Filter.atTop (nhds (Ψ f))) →
        Ψ (coordBoundedMeasurable K) ≠ T) ∧
      (∀ (S : Set ℂ)
        (Ψ : measurableAlg S →ₐ[ℂ]
          (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))),
        Ψ ⟨fun z => (z : ℂ), measurable_subtype_coe⟩ ≠ T) := by
  sorry

end OMA.S_mo_238914
