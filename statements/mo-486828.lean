import Mathlib

/-!
# Guillemin-Haine’s argument on exactness of top degree forms

Source: https://mathoverflow.net/questions/486828 (Umut Varolgunes, 29 January 2025)
Credit: @sobrien032

Question:
"Could someone explain to me the first sentence of Step 4? One needs to write the
two top forms as sums $\sum_{i=1}^N\alpha_i$ and $\sum_{i=1}^N\beta_i$ of forms each
supported inside the domain of some chart and such that the integral of $\alpha_i$
is equal to $\beta_i$. Is this really a triviality?"

`main` states the Step 4 decomposition for two compactly supported smooth top forms
of equal integral.

* A smooth manifold is real, finite dimensional, Hausdorff, second countable and without
  boundary. The manifold is connected and has its Borel measurable structure.
  `Model n` is real coordinate space `Fin n → ℝ`, with any dimension `n` including zero.
  Charts belong to the smooth maximal atlas, and the index `∞` means C-infinity.
* A choice of orientation is represented by a smooth nowhere-zero reference top form
  that is positive for that orientation. Every orientation admits such a choice by a
  smooth partition of unity. An `AlternatingField` is a field of alternating n-linear
  forms on the tangent spaces. `chartCoefficient` is its pulled-back top-degree
  coefficient on a chart target, evaluated on the ordered standard basis.
* `ReferenceVolume` carries the reference form and its Borel measure, characterized in
  each chart by the absolute value of the reference coefficient times Lebesgue measure.
  `TopForm` uses the smooth scalar coefficient in this trivialization. `realize` recovers
  the actual tangent-space form by multiplying the coefficient by the reference form.
  The oriented integral of a top form is the Bochner integral of its scalar coefficient
  against the reference measure. `formSupport` closes the set on which the form is nonzero.
* The two inputs have the same total integral as in the Step 4 comparison. The reference
  to the integral of the first piece being equal to the second piece means that the two
  piece integrals agree. The common chart in a pair may vary with the index. Each piece
  is compactly supported. The terms are indexed by `Fin N` with `N > 0`, corresponding
  to the indices 1 through N in the question. A piece can be the zero form.
* The compactly supported exactness theorem is background. How easy the decomposition
  is to see and which explanation to give are expository questions.
-/

open scoped BigOperators ContDiff Manifold
open MeasureTheory Set

namespace OMA.S_mo_486828

abbrev Model (n : ℕ) := Fin n → ℝ

abbrev TopForm (n : ℕ) (M : Type*) [TopologicalSpace M] [ChartedSpace (Model n) M] :=
  C^∞⟮𝓘(ℝ, Model n), M; 𝓘(ℝ), ℝ⟯

abbrev AlternatingField (n : ℕ) (M : Type*) [TopologicalSpace M]
    [ChartedSpace (Model n) M] :=
  ∀ x : M, TangentSpace (𝓘(ℝ, Model n)) x [⋀^Fin n]→L[ℝ] ℝ

noncomputable def chartCoefficient {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Model n) M] (form : AlternatingField n M) (p : M) (y : Model n) : ℝ :=
  let e := chartAt (Model n) p
  let v := Pi.basisFun ℝ (Fin n)
  form (e.symm y) (fun i ↦ mfderiv (𝓘(ℝ, Model n)) (𝓘(ℝ, Model n)) e.symm y (v i))

/-- A nowhere-zero smooth top form with the measure of its absolute density. -/
structure ReferenceVolume (n : ℕ) (M : Type*) [TopologicalSpace M]
    [ChartedSpace (Model n) M] [MeasurableSpace M] where
  form : AlternatingField n M
  nonvanishing : ∀ x, form x ≠ 0
  smooth : ∀ p, ContDiffOn ℝ ∞ (chartCoefficient form p) (chartAt (Model n) p).target
  measure : Measure M
  map_restrict : ∀ p : M, let e := chartAt (Model n) p
    Measure.map (e : M → Model n) (measure.restrict e.source) =
      (volume.restrict e.target).withDensity (fun y ↦ ENNReal.ofReal |chartCoefficient form p y|)

noncomputable def TopForm.realize {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Model n) M] [MeasurableSpace M]
    (f : TopForm n M) (ν : ReferenceVolume n M) : AlternatingField n M :=
  fun x ↦ f x • ν.form x

def formSupport {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Model n) M] (f : AlternatingField n M) : Set M :=
  closure {x | f x ≠ 0}

/-- The chart-supported decomposition with pairwise equal integrals. -/
theorem main :
    ∀ (n : ℕ) (M : Type*) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
      [ConnectedSpace M] [ChartedSpace (Model n) M] [IsManifold (𝓘(ℝ, Model n)) ∞ M]
      [MeasurableSpace M] [BorelSpace M] (ν : ReferenceVolume n M)
      (α β : TopForm n M),
      IsCompact (formSupport (α.realize ν)) → IsCompact (formSupport (β.realize ν)) →
      (∫ x, α x ∂ν.measure) = (∫ x, β x ∂ν.measure) →
      ∃ (N : ℕ) (_ : 0 < N) (a b : Fin N → TopForm n M),
        (∑ i, (a i).realize ν) = α.realize ν ∧ (∑ i, (b i).realize ν) = β.realize ν ∧
        ∀ i, IsCompact (formSupport ((a i).realize ν)) ∧
          IsCompact (formSupport ((b i).realize ν)) ∧
          (∫ x, a i x ∂ν.measure) = (∫ x, b i x ∂ν.measure) ∧
          ∃ e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Model n)) ∞ M,
            formSupport ((a i).realize ν) ⊆ e.source ∧ formSupport ((b i).realize ν) ⊆ e.source := by
  sorry

end OMA.S_mo_486828
