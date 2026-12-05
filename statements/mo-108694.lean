import Mathlib

/-!
# Questions about the Riemann–Lebesgue integral

Source: https://mathoverflow.net/questions/108694

For a real `T₀` topological vector space `V`, a measure space `(Ω, μ)`, a function
`f : Ω → V`, and a vector `v : V`, the Riemann–Lebesgue integral `∫ f = v` is defined by:
for every open set `U ⊆ V` with `v ∈ U`, there exists a countable partition `Γ'` of `Ω`
into non-empty measurable pieces such that:
1. whenever `S' ∈ Γ'` has `μ S' = ∞`, `f x = 0` for all `x ∈ S'`;
2. for every countable measurable refinement `Γ` of `Γ'` and every choice function
   `c : Γ → Ω` (`c S ∈ S`), the sum `∑ S ∈ Γ, μ(S) • f(c S)` converges unconditionally
   to an element of `U`.

MathOverflow #108694 asks three questions:
1. What (if anything) is an example where uniqueness fails if the choice functions and
   sums use `Γ'` directly instead of refinements `Γ`?
2. Does one obtain a different integral if unconditional convergence to an element of `U`
   is replaced by: there exists a finite `Γ₀ ⊆ Γ` such that for every finite `Γ₁ ⊇ Γ₀`,
   `∑ S ∈ Γ₁, μ(S) • f(c S) ∈ U`?
3. Does assuming `V` is locally convex change the answers to 1 or 2?

The answers to all three questions are:
1. Uniqueness can fail without refinements in a general `T₀` real TVS (e.g. `L^{1/2}`).
2. Replacing unconditional convergence by finite partial sums eventually in `U` strictly
   enlarges the integral (e.g. in the incomplete normed space `c₀₀` with the `ℓ¹` norm).
3. Local convexity changes the answer to 1 (uniqueness always holds without refinements
   for locally convex `T₀` real TVSs), but does not change the answer to 2.
-/

namespace OMA.S_mo_108694

/-- A countable partition of `Ω` into non-empty measurable subsets. -/
def IsCountableMeasPartition {Ω : Type*} [MeasurableSpace Ω] (Γ : Set (Set Ω)) : Prop :=
  Γ.Countable ∧
  (∀ S ∈ Γ, S.Nonempty ∧ MeasurableSet S) ∧
  Γ.PairwiseDisjoint id ∧
  ⋃₀ Γ = Set.univ

/-- `Γ` is a countable measurable refinement of `Γ'`. -/
def IsRefinement {Ω : Type*} [MeasurableSpace Ω] (Γ Γ' : Set (Set Ω)) : Prop :=
  IsCountableMeasPartition Γ ∧ ∀ S ∈ Γ, ∃ S' ∈ Γ', S ⊆ S'

/-- The Riemann–Lebesgue integral `∫ f = v` in a real topological vector space `V`. -/
def HasRLIntegral {Ω V : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] (f : Ω → V) (v : V) : Prop :=
  ∀ U : Set V, IsOpen U → v ∈ U →
    ∃ Γ' : Set (Set Ω), IsCountableMeasPartition Γ' ∧
      (∀ S' ∈ Γ', μ S' = ⊤ → ∀ x ∈ S', f x = 0) ∧
      (∀ Γ : Set (Set Ω), IsRefinement Γ Γ' →
        ∀ c : ↥Γ → Ω, (∀ S : ↥Γ, c S ∈ S.1) →
          ∃ w ∈ U, HasSum (fun S : ↥Γ => (μ S.1).toReal • f (c S)) w)

/-- The variant without refinements (Question 1): choice functions and sums use `Γ'` directly. -/
def HasNoRefRLIntegral {Ω V : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] (f : Ω → V) (v : V) : Prop :=
  ∀ U : Set V, IsOpen U → v ∈ U →
    ∃ Γ' : Set (Set Ω), IsCountableMeasPartition Γ' ∧
      (∀ S' ∈ Γ', μ S' = ⊤ → ∀ x ∈ S', f x = 0) ∧
      (∀ c : ↥Γ' → Ω, (∀ S : ↥Γ', c S ∈ S.1) →
        ∃ w ∈ U, HasSum (fun S : ↥Γ' => (μ S.1).toReal • f (c S)) w)

/-- The variant without requiring unconditional convergence (Question 2): finite partial sums
eventually lie in `U`. -/
def HasFinSubRLIntegral {Ω V : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] (f : Ω → V) (v : V) : Prop :=
  ∀ U : Set V, IsOpen U → v ∈ U →
    ∃ Γ' : Set (Set Ω), IsCountableMeasPartition Γ' ∧
      (∀ S' ∈ Γ', μ S' = ⊤ → ∀ x ∈ S', f x = 0) ∧
      (∀ Γ : Set (Set Ω), IsRefinement Γ Γ' →
        ∀ c : ↥Γ → Ω, (∀ S : ↥Γ, c S ∈ S.1) →
          ∃ Γ₀ : Finset ↥Γ, ∀ Γ₁ : Finset ↥Γ, Γ₀ ⊆ Γ₁ →
            (∑ S ∈ Γ₁, (μ S.1).toReal • f (c S)) ∈ U)

/-- Complete resolution of all three questions of MathOverflow #108694:
1. Without refinements, uniqueness fails in some `T₀` real TVS.
2. Assuming local convexity changes Question 1: uniqueness always holds without refinements
   in every locally convex `T₀` real TVS.
3. Replacing unconditional convergence by finite partial sums eventually in `U` strictly
   changes the integral, and assuming local convexity does not change this. -/
theorem main :
    (∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℝ V) (_ : TopologicalSpace V)
        (_ : IsTopologicalAddGroup V) (_ : ContinuousSMul ℝ V) (_ : T0Space V)
        (Ω : Type) (_ : MeasurableSpace Ω) (μ : MeasureTheory.Measure Ω)
        (f : Ω → V) (v₁ v₂ : V),
        v₁ ≠ v₂ ∧ HasNoRefRLIntegral μ f v₁ ∧ HasNoRefRLIntegral μ f v₂) ∧
    (∀ (V : Type) [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
        [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T0Space V] [LocallyConvexSpace ℝ V]
        (Ω : Type) [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
        (f : Ω → V) (v₁ v₂ : V),
        HasNoRefRLIntegral μ f v₁ → HasNoRefRLIntegral μ f v₂ → v₁ = v₂) ∧
    (∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℝ V) (_ : TopologicalSpace V)
        (_ : IsTopologicalAddGroup V) (_ : ContinuousSMul ℝ V) (_ : T0Space V)
        (_ : LocallyConvexSpace ℝ V)
        (Ω : Type) (_ : MeasurableSpace Ω) (μ : MeasureTheory.Measure Ω)
        (f : Ω → V) (v : V),
        HasFinSubRLIntegral μ f v ∧ ¬ HasRLIntegral μ f v) := by
  sorry

end OMA.S_mo_108694
