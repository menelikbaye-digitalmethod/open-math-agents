import Mathlib

/-!
# A tightness construction of abstract Wiener measure

Source: https://mathoverflow.net/questions/249189/a-construction-of-abstract-wiener-spaces-using-prokhorovs-theorem
Credit: @romechenko

Use Gross's measurable-norm condition on the inclusion of a separable real
Hilbert space in its Banach completion. The finite-dimensional Gaussian laws
along a suitable exhaustion are uniformly tight and converge weakly.
-/

namespace OMA.S_mo_249189

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Topology RealInnerProductSpace

noncomputable def finiteGaussian
    {H B : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [MeasurableSpace B] [BorelSpace B]
    {n : ℕ} (i : H →L[ℝ] B) (u : Fin n → H) : ProbabilityMeasure B := by
  let μ : ProbabilityMeasure (Fin n → ℝ) :=
    ⟨Measure.pi (fun _ => gaussianReal 0 1), inferInstance⟩
  let f : (Fin n → ℝ) → B := fun z => ∑ j, z j • i (u j)
  have hf : Continuous f := by
    dsimp [f]
    fun_prop
  exact μ.map hf.measurable.aemeasurable

def HasMeasurableNorm
    {H B : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [MeasurableSpace B] [BorelSpace B]
    (i : H →L[ℝ] B) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ n : ℕ, ∃ u : Fin n → H, Orthonormal ℝ u ∧
    ∀ (m : ℕ) (v : Fin m → H), Orthonormal ℝ v →
      (∀ j k, ⟪v j, u k⟫ = 0) →
      (finiteGaussian i v : Measure B) {b | ε < ‖b‖} ≤ ENNReal.ofReal ε

theorem main :
    ∀ {H B : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
      [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
      [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
      [TopologicalSpace.SeparableSpace B] [MeasurableSpace B] [BorelSpace B]
      (i : H →L[ℝ] B),
    Function.Injective i → DenseRange i → HasMeasurableNorm i →
    ∃ dim : ℕ → ℕ, ∃ basis : (n : ℕ) → (Fin (dim n) → H),
      (∀ n, Orthonormal ℝ (basis n)) ∧
      Monotone (fun n => Submodule.span ℝ (Set.range (basis n))) ∧
      Dense (⋃ n, (Submodule.span ℝ (Set.range (basis n)) : Set H)) ∧
      (∀ ε : ℝ, 0 < ε → ∃ n : ℕ, ∀ (m : ℕ) (v : Fin m → H), Orthonormal ℝ v →
        (∀ j k, ⟪v j, basis n k⟫ = 0) →
        (finiteGaussian i v : Measure B) {b | ε < ‖b‖} ≤ ENNReal.ofReal ε) ∧
      IsTightMeasureSet (Set.range (fun n => (finiteGaussian i (basis n) : Measure B))) ∧
      IsCompact (closure (Set.range (fun n => finiteGaussian i (basis n)))) ∧
      (∃! μ : ProbabilityMeasure B,
        ∀ ℓ : B →L[ℝ] ℝ,
          (μ : Measure B).map ℓ = gaussianReal 0 ((‖ℓ.comp i‖ ^ 2 : ℝ).toNNReal)) ∧
      (∀ μ : ProbabilityMeasure B,
        (∀ ℓ : B →L[ℝ] ℝ,
          (μ : Measure B).map ℓ = gaussianReal 0 ((‖ℓ.comp i‖ ^ 2 : ℝ).toNNReal)) →
        Tendsto (fun n => finiteGaussian i (basis n)) atTop (𝓝 μ)) := by
  sorry

end OMA.S_mo_249189
