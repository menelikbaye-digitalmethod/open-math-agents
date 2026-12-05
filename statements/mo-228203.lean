import Mathlib

/-!
MathOverflow 228203, Conditions which might imply a function is independent over its arguments.
Source: https://mathoverflow.net/questions/228203

The question asks whether the original output is conditionally independent of
its vector of a coordinates, given all outputs from tuples retaining a single
original a coordinate. A sample is indexed by the retained coordinate and a
natural number. Draw labels distinguish the original a coordinates, each
replacement a coordinate, and each replacement b coordinate. The original b is
separate and the original and replacement tuples have equal laws, as asked.
The function takes all the a coordinates and b. The two questions have the same
conditional-independence conclusion, with independence of the observed outputs
assumed in the second. The conditional expectation criterion states conditional
independence for arbitrary probability spaces.

No answer was posted on MathOverflow when checked.
Credit: @mjkang-estrella
-/

namespace OMA.S_mo_228203

open Set MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

abbrev Value := Set.Icc (0 : ℝ) 1
abbrev Trial (k : ℕ) := Fin (k + 1) × ℕ
abbrev Position (k : ℕ) := Fin (k + 1) ⊕ Unit
abbrev Draw (k : ℕ) := Fin (k + 1) ⊕ ((t : Trial k) × Option {j : Fin (k + 1) // j ≠ t.1})

def sampleLabel {k : ℕ} (t : Trial k) : Position k → Draw k
  | .inl j => if h : j = t.1 then .inl j else .inr ⟨t, some ⟨j, h⟩⟩
  | .inr _ => .inr ⟨t, none⟩

def sampleInput {k : ℕ} {Ω : Type} (X : Draw k → Ω → Value) (t : Trial k)
    (ω : Ω) (j : Position k) : Value := X (sampleLabel t j) ω

def originalInput {k : ℕ} {Ω : Type} (X : Draw k → Ω → Value) (b : Ω → Value)
    (ω : Ω) : Position k → Value
  | .inl j => X (.inl j) ω
  | .inr _ => b ω

def conditionallyIndependent {Ω V W : Type} [MeasurableSpace Ω] [MeasurableSpace V]
    [MeasurableSpace W] (μ : Measure Ω) (m : MeasurableSpace Ω) (Z : Ω → V) (A : Ω → W) : Prop :=
  ∀ s t, MeasurableSet s → MeasurableSet t →
    (μ⟦Z ⁻¹' s ∩ A ⁻¹' t | m⟧) =ᵐ[μ] fun ω => (μ⟦Z ⁻¹' s | m⟧) ω * (μ⟦A ⁻¹' t | m⟧) ω

theorem main : ∀ (k : ℕ) (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (f : (Position k → Value) → Value) (X : Draw k → Ω → Value) (b : Ω → Value),
    Measurable f → (∀ j, Measurable (X j)) → Measurable b → iIndepFun X μ →
    (∀ j j', μ.map (X j) = μ.map (X j')) →
    (∀ t, μ.map (originalInput X b) = μ.map (sampleInput X t)) →
    let Y := fun ω t => f (sampleInput X t ω)
    let Z := f ∘ originalInput X b
    let A := fun ω (j : Fin (k + 1)) => X (.inl j) ω
    let conclusion := conditionallyIndependent μ (MeasurableSpace.comap Y inferInstance) Z A
    conclusion ∧ (iIndepFun (fun t ω => Y ω t) μ → conclusion) := by
  sorry

end OMA.S_mo_228203
