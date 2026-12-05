import Mathlib

/-! # Dirichlet Process as a Stochastic Process
Source: https://mathoverflow.net/questions/45747
-/
namespace OMA.S_mo_45747
open MeasureTheory ProbabilityTheory

/-- Law of independent unit-rate gamma variables normalized by their sum.
A coordinate of shape zero is identically zero (degenerate Dirichlet convention). -/
noncomputable def dirichlet {n : ℕ} (a : Fin n → ℝ) : Measure (Fin n → ℝ) :=
  (Measure.pi (fun i => if a i = 0 then Measure.dirac (0 : ℝ) else gammaMeasure (a i) 1)).map
    (fun y i => y i / ∑ j, y j)

abbrev Index (E : Type) [MeasurableSpace E] := {A : Set E // MeasurableSet A}

def Part {E : Type} [MeasurableSpace E] {n : ℕ} (B : Fin n → Index E) : Prop :=
  Pairwise (fun i j => Disjoint (B i).val (B j).val) ∧ (⋃ i, (B i).val) = Set.univ

/-- Ferguson's partition-law definition for a random probability measure `P` with base measure `α`. -/
def IsDP {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (P : Kernel Ω E) [IsMarkovKernel P] (α : Measure E) [IsFiniteMeasure α] : Prop :=
  α ≠ 0 ∧ ∀ (n : ℕ) (B : Fin n → Index E), Part B →
    μ.map (fun ω i => ((P ω) (B i).val).toReal) = dirichlet (fun i => (α (B i).val).toReal)

theorem main : ∀ {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (P : Kernel Ω E) [IsMarkovKernel P]
    (α : Measure E) [IsFiniteMeasure α], IsDP μ P α →
    ∃ X : Ω → (Index E → ℝ), Measurable X ∧ (∀ A, Measurable (fun ω => X ω A)) ∧
      (∀ ω A, X ω A = ((P ω) A.val).toReal) ∧
      ∀ (n : ℕ) (B : Fin n → Index E), Part B →
        (μ.map X).map (fun x i => x (B i)) = dirichlet (fun i => (α (B i).val).toReal) := by sorry

end OMA.S_mo_45747
