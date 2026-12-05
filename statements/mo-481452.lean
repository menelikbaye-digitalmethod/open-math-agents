import Mathlib

/-! # Discriminants and lattices in Algebraic geometry vs Geometry of numbers
https://mathoverflow.net/questions/481452
-/
namespace OMA.S_mo_481452
open NumberField MeasureTheory

noncomputable def integerCovolume (K : Type*) [Field K] [NumberField K] : ℝ := by
  classical
  exact ZLattice.covolume (mixedEmbedding.integerLattice K) (volume : Measure (mixedEmbedding.mixedSpace K))

theorem main : ∀ (K : Type*) [Field K] [NumberField K],
    ∃ D : ℤ, (D : ℝ) = ((2 : ℝ) ^ InfinitePlace.nrComplexPlaces K * integerCovolume K) ^ 2 ∧
      D = |discr K| ∧ ∀ p : ℤ, Prime p →
        (¬ p ∣ D ↔ ∀ (P : Ideal (RingOfIntegers K)) (_ : P.IsPrime),
          (p : RingOfIntegers K) ∈ P → Algebra.IsUnramifiedAt ℤ P) := by sorry

end OMA.S_mo_481452
