import Mathlib

namespace OMA.S_mo_261370

open Filter Topology

/-- A `ℤ₂`-grading on a (possibly non-unital) `C*`-algebra `A` is an involutive
`*`-automorphism `α : A →⋆ₙₐ[ℂ] A`. -/
def IsZ2Grading {A : Type} [NonUnitalCStarAlgebra A] (α : A →⋆ₙₐ[ℂ] A) : Prop :=
  ∀ x : A, α (α x) = x

/-- A closed `ℤ₂`-graded `C*`-subalgebra of `(A, α)` is a norm-closed non-unital `*`-subalgebra
invariant under the grading automorphism `α`. -/
def IsGradedCStarSubalgebra {A : Type} [NonUnitalCStarAlgebra A]
    (α : A →⋆ₙₐ[ℂ] A) (B : NonUnitalStarSubalgebra ℂ A) : Prop :=
  IsClosed (B : Set A) ∧ ∀ x ∈ B, α x ∈ B

/-- A (possibly non-unital) `C*`-algebra `B` is `σ`-unital if it admits a countable increasing
approximate unit of positive contractions with respect to its canonical spectral order. -/
def IsSigmaUnital (B : Type) [NonUnitalCStarAlgebra B] : Prop :=
  let _ : PartialOrder B := CStarAlgebra.spectralOrder B
  ∃ u : ℕ → B, Monotone u ∧ (∀ n : ℕ, 0 ≤ u n ∧ ‖u n‖ ≤ 1) ∧
    ∀ b : B, Tendsto (fun n => u n * b) atTop (𝓝 b) ∧ Tendsto (fun n => b * u n) atTop (𝓝 b)

/-- MathOverflow 261370 (Separable `σ`-unital sub-`C*`-algebras):
1. Negative answer to the proposed containment: there exists a unital `ℤ₂`-graded `C*`-algebra
   `(A, α)` and a `σ`-unital closed `ℤ₂`-graded `C*`-subalgebra `A_σ ⊆ A` that is not contained
   in any separable `C*`-subalgebra `A_s ⊆ A` (in particular, no separable closed `ℤ₂`-graded
   `C*`-subalgebra contains `A_σ`).
2. Reverse inclusion: every separable (possibly non-unital) `ℤ₂`-graded `C*`-algebra `(B, α)` is
   `σ`-unital, and in fact admits a countable increasing approximate unit of even (`α`-invariant)
   positive contractions.
3. Directed exhaustion: for every (possibly non-unital) `ℤ₂`-graded `C*`-algebra `(A, α)`, every
   countable subset `S ⊆ A` is contained in a separable closed `ℤ₂`-graded `C*`-subalgebra
   `A_s ⊆ A`. -/
theorem main :
    (∃ (A : Type) (_ : CStarAlgebra A) (α : A →⋆ₙₐ[ℂ] A) (A_σ : NonUnitalStarSubalgebra ℂ A)
      (_ : IsClosed (A_σ : Set A)),
      IsZ2Grading α ∧
      IsGradedCStarSubalgebra α A_σ ∧
      IsSigmaUnital A_σ ∧
      ∀ A_s : NonUnitalStarSubalgebra ℂ A,
        A_σ ≤ A_s → ¬ TopologicalSpace.SeparableSpace A_s) ∧
    (∀ (B : Type) [NonUnitalCStarAlgebra B] (α : B →⋆ₙₐ[ℂ] B),
      IsZ2Grading α →
      TopologicalSpace.SeparableSpace B →
      let _ : PartialOrder B := CStarAlgebra.spectralOrder B
      ∃ u : ℕ → B, Monotone u ∧
        (∀ n : ℕ, 0 ≤ u n ∧ ‖u n‖ ≤ 1 ∧ α (u n) = u n) ∧
        ∀ b : B,
          Tendsto (fun n => u n * b) atTop (𝓝 b) ∧ Tendsto (fun n => b * u n) atTop (𝓝 b)) ∧
    (∀ (A : Type) [NonUnitalCStarAlgebra A] (α : A →⋆ₙₐ[ℂ] A),
      IsZ2Grading α →
      ∀ S : Set A, S.Countable →
        ∃ A_s : NonUnitalStarSubalgebra ℂ A,
          IsGradedCStarSubalgebra α A_s ∧
          TopologicalSpace.SeparableSpace A_s ∧
          S ⊆ (A_s : Set A)) := by
  sorry

end OMA.S_mo_261370
