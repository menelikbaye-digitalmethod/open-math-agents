import Mathlib

namespace OMA.S_mo_269868

open SchwartzMap
open scoped FourierTransform

/-- The Euclidean plane `ℝ²`. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The space of complex-valued Schwartz functions on the plane. -/
abbrev SPlane := 𝓢(Plane, ℂ)

/-- Pointwise multiplication `m₁` on `𝓢(ℝ², ℂ)`. -/
noncomputable def m1 (f g : SPlane) : SPlane :=
  SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) f g

/-- Convolution multiplication `m₂` on `𝓢(ℝ², ℂ)`. -/
noncomputable def m2 (f g : SPlane) : SPlane :=
  SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) f g

/-- A subset of `𝓢(ℝ², ℂ)` is an `m₁`-subalgebra if it is closed under linear
combinations and pointwise multiplication. -/
def IsM1Subalgebra (A : Set SPlane) : Prop :=
  0 ∈ A ∧
  (∀ f ∈ A, ∀ g ∈ A, f + g ∈ A) ∧
  (∀ (c : ℂ), ∀ f ∈ A, c • f ∈ A) ∧
  (∀ f ∈ A, ∀ g ∈ A, m1 f g ∈ A)

/-- A subset of `𝓢(ℝ², ℂ)` is an `m₂`-subalgebra if it is closed under linear
combinations and convolution multiplication. -/
def IsM2Subalgebra (B : Set SPlane) : Prop :=
  0 ∈ B ∧
  (∀ f ∈ B, ∀ g ∈ B, f + g ∈ B) ∧
  (∀ (c : ℂ), ∀ f ∈ B, c • f ∈ B) ∧
  (∀ f ∈ B, ∀ g ∈ B, m2 f g ∈ B)

/-- A subset `A ⊆ 𝓢(ℝ², ℂ)` separates compact subsets of `ℝ²` if for every finite
family of pairwise disjoint compact subsets `K₁, …, Kₙ ⊆ ℝ²`, there is `f ∈ A`
whose images `f(Kᵢ)` are pairwise disjoint. -/
def SeparatesCompacts (A : Set SPlane) : Prop :=
  ∀ (n : ℕ) (K : Fin n → Set Plane),
    (∀ i, IsCompact (K i)) →
    Pairwise (fun i j => Disjoint (K i) (K j)) →
    ∃ f ∈ A, Pairwise (fun i j => Disjoint (f '' K i) (f '' K j))

/-- Claim that the Fourier transform gives a bijective correspondence between
separating `m₁`-subalgebras of `𝓢(ℝ², ℂ)` and separating `m₂`-subalgebras of `𝓢(ℝ², ℂ)`. -/
theorem main :
    (∀ A : Set SPlane, IsM1Subalgebra A →
      (SeparatesCompacts A ↔ SeparatesCompacts ((𝓕 : SPlane → SPlane) '' A))) ∧
    (∀ B : Set SPlane, IsM2Subalgebra B →
      (SeparatesCompacts B ↔ SeparatesCompacts ((𝓕⁻ : SPlane → SPlane) '' B))) := by
  sorry

end OMA.S_mo_269868
