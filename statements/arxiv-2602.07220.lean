import Mathlib

/-!
# Toric symmetry and minimum symplectic mean width

Jonghyeon Ahn and Ely Kerman, *On the Symplectic Capacity and Mean Width
of Convex Bodies*, Conjecture 3.8. https://arxiv.org/abs/2602.07220

The standard symplectic form is the imaginary part of the Hermitian
inner product. Directional width is written as the supremum over
differences of pairs of points, equivalently the sum of two opposite
support functions. The infimum condition is written as comparison
with every symplectic image, since the identity belongs to the group.
-/

namespace OMA.S_arxiv_2602_07220

open Set MeasureTheory Metric
open scoped InnerProductSpace

abbrev Space (n : ℕ) := EuclideanSpace ℂ (Fin n)

noncomputable def symplecticForm {n : ℕ} (v w : Space n) : ℝ :=
  (inner ℂ v w).im

def IsSymplectic {n : ℕ} (f : Space n → Space n) : Prop :=
  ContDiff ℝ ⊤ f ∧
  (∃ g : Space n → Space n, ContDiff ℝ ⊤ g ∧
    Function.LeftInverse g f ∧ Function.RightInverse g f) ∧
  ∀ x v w, symplecticForm (fderiv ℝ f x v) (fderiv ℝ f x w) = symplecticForm v w

noncomputable def sphereProbability (n : ℕ) : Measure (sphere (0 : Space n) 1) :=
  let σ := (volume : Measure (Space n)).toSphere
  (σ univ)⁻¹ • σ

noncomputable def directionalWidth {n : ℕ} (K : Set (Space n)) (u : Space n) : ℝ :=
  sSup {r | ∃ x ∈ K, ∃ y ∈ K, r = (inner ℂ (x-y) u).re}

noncomputable def meanWidth {n : ℕ} (K : Set (Space n)) : ℝ :=
  ∫ u : sphere (0 : Space n) 1, directionalWidth K u ∂sphereProbability n

def MinimalWidth {n : ℕ} (K : Set (Space n)) : Prop :=
  ∀ f : Space n → Space n, IsSymplectic f → meanWidth K ≤ meanWidth (f '' K)

def rotate {n : ℕ} (z : Fin n → ℂ) (x : Space n) : Space n :=
  WithLp.toLp 2 (fun i => z i * x i)

def Toric {n : ℕ} (K : Set (Space n)) : Prop :=
  ∀ z : Fin n → ℂ, (∀ i, ‖z i‖ = 1) → rotate z '' K = K

theorem main :
    ∀ (n : ℕ), 0 < n → ∀ K : Set (Space n), IsCompact K → Convex ℝ K →
      (interior K).Nonempty →
      (MinimalWidth K ↔ ∃ Q : Space n ≃ₗᵢ[ℂ] Space n, Toric (Q '' K)) := by
  sorry

end OMA.S_arxiv_2602_07220
