import Mathlib

/-! # Analytic version of the Cartan lemma
https://mathoverflow.net/questions/161823

We use the embedded presentation of real analytic manifolds (real analytic
embedding theorem). Local analytic changes of ambient coordinates straighten
M to a linear subspace. Covariant tensors on M are recorded in ambient
coordinates by their canonical representatives annihilating the Euclidean
normal space in each slot. In analytic straightening charts the orthogonal
tangent projector is analytic (the frame formula is J (Jᵀ J)⁻¹ Jᵀ), so
analyticity is precisely analyticity of these coefficients along M. Wedges
of canonical representatives are canonical representatives as well.
-/
namespace OMA.S_mo_161823

abbrev Amb (n : ℕ) := Fin n → ℝ

def Embedded {n : ℕ} (M : Set (Amb n)) : Prop :=
  ∀ x ∈ M, ∃ (e : OpenPartialHomeomorph (Amb n) (Amb n)) (L : Submodule ℝ (Amb n)),
    x ∈ e.source ∧ AnalyticOnNhd ℝ e e.source ∧ AnalyticOnNhd ℝ e.symm e.target ∧
    ∀ y ∈ e.source, y ∈ M ↔ e y ∈ L

def Normal {n : ℕ} (M : Set (Amb n)) (x v : Amb n) : Prop :=
  ∀ w ∈ tangentConeAt ℝ M x, ∑ i, v i * w i = 0

def One {n : ℕ} (M : Set (Amb n)) (a : Fin n → Amb n → ℝ) : Prop :=
  (∀ i, AnalyticOn ℝ (a i) M) ∧
  ∀ x ∈ M, ∀ v, Normal M x v → ∑ i, v i * a i x = 0

def Two {n : ℕ} (M : Set (Amb n)) (b : Fin n → Fin n → Amb n → ℝ) : Prop :=
  (∀ i j, AnalyticOn ℝ (b i j) M) ∧ (∀ x ∈ M, ∀ i j, b i j x = -b j i x) ∧
  ∀ x ∈ M, ∀ v, Normal M x v → ∀ i, ∑ j, v j * b i j x = 0

theorem main : ∀ (n : ℕ) (M : Set (Amb n)), Embedded M →
    ∀ (a : Fin n → Amb n → ℝ) (b : Fin n → Fin n → Amb n → ℝ),
    One M a → Two M b → (∀ x ∈ M, ∃ i, a i x ≠ 0) →
    (∀ x ∈ M, ∀ i j k, a i x * b j k x - a j x * b i k x + a k x * b i j x = 0) →
    ∃ g : Fin n → Amb n → ℝ, One M g ∧
      ∀ x ∈ M, ∀ i j, a i x * g j x - a j x * g i x = b i j x := by sorry

end OMA.S_mo_161823
