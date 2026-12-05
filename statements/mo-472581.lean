import Mathlib

/-! # A variant of Schwarz's theorem on generators of smooth G-invariant functions
https://mathoverflow.net/questions/472581

Sufficient conditions: compact-uniform density of invariant polynomials in the invariant
part, and a globally smooth generalized inverse for the polynomial generator map. -/
namespace OMA.S_mo_472581

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

def polyFns (n : ℕ) : Subalgebra ℝ (Space n → ℝ) :=
  Algebra.adjoin ℝ (Set.range (fun i : Fin n => fun x : Space n => x i))

def invariant {n : ℕ} (G : Subgroup (Space n ≃ₗᵢ[ℝ] Space n)) (f : Space n → ℝ) : Prop :=
  ∀ g ∈ G, ∀ x, f (g x) = f x

theorem main : ∀ (n k : ℕ), 0 < n → 0 < k →
    ∀ (G : Subgroup (Space n ≃ₗᵢ[ℝ] Space n)), G.carrier.Finite →
    ∀ (E : Subalgebra ℝ (Space n → ℝ)), (∀ f ∈ E, ContDiff ℝ ⊤ f) →
    ∀ Q : Fin k → Space n → ℝ,
    (∀ p, p ∈ Algebra.adjoin ℝ (Set.range Q) ↔ p ∈ E ∧ p ∈ polyFns n ∧ invariant G p) →
    (∀ f ∈ E, invariant G f → ∀ K : Set (Space n), IsCompact K → ∀ ε : ℝ, 0 < ε →
      ∃ p ∈ E, p ∈ polyFns n ∧ invariant G p ∧ ∀ x ∈ K, |p x - f x| < ε) →
    (∃ s : (Fin k → ℝ) → Space n, ContDiff ℝ ⊤ s ∧
      ∀ x i, Q i (s (fun j => Q j x)) = Q i x) →
    ∀ f ∈ E, invariant G f → ∃ g : (Fin k → ℝ) → ℝ, ContDiff ℝ ⊤ g ∧
      ∀ x, f x = g (fun i => Q i x) := by sorry

end OMA.S_mo_472581
