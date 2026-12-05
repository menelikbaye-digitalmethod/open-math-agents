import Mathlib

/-!
# Cyclicity of polynomials in Dirichlet-type spaces of the ball

Vavitsas, "An overview of cyclicity in Dirichlet-type spaces in the unit ball",
Problem 2.1, https://arxiv.org/abs/2607.05997. See also Vavitsas and Zarvalis,
https://arxiv.org/abs/2405.03020.

Complex coordinates are represented by their real and imaginary parts.
The boundary-zero-set dimension is detected by smooth embedded patches.
Cyclicity is expressed by polynomial multiples approaching the constant one
in the weighted coefficient norm of Section 1.
-/

namespace OMA.S_arxiv_2607_05997

open scoped BigOperators ContDiff

abbrev RealCoordinates (n : ℕ) :=
  EuclideanSpace ℝ (Fin n ⊕ Fin n)

abbrev Polynomial (n : ℕ) := MvPolynomial (Fin n) ℂ

noncomputable def evaluate {n : ℕ} (P : Polynomial n) (x : RealCoordinates n) : ℂ :=
  MvPolynomial.eval (fun i => ⟨x (Sum.inl i), x (Sum.inr i)⟩) P

/-- A nonempty smooth patch with injective differential everywhere. -/
def ContainsPatch {n : ℕ} (S : Set (RealCoordinates n)) (d : ℕ) : Prop :=
  ∃ (U : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → RealCoordinates n),
    IsOpen U ∧ U.Nonempty ∧ ContDiffOn ℝ ∞ f U ∧ Set.InjOn f U ∧
      Set.MapsTo f U S ∧ ∀ x ∈ U, Function.Injective (fderiv ℝ f x)

noncomputable def dirichletNormSq {n : ℕ} (α : ℝ) (P : Polynomial n) : ℝ :=
  ∑ k ∈ P.support,
    let degree := ∑ i : Fin n, k i
    Real.rpow ((n + degree : ℕ) : ℝ) α *
      (((n - 1).factorial : ℝ) * (∏ i : Fin n, ((k i).factorial : ℝ)) /
        ((n - 1 + degree).factorial : ℝ)) *
      ‖MvPolynomial.coeff k P‖ ^ 2

def IsCyclic {n : ℕ} (α : ℝ) (P : Polynomial n) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ Q : Polynomial n, dirichletNormSq α (Q * P - 1) < ε

theorem main : ∀ (n m : ℕ) (α : ℝ) (P : Polynomial n), 2 ≤ m → m ≤ n →
    (∀ x : RealCoordinates n, ‖x‖ < 1 → evaluate P x ≠ 0) →
    let boundaryZeros : Set (RealCoordinates n) := {x | ‖x‖ = 1 ∧ evaluate P x = 0}
    ContainsPatch boundaryZeros (m - 1) →
    (∀ d : ℕ, m - 1 < d → ¬ ContainsPatch boundaryZeros d) →
    (IsCyclic α P ↔ α ≤ (2 * (n : ℝ) - ((m - 1 : ℕ) : ℝ)) / 2) := by
  sorry

end OMA.S_arxiv_2607_05997
