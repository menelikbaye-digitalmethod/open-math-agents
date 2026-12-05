import Mathlib

/-!
# Relation between polynomial convexity and Runge–Stein neighborhood bases

Source: https://mathoverflow.net/questions/416360
Credit: @marcusbuffett

Use the polynomial-hull characterization of Runge open subsets of
complex affine space. For each compact subset its polynomial hull
must stay inside the open set. This condition also implies
holomorphic convexity, hence the open set is Stein.
-/

namespace OMA.S_mo_416360

abbrev Point (n : ℕ) := Fin n → ℂ

def hull {n : ℕ} (K : Set (Point n)) : Set (Point n) :=
  {z | ∀ (p : MvPolynomial (Fin n) ℂ) (r : ℝ),
    (∀ x ∈ K, ‖MvPolynomial.eval x p‖ ≤ r) → ‖MvPolynomial.eval z p‖ ≤ r}

def RungeStein {n : ℕ} (U : Set (Point n)) : Prop :=
  IsOpen U ∧ ∀ K ⊆ U, IsCompact K → hull K ⊆ U

theorem main : ∀ (n : ℕ) (K : Set (Point n)), IsCompact K →
    (hull K = K ↔
      ∀ V : Set (Point n), IsOpen V → K ⊆ V →
        ∃ U : Set (Point n), RungeStein U ∧ K ⊆ U ∧ U ⊆ V) := by
  sorry

end OMA.S_mo_416360
