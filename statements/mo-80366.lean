import Mathlib

/-!
# Rational invariants of simultaneous orthogonal diagonalization

Source: https://mathoverflow.net/questions/80366

For real symmetric matrices of simple spectrum, form the matrix whose
columns are the vectorizations of I,A,...,A^(n−1). The entries of its
column-space orthogonal projector are rational functions defined on the
whole simple-spectrum locus. Their common fibers are exactly the
simultaneous diagonalization classes.

A smaller chart fixes the diagonal of a representative and records its
strictly upper-triangular entries. This works wherever taking diagonals
is invertible on the commutant and the representative has simple
spectrum. Every diagonal matrix of simple spectrum supplies such a
chart. Even in dimension two, no single continuous real invariant
separates the classes on the entire simple-spectrum locus.
-/

namespace OMA.S_mo_80366

open Matrix

abbrev Square (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

/-- Real symmetric matrices with pairwise distinct eigenvalues. -/
def Simple {n : ℕ} (A : Square n) : Prop :=
  ∃ h : A.IsHermitian, Function.Injective h.eigenvalues

/-- The linear combination of the first n powers. -/
noncomputable def powerCombination {n : ℕ} (A : Square n) (v : Fin n → ℝ) : Square n :=
  ∑ k : Fin n, v k • A ^ (k : ℕ)

/-- Flatten the power matrices into columns indexed by their exponents. -/
noncomputable def powerColumns {n : ℕ} (A : Square n) : Matrix (Fin n × Fin n) (Fin n) ℝ :=
  Matrix.of fun i k => (A ^ (k : ℕ)) i.1 i.2

/-- The Gram matrix of the vectorized powers. -/
noncomputable def powerGram {n : ℕ} (A : Square n) : Square n :=
  @HMul.hMul _ _ _ Matrix.instHMulOfFintypeOfMulOfAddCommMonoid
    (powerColumns A).transpose (powerColumns A)

/-- The rational invariant formed by orthogonal projection onto the commutant. -/
noncomputable def invariant {n : ℕ} (A : Square n) : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ :=
  @HMul.hMul _ _ _ Matrix.instHMulOfFintypeOfMulOfAddCommMonoid
    (@HMul.hMul _ _ _ Matrix.instHMulOfFintypeOfMulOfAddCommMonoid
      (powerColumns A) (powerGram A)⁻¹) (powerColumns A).transpose

/-- Taking the diagonal of a linear combination of the powers. -/
noncomputable def diagonalColumns {n : ℕ} (A : Square n) : Square n :=
  Matrix.of fun i k => (A ^ (k : ℕ)) i i

/-- The unique matrix in the commutant with the prescribed diagonal on this chart. -/
noncomputable def representative {n : ℕ} (d : Fin n → ℝ) (A : Square n) : Square n :=
  powerCombination A ((diagonalColumns A)⁻¹ *ᵥ d)

theorem main :
    (∀ n : ℕ, ∀ A : Square n, Simple A → (powerGram A).det ≠ 0 ∧
      (invariant A).transpose = invariant A ∧ invariant A * invariant A = invariant A ∧
      ∀ B : Square n, Simple B → (invariant A = invariant B ↔ Commute A B)) ∧
    (∀ n : ℕ, ∀ d : Fin n → ℝ,
      (Function.Injective d → Simple (Matrix.diagonal d) ∧ (diagonalColumns (Matrix.diagonal d)).det ≠ 0 ∧
        representative d (Matrix.diagonal d) = Matrix.diagonal d) ∧
      ∀ A B : Square n, Simple A → Simple B →
        (diagonalColumns A).det ≠ 0 → (diagonalColumns B).det ≠ 0 →
        Simple (representative d A) → Simple (representative d B) →
        ((∀ i j : Fin n, i < j → representative d A i j = representative d B i j) ↔ Commute A B)) ∧
    (¬ ∃ f : Square 2 → ℝ, ContinuousOn f {A | Simple A} ∧
      ∀ A B : Square 2, Simple A → Simple B → (f A = f B ↔ Commute A B)) := by
  sorry

end OMA.S_mo_80366
