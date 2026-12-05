import Mathlib

/-!
# Bounded homogeneous quartics

Source: https://mathoverflow.net/questions/17712
Credit: @edjez
Reference: L. Qi, Eigenvalues of a real supersymmetric tensor (2005), Theorem 5.
https://doi.org/10.1016/j.jsc.2005.05.007

The coefficient criterion excludes negative real eigenvalues with a real
unit eigenvector (Z-eigenvalues). The eigenvector equations are cubic.
-/

namespace OMA.S_mo_17712

abbrev Coeff (N : ℕ) := Fin N → Fin N → Fin N → Fin N → ℝ

-- Adjacent transpositions generate all permutations of the four slots.
def TotallySymmetric {N : ℕ} (A : Coeff N) : Prop :=
  ∀ i j k l, A i j k l = A j i k l ∧
    A i j k l = A i k j l ∧ A i j k l = A i j l k

noncomputable def quartic {N : ℕ} (A : Coeff N) (x : Fin N → ℝ) : ℝ :=
  ∑ i, ∑ j, ∑ k, ∑ l, A i j k l * x i * x j * x k * x l

def IsRealUnitEigenvalue {N : ℕ} (A : Coeff N) (r : ℝ) : Prop :=
  ∃ x : Fin N → ℝ, (∑ i, x i ^ 2) = 1 ∧
    ∀ i, (∑ j, ∑ k, ∑ l, A i j k l * x j * x k * x l) = r * x i

theorem main : ∀ (N : ℕ) (A : Coeff N), TotallySymmetric A →
    ((∃ b : ℝ, ∀ x : Fin N → ℝ, b ≤ quartic A x) ↔
      ∀ r : ℝ, IsRealUnitEigenvalue A r → 0 ≤ r) := by
  sorry

end OMA.S_mo_17712
