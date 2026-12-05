import Mathlib

/-!
# Commuting Cartan matrices and the symplectic relation

Yuma Mizuno, *Difference equations arising from cluster algebras*,
Proposition 4.4. https://arxiv.org/abs/1912.05710

For two Cartan matrices sharing a positive diagonal right symmetrizer,
the symplectic relation of the associated T-datum is equivalent to
commutation. The two interior coefficient matrices must also have
disjoint support. We state the criterion including that support condition,
writing the Laurent symplectic identity after canceling the factors z and z⁻¹.
-/

namespace OMA.S_arxiv_1912_05710

def interior {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) : Matrix (Fin n) (Fin n) ℚ :=
  (2 : ℚ) • 1 - A

def normalized {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) (z : ℚ) :
    Matrix (Fin n) (Fin n) ℚ :=
  (z + z⁻¹) • 1 - interior A

theorem main : ∀ n : ℕ, ∀ A B : Matrix (Fin n) (Fin n) ℚ,
    ∀ d : Fin n → ℚ, (∀ i, 0 < d i) →
    (A * Matrix.diagonal d).IsSymm → (B * Matrix.diagonal d).IsSymm →
    (((∀ z : ℚ, z ≠ 0 →
      normalized A z * Matrix.diagonal d * (normalized B z).transpose =
      normalized B z * Matrix.diagonal d * (normalized A z).transpose) ∧
      (∀ i j, interior A i j * interior B i j = 0)) ↔
      A * B = B * A ∧ (∀ i j, interior A i j * interior B i j = 0)) := by
  sorry

end OMA.S_arxiv_1912_05710
