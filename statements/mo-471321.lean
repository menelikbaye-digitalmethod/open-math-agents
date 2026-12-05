import Mathlib

namespace OMA.S_mo_471321

def energy {n : ℕ} (v : Fin n → ℤ) : ℤ := ∑ i, v i ^ 2

noncomputable def projection {n : ℕ} (y : Fin n → ℝ) (v : Fin n → ℤ) : ℝ :=
  ∑ i, (v i : ℝ) * y i

/-- The two exponents record squared length and scalar projection, respectively. -/
noncomputable def theta {n : ℕ} (m : ℕ) (y : Fin n → ℝ) : AddMonoidAlgebra ℕ (ℤ × ℝ) :=
  ∏ i, ∑ a ∈ Finset.Icc (-(m : ℤ)) (m : ℤ),
    AddMonoidAlgebra.single (a^2, (a : ℝ) * y i) 1

theorem main : ∀ (n m : ℕ) (y : Fin n → ℝ) (z : ℝ),
    (∃ v : Fin n → ℤ, energy v = m) →
    (({v : Fin n → ℤ | energy v = m ∧ projection y v = z} : Set _).ncard : ℚ) /
        (({v : Fin n → ℤ | energy v = m} : Set _).ncard : ℚ) =
    (((theta m y).coeff ((m : ℤ), z) : ℕ) : ℚ) /
        (((theta m (0 : Fin n → ℝ)).coeff ((m : ℤ), 0) : ℕ) : ℚ) := by sorry

end OMA.S_mo_471321
