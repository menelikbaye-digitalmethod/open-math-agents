import Mathlib

/-! Source: https://mathoverflow.net/questions/336335 (the proposed determinant bound). -/

namespace OMA.S_mo_336335

open Matrix

def Points {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (p N : Fin n → ℕ) :=
  {x : (i : Fin n) → Fin (N i + 1) //
    ∀ i, (p i : ℤ) ∣ ∑ j, A i j * ((x j).val : ℤ)}

theorem main : ∀ n : ℕ, ∃ (C : ℝ) (P : ℕ), 0 ≤ C ∧
    ∀ (A : Matrix (Fin n) (Fin n) ℤ) (p N : Fin n → ℕ),
    A.det ≠ 0 → (∀ i, (p i).Prime ∧ P ≤ p i) → Function.Injective p →
    ∃ σ : Equiv.Perm (Fin n),
      (Nat.card (Points A p N) : ℝ) ≤ C * (A.det.natAbs : ℝ) *
        ∏ i, ((N i : ℝ) / (p (σ i) : ℝ) + 1) := by sorry

end OMA.S_mo_336335
