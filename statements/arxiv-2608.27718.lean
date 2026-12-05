import Mathlib

namespace OMA.S_arxiv_2608_27718

abbrev SymmetricGroup (n : ℕ) := Equiv.Perm (Fin n)

def ZeroFree {n : ℕ} (K : ConjClasses (SymmetricGroup n)) : Prop :=
  ∀ g : SymmetricGroup n, ConjClasses.mk g = K →
    ∀ (d : ℕ) (ρ : Representation ℂ (SymmetricGroup n) (Fin d → ℂ)),
      ρ.IsIrreducible → ρ.character g ≠ 0

noncomputable def zeroFreeCount (n : ℕ) : ℕ :=
  Nat.card {K : ConjClasses (SymmetricGroup n) // ZeroFree K}

/-- The conjecture in Section 7 on zero-free columns of symmetric group character tables. -/
theorem main :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ n : ℕ, 0 < n → (zeroFreeCount n : ℝ) ≤ C * Real.rpow (n : ℝ) ε := by
  sorry

end OMA.S_arxiv_2608_27718
