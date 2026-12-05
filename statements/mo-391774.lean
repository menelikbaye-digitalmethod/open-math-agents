import Mathlib

/-!
# Bounded Diophantine sets

Source: https://mathoverflow.net/questions/391774
Credit: @CBaquero

The input and every auxiliary variable range over the integers. The bound on the
number of witness tuples is uniform in the input. The two conjuncts express
the affirmative answers to the two questions in the source.
-/

namespace OMA.S_mo_391774

/-- The integer input occupies the first variable, followed by the witness coordinates. -/
def witnesses {k : ℕ} (P : MvPolynomial (Fin (k + 1)) ℤ) (n : ℤ) :
    Set (Fin k → ℤ) :=
  {v | MvPolynomial.eval (Fin.cons n v) P = 0}

/-- One polynomial represents membership with at most `N` witnesses per input. -/
def representedWithBound (S : Set ℤ) (N : ℕ) : Prop :=
  ∃ (k : ℕ) (P : MvPolynomial (Fin (k + 1)) ℤ), ∀ n : ℤ,
    (n ∈ S ↔ (witnesses P n).Nonempty) ∧ (witnesses P n).encard ≤ N

def boundedDiophantine (S : Set ℤ) : Prop := ∃ N : ℕ, representedWithBound S N

theorem main :
    (∀ S : Set ℤ, boundedDiophantine S ↔ representedWithBound S 1) ∧
      boundedDiophantine {n : ℤ | 0 ≤ n} := by
  sorry

end OMA.S_mo_391774

