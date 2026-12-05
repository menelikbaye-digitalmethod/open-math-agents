import Mathlib

namespace OMA.S_mo_414650

/-- Nonsingular ternary matrices whose distinct rows are orthogonal. -/
def OrthogonalTernary (n : ℕ) :=
  {A : Matrix (Fin n) (Fin n) ℚ //
    (∀ i j, A i j = -1 ∨ A i j = 0 ∨ A i j = 1) ∧
    A.det ≠ 0 ∧ ∀ i j, i ≠ j → ∑ k, A i k * A j k = 0}

/-- One simultaneous choice of row and column permutations and sign changes. -/
def SignedPermutation {n : ℕ} (A B : OrthogonalTernary n) : Prop :=
  ∃ (p q : Equiv.Perm (Fin n)) (s t : Fin n → ℚ),
    (∀ i, s i = 1 ∨ s i = -1) ∧ (∀ j, t j = 1 ∨ t j = -1) ∧
    ∀ i j, B.val i j = s i * A.val (p i) (q j) * t j

/-- In size n+1, the number of inequivalent matrices is at most
2^(n+1) times 3^(n(n+1)), by taking a nonnegative first row. -/
theorem main :
    ∀ (n : ℕ),
    Nat.card (Quot (@SignedPermutation (n + 1))) ≤
      2 ^ (n + 1) * 3 ^ (n * (n + 1)) := by
  sorry

end OMA.S_mo_414650
