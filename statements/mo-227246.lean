import Mathlib

/-! MathOverflow 227246, user76479, “A combinatorial problem”
(https://mathoverflow.net/questions/227246). The question asks whether
exponential side length in `n^γ` is achievable. Submatrices use arbitrary
row and column subsets, read in their inherited order. We give a linear
upper bound in the minimum allowed side length, hence a negative answer;
in particular eventually no matrix exists when `0 < γ < 1` (including
the proposed `0 < γ < 1/2`). No sharp extremum for other γ is asserted. -/
namespace OMA.S_mo_227246

/-- All square submatrix occurrences of size at least `r` are distinct. -/
def DistinctFrom {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (r : ℕ) : Prop :=
  ∀ k ≥ r, ∀ (i j i' j' : Fin k ↪o Fin m),
    A.submatrix i j = A.submatrix i' j' → i = i' ∧ j = j'

def Binary {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) : Prop :=
  ∀ i j, A i j = 0 ∨ A i j = 1

theorem main :
    (∀ (m r : ℕ) (A : Matrix (Fin m) (Fin m) ℝ),
      0 < r → Binary A → DistinctFrom A r → m ≤ 3 * r + 3) ∧
    (∀ γ : ℝ, 0 < γ → γ < 1 → ∀ᶠ n : ℕ in Filter.atTop,
      ¬ ∃ (m : ℕ) (A : Matrix (Fin m) (Fin m) ℝ),
        A.rank = n ∧ Binary A ∧ DistinctFrom A ⌈(n : ℝ) ^ γ⌉₊) := by
  sorry

end OMA.S_mo_227246
