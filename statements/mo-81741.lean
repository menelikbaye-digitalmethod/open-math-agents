import Mathlib

/-!
# Approximate action of unitary matrix with permutation matrix

Source: https://mathoverflow.net/questions/81741
Credit: @marcusbuffett

The Frobenius objective can be minimized exactly by comparing real correlation
scores over permutations. Each score uses only entries of the target matrix
and the reindexed entries of the symmetric input. The permutation matrix convention below indexes each output row by its
source row.
-/

namespace OMA.S_mo_81741

open scoped BigOperators Matrix

/-- The squared Frobenius distance to the permutation conjugate of the input. -/
noncomputable def loss {n : ℕ} (T B : Matrix (Fin n) (Fin n) ℂ)
    (p : Equiv.Perm (Fin n)) : ℝ :=
  ∑ i, ∑ j, Complex.normSq (T i j - B (p i) (p j))

/-- The real Frobenius correlation with the permutation conjugate. -/
noncomputable def score {n : ℕ} (T B : Matrix (Fin n) (Fin n) ℂ)
    (p : Equiv.Perm (Fin n)) : ℝ :=
  ∑ i, ∑ j, (T i j * star (B (p i) (p j))).re

theorem main :
    ∀ (n : ℕ) (Q B : Matrix (Fin n) (Fin n) ℂ),
      Q * Qᴴ = 1 → Bᵀ = B →
      let T := Q * B * Qᵀ
      (∀ p : Equiv.Perm (Fin n), loss T B p =
        ∑ i, ∑ j, Complex.normSq
          (T i j - (p.permMatrix ℂ * B * (p.permMatrix ℂ)ᵀ) i j)) ∧
      (∀ p q, loss T B p ≤ loss T B q ↔ score T B q ≤ score T B p) ∧
      ∃ p : Equiv.Perm (Fin n), ∀ q, loss T B p ≤ loss T B q := by
  sorry

end OMA.S_mo_81741
