import Mathlib

/-!
# Are the signed permutation matrices a maximal closed subgroup of `O(n)`?

Source: https://mathoverflow.net/questions/485273
Credit: @petepp2

The signed permutation matrices form a subgroup of `O(n)` of order `n! 2ⁿ` (the hyperoctahedral
group). It is a maximal closed subgroup of `O(3)` (the full octahedral group), but not of `O(2)` or
`O(4)`. The question asks: is it a maximal closed subgroup of `O(n)` if and only if `n ≠ 2, 4`?

We state this for `n ≥ 3` (for `n = 1` the subgroup is all of `O(1)`). An orthogonal matrix is a
signed permutation matrix iff all its entries lie in `{0, 1, -1}`. Maximal closed means: every
closed subgroup containing it is either it or the whole group.
-/

namespace OMA.S_mo_485273

/-- The signed permutation matrices inside `O(n)`. -/
def signedPerms (n : ℕ) : Set (Matrix.orthogonalGroup (Fin n) ℝ) :=
  {g | ∀ i j, (g : Matrix (Fin n) (Fin n) ℝ) i j = 0 ∨ (g : Matrix (Fin n) (Fin n) ℝ) i j = 1 ∨
    (g : Matrix (Fin n) (Fin n) ℝ) i j = -1}

/-- MathOverflow 485273: for `n ≥ 3`, the signed permutation matrices form a maximal closed
subgroup of `O(n)` if and only if `n ≠ 4`. -/
theorem main : ∀ n : ℕ, 3 ≤ n →
    ((∀ K : Subgroup (Matrix.orthogonalGroup (Fin n) ℝ),
      IsClosed (K : Set (Matrix.orthogonalGroup (Fin n) ℝ)) →
      signedPerms n ⊆ (K : Set (Matrix.orthogonalGroup (Fin n) ℝ)) →
        (K : Set (Matrix.orthogonalGroup (Fin n) ℝ)) = signedPerms n ∨ K = ⊤) ↔ n ≠ 4) := by
  sorry

end OMA.S_mo_485273
