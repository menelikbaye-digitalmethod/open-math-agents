import Mathlib

/-!
# A374242: a(n) is the minimal absolute value of the determinant of a nonsingular n X n symmetric Toeplitz matrix having 1 on the main diagonal and all the integers 1, 2, ..., n-1 off-diagonal.

Source: https://oeis.org/A374242
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A374242 (Stefano Spezia, Jul 01 2024): Conjecture: all
the terms are odd.

Conventions:
* The sequence has offset 3 (data 1, 1, 3, 9, 3, 1, 5, 9, 1, 1, 1, 1, ...).
* A symmetric Toeplitz n X n matrix with 1 on the main diagonal and all of 1, ..., n-1
  off-diagonal is determined by a permutation σ of `Fin (n - 1)`: the entry at (i, j) with |i - j|
  = k >= 1 is σ(k-1) + 1, and the diagonal entry is 1 (helper `toep`; |i - j| is `Int.natAbs (i -
  j)`). Its determinant is taken in `ℤ`.
* a(n) is the least |det| over the nonsingular such matrices; the conjecture says that this least
  value is odd for every n >= 3 (the offset), stated for every least element (`IsLeast`).
-/

namespace OMA.S_oeis_a374242

/-- The symmetric Toeplitz matrix with diagonal 1 and value σ(k-1) + 1 on the k-th
off-diagonal (the last branch, value 0, never occurs since |i - j| <= n - 1). -/
def toep {n : ℕ} (σ : Equiv.Perm (Fin (n - 1))) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j =>
    let k := Int.natAbs ((i.val : ℤ) - j.val)
    if k = 0 then 1 else if hk : k - 1 < n - 1 then ((σ ⟨k - 1, hk⟩).val + 1 : ℤ) else 0

/-- The conjecture recorded in A374242. -/
theorem main : ∀ n : ℕ, 3 ≤ n → ∀ m : ℕ,
    IsLeast {d : ℕ | ∃ σ : Equiv.Perm (Fin (n - 1)), (toep σ).det ≠ 0 ∧
      d = ((toep σ).det).natAbs} m →
    Odd m := by
  sorry

end OMA.S_oeis_a374242
