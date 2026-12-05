import OMAReductions.R_oeis_a356490_R1

/-!
Reversing the second half of the indices puts the even-order prime Toeplitz
matrix in the block form [A B; B A]. Its determinant is the product of the
determinants on the symmetric and antisymmetric halves.
-/

namespace OMA.R_oeis_a356490_R1_H2_R1

open Matrix OMA.S_oeis_a356490

private theorem det_block {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℤ) :
    (fromBlocks A B B A).det = (A + B).det * (A - B).det := by
  have h :
      fromBlocks (1 : Matrix (Fin m) (Fin m) ℤ) 0 (-1) 1 *
          fromBlocks A B B A * fromBlocks 1 0 1 1 =
        fromBlocks (A + B) B 0 (A - B) := by
    simp only [fromBlocks_multiply, one_mul, zero_mul, zero_add, neg_mul,
      mul_one, mul_zero, add_zero, sub_eq_add_neg]
    congr 1 <;> abel
  simpa only [det_mul, det_fromBlocks_zero₁₂, det_fromBlocks_zero₂₁, det_one, one_mul, mul_one]
    using congrArg Matrix.det h

private theorem det_even (m : ℕ) :
    (M (m + m)).det =
      (M m + Matrix.of (fun i j : Fin m =>
        (Nat.nth Nat.Prime (m + m - 1 - i.val - j.val) : ℤ))).det *
      (M m - Matrix.of (fun i j : Fin m =>
        (Nat.nth Nat.Prime (m + m - 1 - i.val - j.val) : ℤ))).det := by
  let e : Fin m ⊕ Fin m ≃ Fin (m + m) :=
    (Equiv.sumCongr (Equiv.refl (Fin m)) Fin.revPerm).trans finSumFinEquiv
  have hl (i : Fin m) : (e (Sum.inl i)).val = i.val := rfl
  have hr (i : Fin m) : (e (Sum.inr i)).val = m + m - 1 - i.val := by
    change m + i.rev.val = _
    rw [Fin.val_rev]
    omega
  have hB : ∀ i j : Fin m,
      (((e (Sum.inl i) : Fin (m + m)) : ℤ) - (e (Sum.inr j) : ℤ)).natAbs =
        m + m - 1 - i.val - j.val := by
    intro i j
    rw [hl, hr]
    omega
  have hA : ∀ i j : Fin m,
      (((e (Sum.inr i) : Fin (m + m)) : ℤ) - (e (Sum.inr j) : ℤ)).natAbs =
        ((i : ℤ) - (j : ℤ)).natAbs := by
    intro i j
    rw [hr, hr, ← Int.natAbs_neg (↑i.val - ↑j.val : ℤ)]
    congr 1
    omega
  have hM : (M (m + m)).submatrix e e =
      fromBlocks (M m)
        (Matrix.of (fun i j : Fin m => (Nat.nth Nat.Prime (m + m - 1 - i.val - j.val) : ℤ)))
        (Matrix.of (fun i j : Fin m => (Nat.nth Nat.Prime (m + m - 1 - i.val - j.val) : ℤ)))
        (M m) := by
    ext (i | i) (j | j)
    · rfl
    · simp only [submatrix_apply, M, of_apply, fromBlocks_apply₁₂, hB]
    · rw [submatrix_apply, OMA.R_oeis_a356490_R1.sym_entry]
      simp only [M, of_apply, fromBlocks_apply₂₁, hB]
      congr 2
      omega
    · simp only [submatrix_apply, M, of_apply, fromBlocks_apply₂₂, hA]
  rw [← det_submatrix_equiv_self e, hM, det_block]

/-- The determinant on the symmetric half is never a unit from order six on. -/
def H1 : Prop :=
  ∀ m : ℕ, 3 ≤ m →
    (M m + Matrix.of (fun i j : Fin m =>
      (Nat.nth Nat.Prime (m + m - 1 - i.val - j.val) : ℤ))).det.natAbs ≠ 1

/-- The determinant on the antisymmetric half is never a unit from order six on. -/
def H2 : Prop :=
  ∀ m : ℕ, 3 ≤ m →
    (M m - Matrix.of (fun i j : Fin m =>
      (Nat.nth Nat.Prime (m + m - 1 - i.val - j.val) : ℤ))).det.natAbs ≠ 1

theorem main : H1 → H2 → OMA.R_oeis_a356490_R1.H2 := by
  intro hp hm n hn he hprime
  obtain ⟨m, rfl⟩ := he
  rw [det_even, Int.natAbs_mul, Nat.prime_mul_iff] at hprime
  exact hprime.elim (fun h => hm m (by omega) h.2) (fun h => hp m (by omega) h.2)

end OMA.R_oeis_a356490_R1_H2_R1
