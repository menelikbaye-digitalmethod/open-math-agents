import OMAReductions.R_oeis_a087982_R1

namespace KraeuterAdmissibility

open Matrix OMA.S_oeis_a087982

/-- Subtract the all-ones last row from each of the other rows. The resulting
matrix is lower triangular with all diagonal entries nonzero. -/
private theorem det_ne_zero (n : ℕ) (hn : 5 ≤ n) : (kraeuterMatrix n).det ≠ 0 := by
  let t : Fin n := ⟨n - 1, by omega⟩
  let A := kraeuterMatrix n
  let L : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j =>
    (if i = j then 1 else 0) - (if i ≠ t ∧ j = t then 1 else 0)
  have tval : t.val + 1 = n := by dsimp [t]; omega
  have lastRow (j : Fin n) : A t j = 1 := by
    simp [A, kraeuterMatrix, tval]
  have belowLast {i : Fin n} (hi : i ≠ t) : i.val + 1 < n := by
    have hne : i.val ≠ t.val := fun e => hi (Fin.ext e)
    have hiBound := i.isLt
    omega
  have rowOp (i j : Fin n) : (L * A) i j = A i j - (if i = t then 0 else A t j) := by
    rw [Matrix.mul_apply]
    simp only [L, Matrix.of_apply, sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib]
    by_cases hi : i = t <;> simp [hi]
  have entries (i j : Fin n) :
      (L * A) i j = if i = t then 1 else if i = j then -2 else 0 := by
    rw [rowOp]
    by_cases hi : i = t
    · subst i
      simp [lastRow]
    · simp only [if_neg hi, lastRow]
      change (if i = j ∧ i.val + 1 < n then (-1 : ℤ) else 1) - 1 =
        if i = j then -2 else 0
      by_cases hij : i = j
      · have hp : i = j ∧ i.val + 1 < n := ⟨hij, belowLast hi⟩
        simp only [if_pos hp, if_pos hij]
        decide
      · simp [hij]
  have tri : (L * A).IsLowerTriangular := by
    intro i j hij
    have hlt : i.val < j.val := hij
    have hj := j.isLt
    have hi : i ≠ t := by
      intro e
      rw [e] at hlt
      omega
    have hne : i ≠ j := fun h => (ne_of_lt hlt) (congrArg Fin.val h)
    rw [entries, if_neg hi, if_neg hne]
  have hd : (L * A).det ≠ 0 := by
    rw [Matrix.det_of_isLowerTriangular _ tri]
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    rw [entries]
    by_cases hi : i = t <;> simp [hi]
  intro ha
  apply hd
  rw [Matrix.det_mul, show A.det = 0 from ha, mul_zero]

end KraeuterAdmissibility

theorem OMA.solution : OMA.R_oeis_a087982_R1.H1 := by
  intro n hn
  refine ⟨OMA.S_oeis_a087982.kraeuterMatrix n, ?_, KraeuterAdmissibility.det_ne_zero n hn, rfl⟩
  intro i j
  change (if i = j ∧ i.val + 1 < n then (-1 : ℤ) else 1) = 1 ∨
    (if i = j ∧ i.val + 1 < n then (-1 : ℤ) else 1) = -1
  split <;> simp


