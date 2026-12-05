import OMAStatements.S_mo_435791

/-!
Proof for mo-435791. Write `A = 1 + z̄` and `B = 1 - z̄`. From `z z̄ = 1` we get `z̄ z = 1`,
hence `A z = z + 1 = Ā` and `(iB) z = i (z - 1) = conj (iB)`; any row-wise mixture of `A` and
`iB` therefore satisfies `M̄ = M z`. The determinant is multilinear in the rows, so summing over
all row choices of `A` versus `B` gives `det (A + B) = det (2·1) = 2ⁿ ≠ 0`; some choice has
nonzero determinant, and multiplying the chosen `B` rows by `i` keeps it nonzero.
-/

open OMA.S_mo_435791 Matrix

theorem OMA.solution : type_of% @OMA.S_mo_435791.main := by
  refine ⟨fun n z hz => ?_, ?_⟩
  · classical
    have hz' : entryConj n z * z = 1 := mul_eq_one_comm.1 hz
    have hl : ∀ (M : Matrix (Fin n) (Fin n) ℂ) i j, entryConj n M i j = starRingEnd ℂ (M i j) :=
      fun M i j => rfl
    have hcc : ∀ M : Matrix (Fin n) (Fin n) ℂ, entryConj n (entryConj n M) = M := by
      intro M; ext i j; rw [hl, hl]; simp
    set A : Matrix (Fin n) (Fin n) ℂ := 1 + entryConj n z with hAdef
    set B : Matrix (Fin n) (Fin n) ℂ := 1 - entryConj n z with hBdef
    have hsum : (A + B).det = ∑ s : Finset (Fin n), Matrix.det (Matrix.of (s.piecewise A B)) :=
      (Matrix.detRowAlternating (n := Fin n) (R := ℂ)).toMultilinearMap.map_add_univ A B
    have hAB : A + B = (2 : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
      rw [hAdef, hBdef, two_smul]; abel
    have h2 : (A + B).det ≠ 0 := by
      rw [hAB, det_smul, det_one, mul_one]; exact pow_ne_zero _ two_ne_zero
    obtain ⟨s, -, hs⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hsum ▸ h2)
    refine ⟨s, ?_, ?_⟩
    · have hrc : rowCandidate z s =
          diagonal (fun i => if i ∈ s then (1 : ℂ) else Complex.I) * Matrix.of (s.piecewise A B) := by
        ext i j
        rw [diagonal_mul]
        by_cases hi : i ∈ s
        · simp [rowCandidate, hi, A, Finset.piecewise]
        · simp [rowCandidate, hi, B, Finset.piecewise]
      rw [hrc, det_mul, det_diagonal]
      refine mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => ?_) hs
      split_ifs
      · exact one_ne_zero
      · exact Complex.I_ne_zero
    · have hA : entryConj n A = A * z := by
        rw [hAdef, map_add, map_one, hcc, add_mul, one_mul, hz', add_comm]
      have hB : entryConj n (Complex.I • B) = (Complex.I • B) * z := by
        have h1 : entryConj n (Complex.I • B) = (-Complex.I) • (1 - z) := by
          ext i j
          rw [hl]
          simp only [Matrix.smul_apply, smul_eq_mul, map_mul, Complex.conj_I, hBdef,
            Matrix.sub_apply, map_sub, ← hl, hcc]
          rw [hl 1, one_apply]; split_ifs <;> simp
        rw [h1, smul_mul_assoc, hBdef, sub_mul, one_mul, hz']
        rw [show (1 : Matrix (Fin n) (Fin n) ℂ) - z = -(z - 1) by abel, smul_neg, neg_smul, neg_neg]
      ext i j
      rw [hl, mul_apply]
      by_cases hi : i ∈ s
      · have hrow : ∀ k, rowCandidate z s i k = A i k := fun k => by simp [rowCandidate, hi, A]
        simp_rw [hrow]
        rw [← hl, hA, mul_apply]
      · have hrow : ∀ k, rowCandidate z s i k = (Complex.I • B) i k := fun k => by
          simp [rowCandidate, hi, B]
        simp_rw [hrow]
        rw [← hl, hB, mul_apply]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [rowCandidate, entryConj, Matrix.one_apply]
