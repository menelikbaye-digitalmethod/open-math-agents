import OMAStatements.S_mo_499861

/-!
Proof. Write `D i j = E_ij - E_ji`. The generators are `D 0 k`, and for distinct nonzero `i, j`
the commutator `[D 0 j, D 0 i]` is `D i j`; also `D i 0 = -D 0 i` and `D i i = 0`. So every
`D i j` lies in the generated Lie subalgebra. Conversely each generator is skew-symmetric, and a
skew-symmetric `A` equals `(1/2) Σ_{i,j} A i j • D i j`, because `Σ A i j • E_ji = Aᵀ = -A`.
-/

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_499861.main := by
  intro n
  letI : LieRing (Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) := LieRing.ofAssociativeRing
  letI : LieAlgebra ℝ (Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) := LieAlgebra.ofAssociativeAlgebra
  set S := @LieSubalgebra.lieSpan ℝ (Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) _
      LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
      {X | ∃ k : Fin (n + 1), k ≠ 0 ∧ X = Matrix.single 0 k 1 - Matrix.single k 0 1} with hS
  let D : Fin (n + 1) → Fin (n + 1) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
    fun i j => single i j 1 - single j i 1
  have hgen : ∀ k, k ≠ 0 → D 0 k ∈ S := fun k hk =>
    LieSubalgebra.subset_lieSpan ⟨k, hk, rfl⟩
  have hD : ∀ i j, D i j ∈ S := by
    intro i j
    by_cases hij : i = j
    · subst hij; simp [D]
    by_cases hi : i = 0
    · subst hi; exact hgen j (Ne.symm hij)
    by_cases hj : j = 0
    · subst hj
      have : D i 0 = -D 0 i := by simp [D]
      rw [this]; exact neg_mem (hgen i hi)
    have hcomm : D i j = ⁅D 0 j, D 0 i⁆ := by
      rw [Ring.lie_def]
      have hi' : (0 : Fin (n + 1)) ≠ i := Ne.symm hi
      have hj' : (0 : Fin (n + 1)) ≠ j := Ne.symm hj
      have hji : j ≠ i := Ne.symm hij
      simp [D, Matrix.sub_mul, Matrix.mul_sub, single_mul_single_of_ne, hi, hj, hij, hi', hj', hji]
      abel
    rw [hcomm]
    exact S.lie_mem (hgen j hj) (hgen i hi)
  apply le_antisymm
  · apply LieSubalgebra.lieSpan_le.2
    rintro X ⟨k, _, rfl⟩
    rw [SetLike.mem_coe, LieAlgebra.Orthogonal.mem_so]
    simp [transpose_single]
  · intro A hA
    rw [LieAlgebra.Orthogonal.mem_so] at hA
    have h1 : ∑ i, ∑ j, single i j (A i j) = A := (matrix_eq_sum_single A).symm
    have h2 : ∑ i, ∑ j, single j i (A i j) = Aᵀ := by
      rw [matrix_eq_sum_single Aᵀ, Finset.sum_comm]
      rfl
    have key : A = (1 / 2 : ℝ) • ∑ i, ∑ j, A i j • D i j := by
      have : ∑ i, ∑ j, A i j • D i j = A - Aᵀ := by
        simp only [D, smul_sub, smul_single, smul_eq_mul, mul_one, Finset.sum_sub_distrib, h1, h2]
      rw [this, hA, sub_neg_eq_add, ← two_smul ℝ A, smul_smul]
      norm_num
    rw [key]
    exact S.smul_mem _ (S.sum_mem fun i _ => S.sum_mem fun j _ => S.smul_mem _ (hD i j))
