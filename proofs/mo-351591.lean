import OMAStatements.S_mo_351591
import Mathlib

open Matrix

namespace OMA.MO351591

/-- Squared Frobenius norm over an arbitrary finite index type. -/
noncomputable def fr {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) : ℝ :=
  ∑ i, ∑ j, M i j ^ 2

lemma fr_reindex {ι κ : Type*} [Fintype ι] [Fintype κ] (e : ι ≃ κ) (M : Matrix ι ι ℝ) :
    fr (reindex e e M) = fr M := by
  unfold fr
  refine (Fintype.sum_equiv e _ _ fun i => ?_).symm
  exact Fintype.sum_equiv e _ _ fun j => by simp [reindex_apply]

lemma rmul {ι κ : Type*} [Fintype ι] [Fintype κ] (e : ι ≃ κ) (M N : Matrix ι ι ℝ) :
    reindex e e M * reindex e e N = reindex e e (M * N) := by
  simp only [reindex_apply, submatrix_mul_equiv]

lemma rsub {ι κ : Type*} (e : ι ≃ κ) (M N : Matrix ι ι ℝ) :
    reindex e e M - reindex e e N = reindex e e (M - N) := by
  ext i j
  simp [reindex_apply]

lemma fromBlocks_sub_blocks {l m : Type*} (A A' : Matrix l l ℝ) (B B' : Matrix l m ℝ)
    (C C' : Matrix m l ℝ) (D D' : Matrix m m ℝ) :
    fromBlocks A B C D - fromBlocks A' B' C' D' = fromBlocks (A - A') (B - B') (C - C') (D - D') := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> simp

lemma fr_fromBlocks {m : Type*} [Fintype m] (A : Matrix (Fin 2) (Fin 2) ℝ) :
    fr (fromBlocks A (0 : Matrix (Fin 2) m ℝ) 0 (0 : Matrix m m ℝ)) =
      A 0 0 ^ 2 + A 0 1 ^ 2 + (A 1 0 ^ 2 + A 1 1 ^ 2) := by
  simp [fr, Fintype.sum_sum_type, Fin.sum_univ_two]

/-- The block structure: a 2 × 2 block and a diagonal block with `j` ones. -/
noncomputable def dg (m j : ℕ) : Fin m → ℝ := fun i => if (i : ℕ) < j then 1 else 0

noncomputable def P0 : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 0]

lemma P0_diag : P0 = diagonal ![1, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [P0]

noncomputable def Q0 (u v : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![u * u, u * v; u * v, v * v]

noncomputable def R0 (u v : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![u, -v; v, u]

noncomputable def PB (m j : ℕ) : Matrix (Fin 2 ⊕ Fin m) (Fin 2 ⊕ Fin m) ℝ :=
  fromBlocks P0 0 0 (diagonal (dg m j))

noncomputable def QB (m j : ℕ) (u v : ℝ) : Matrix (Fin 2 ⊕ Fin m) (Fin 2 ⊕ Fin m) ℝ :=
  fromBlocks (Q0 u v) 0 0 (diagonal (dg m j))

noncomputable def RB (m : ℕ) (u v : ℝ) : Matrix (Fin 2 ⊕ Fin m) (Fin 2 ⊕ Fin m) ℝ :=
  fromBlocks (R0 u v) 0 0 1

lemma dg_mul (m j : ℕ) : diagonal (dg m j) * diagonal (dg m j) = diagonal (dg m j) := by
  rw [diagonal_mul_diagonal]
  congr 1
  funext i
  unfold dg
  split_ifs <;> norm_num

lemma P0_mul : P0 * P0 = P0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [P0]

lemma Q0_mul (u v : ℝ) (h : u ^ 2 + v ^ 2 = 1) : Q0 u v * Q0 u v = Q0 u v := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Q0, Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination (u * u) * h
  · linear_combination (u * v) * h
  · linear_combination (u * v) * h
  · linear_combination (v * v) * h

lemma dg_sq (m j : ℕ) (i : Fin m) : dg m j i * dg m j i = dg m j i := by
  unfold dg
  split_ifs <;> norm_num

lemma PB_mul (m j : ℕ) : PB m j * PB m j = PB m j := by
  simp [PB, fromBlocks_multiply, P0_mul, dg_sq]

lemma QB_mul (m j : ℕ) (u v : ℝ) (h : u ^ 2 + v ^ 2 = 1) : QB m j u v * QB m j u v = QB m j u v := by
  simp [QB, fromBlocks_multiply, Q0_mul u v h, dg_sq]

lemma PB_transpose (m j : ℕ) : (PB m j)ᵀ = PB m j := by
  rw [PB, P0_diag, fromBlocks_transpose, diagonal_transpose, diagonal_transpose]
  simp

lemma QB_transpose (m j : ℕ) (u v : ℝ) : (QB m j u v)ᵀ = QB m j u v := by
  have : (Q0 u v)ᵀ = Q0 u v := by
    ext i k
    fin_cases i <;> fin_cases k <;> simp [Q0, mul_comm]
  rw [QB, fromBlocks_transpose, this, diagonal_transpose]
  simp

lemma QB_eq (m j : ℕ) (u v : ℝ) : QB m j u v = RB m u v * PB m j * (RB m u v)ᵀ := by
  have : R0 u v * P0 * (R0 u v)ᵀ = Q0 u v := by
    ext i k
    fin_cases i <;> fin_cases k <;> simp [R0, P0, Q0, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  rw [QB, ← this, RB, PB, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply]
  simp

lemma card_dg (m j : ℕ) (hj : j ≤ m) : Fintype.card {i // dg m j i ≠ 0} = j := by
  have e : {i // dg m j i ≠ 0} ≃ Fin j :=
    { toFun := fun i => ⟨i.1, by
        have := i.2
        unfold dg at this
        split_ifs at this with h
        · exact h
        · exact absurd rfl this⟩
      invFun := fun a => ⟨⟨a.1, by omega⟩, by simp [dg]⟩
      left_inv := fun i => by ext; rfl
      right_inv := fun a => by ext; rfl }
  simpa using Fintype.card_congr e

lemma rank_PB (m j : ℕ) (hj : j ≤ m) : (PB m j).rank = j + 1 := by
  have hP : PB m j = diagonal (Sum.elim ![1, 0] (dg m j)) := by
    simp [PB, P0_diag]
  rw [hP, rank_diagonal, Fintype.card_congr Equiv.subtypeSum, Fintype.card_sum]
  have h1 : Fintype.card {a : Fin 2 // Sum.elim ![(1 : ℝ), 0] (dg m j) (Sum.inl a) ≠ 0} = 1 := by
    rw [Fintype.card_eq_one_iff]
    refine ⟨⟨0, by simp⟩, fun ⟨y, hy⟩ => ?_⟩
    fin_cases y
    · rfl
    · simp at hy
  have h2 : Fintype.card {b : Fin m // Sum.elim ![(1 : ℝ), 0] (dg m j) (Sum.inr b) ≠ 0} = j := by
    exact card_dg m j hj
  rw [h1, h2]
  ring

lemma det_RB (m : ℕ) (u v : ℝ) (h : u ^ 2 + v ^ 2 = 1) : (RB m u v).det = 1 := by
  rw [RB, det_fromBlocks_zero₂₁, det_one, mul_one, R0, det_fin_two_of]
  linear_combination h

lemma rank_QB (m j : ℕ) (hj : j ≤ m) (u v : ℝ) (h : u ^ 2 + v ^ 2 = 1) :
    (QB m j u v).rank = j + 1 := by
  have hd : IsUnit (RB m u v).det := by rw [det_RB m u v h]; exact isUnit_one
  have hdT : IsUnit (RB m u v)ᵀ.det := by rw [det_transpose]; exact hd
  rw [QB_eq, rank_mul_eq_left_of_isUnit_det _ _ hdT, rank_mul_eq_right_of_isUnit_det _ _ hd,
    rank_PB m j hj]

lemma fr_diff (m j : ℕ) (u v : ℝ) (h : u ^ 2 + v ^ 2 = 1) :
    fr (PB m j - QB m j u v) = 2 * v ^ 2 := by
  rw [PB, QB, fromBlocks_sub_blocks]
  simp only [sub_self]
  rw [fr_fromBlocks]
  simp [P0, Q0]
  linear_combination (u ^ 2 + v ^ 2 - 1) * h

lemma fr_sandwich (m j : ℕ) (u v : ℝ) (h : u ^ 2 + v ^ 2 = 1) :
    fr (PB m j * (PB m j - QB m j u v) * PB m j) = v ^ 4 := by
  rw [PB, QB, fromBlocks_sub_blocks]
  simp only [sub_self, fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
  rw [fr_fromBlocks]
  simp [P0, Q0, Matrix.mul_apply, Fin.sum_univ_two]
  linear_combination (u ^ 2 - v ^ 2 - 1) * h

theorem main : ∀ n k : ℕ, 1 ≤ k → k < n → ∀ c : ℝ,
    ∃ P Q : Matrix (Fin n) (Fin n) ℝ,
      P * P = P ∧ Q * Q = Q ∧ Pᵀ = P ∧ Qᵀ = Q ∧ P.rank = k ∧ Q.rank = k ∧
      c * OMA.S_mo_351591.frobSq (P * (P - Q) * P) < OMA.S_mo_351591.frobSq (P - Q) := by
  intro n k hk hkn c
  obtain ⟨m, rfl⟩ : ∃ m, n = 2 + m := ⟨n - 2, by omega⟩
  set j := k - 1 with hjdef
  have hj : j ≤ m := by omega
  have hk' : j + 1 = k := by omega
  set v : ℝ := 1 / (|c| + 2) with hv
  have hc0 : 0 ≤ |c| := abs_nonneg c
  have hvpos : 0 < v := by rw [hv]; positivity
  have hv1 : v * (|c| + 2) = 1 := by rw [hv]; field_simp
  have hvle : v ^ 2 ≤ 1 := by nlinarith
  set u : ℝ := Real.sqrt (1 - v ^ 2) with hu
  have huv : u ^ 2 + v ^ 2 = 1 := by
    rw [hu, Real.sq_sqrt (by linarith)]
    ring
  let e : Fin 2 ⊕ Fin m ≃ Fin (2 + m) := finSumFinEquiv
  have hfr : ∀ M : Matrix (Fin 2 ⊕ Fin m) (Fin 2 ⊕ Fin m) ℝ,
      OMA.S_mo_351591.frobSq (reindex e e M) = fr M := fun M => fr_reindex e M
  refine ⟨reindex e e (PB m j), reindex e e (QB m j u v), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [rmul, PB_mul]
  · rw [rmul, QB_mul m j u v huv]
  · rw [transpose_reindex, PB_transpose]
  · rw [transpose_reindex, QB_transpose]
  · rw [rank_reindex, rank_PB m j hj, hk']
  · rw [rank_reindex, rank_QB m j hj u v huv, hk']
  · rw [rsub, rmul, rmul, hfr, hfr, fr_diff m j u v huv, fr_sandwich m j u v huv]
    have hv2 : v ^ 2 * (|c| + 2) ≤ 1 := by nlinarith
    have hcv : c * v ^ 2 < 2 := by
      have : c ≤ |c| := le_abs_self c
      nlinarith [sq_nonneg v]
    have hv2pos : 0 < v ^ 2 := by positivity
    nlinarith

end OMA.MO351591

theorem OMA.solution : type_of% @OMA.S_mo_351591.main := OMA.MO351591.main
