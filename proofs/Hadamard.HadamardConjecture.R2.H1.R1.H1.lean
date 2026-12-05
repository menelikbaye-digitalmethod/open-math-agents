import OMAReductions.R_Hadamard_HadamardConjecture_R2_H1_R1

-- Credit: @Oceanswave

/-!
# Proof of `Hadamard.HadamardConjecture.R2.H1.R1.H1`

We prove the **Hadamard Matrix Normalization Theorem**: given any Hadamard matrix
`M : Matrix (Fin n) (Fin n) ℝ` of order `n ≥ 1`, let `i₀ := ⟨0, hn⟩ : Fin n`.
1. Multiplying each row `i` by `M i i₀ ∈ {1, -1}` produces `M₁ i j = M i i₀ * M i j`, which
   remains a Hadamard matrix (`M₁ᵀ * M₁ = Mᵀ * M = ↑n` since `(M i i₀) ^ 2 = 1`) and has
   `M₁ i i₀ = 1` for every `i`.
2. Multiplying each column `j` of `M₁` by `M₁ i₀ j ∈ {1, -1}` produces `N i j = M₁ i j * M₁ i₀ j`,
   which remains a Hadamard matrix (the diagonal entries multiply by `(M₁ i₀ j) ^ 2 = 1` and
   off-diagonal entries remain `0`) and satisfies `N i₀ j = 1` and `N i i₀ = 1` for all `i, j`.
-/

private lemma mem_pm_one_mul {x y : ℝ}
    (hx : x ∈ ({1, -1} : Finset ℝ)) (hy : y ∈ ({1, -1} : Finset ℝ)) :
    x * y ∈ ({1, -1} : Finset ℝ) := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy ⊢
  rcases hx with rfl | rfl
  · rcases hy with rfl | rfl
    · left; norm_num
    · right; norm_num
  · rcases hy with rfl | rfl
    · right; norm_num
    · left; norm_num

private lemma mem_pm_one_mul_self {x : ℝ} (hx : x ∈ ({1, -1} : Finset ℝ)) :
    x * x = 1 := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl
  · norm_num
  · norm_num

theorem OMA.solution : OMA.R_Hadamard_HadamardConjecture_R2_H1_R1.H1 := by
  intro n hn hM
  obtain ⟨M, hMent, hMorth⟩ := hM
  let i₀ : Fin n := ⟨0, hn⟩
  let M₁ : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => M i i₀ * M i j
  have hM₁_ent : ∀ i j : Fin n, M₁ i j ∈ ({1, -1} : Finset ℝ) := fun i j =>
    mem_pm_one_mul (hMent i i₀) (hMent i j)
  have hM₁_col0 : ∀ i : Fin n, M₁ i i₀ = 1 := fun i =>
    mem_pm_one_mul_self (hMent i i₀)
  have hM₁_orth : M₁.transpose * M₁ = (n : Matrix (Fin n) (Fin n) ℝ) := by
    ext j k
    have hjk := congrFun (congrFun hMorth j) k
    rw [Matrix.mul_apply] at hjk ⊢
    rw [← hjk]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Matrix.transpose_apply, M₁, Matrix.of_apply]
    have hsq : M i i₀ * M i i₀ = 1 := mem_pm_one_mul_self (hMent i i₀)
    calc (M i i₀ * M i j) * (M i i₀ * M i k)
        = (M i i₀ * M i i₀) * (M i j * M i k) := by ring
      _ = 1 * (M i j * M i k) := by rw [hsq]
      _ = M i j * M i k := one_mul _
  let N : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => M₁ i j * M₁ i₀ j
  refine ⟨N, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro i j
    exact mem_pm_one_mul (hM₁_ent i j) (hM₁_ent i₀ j)
  · ext j k
    have hjk := congrFun (congrFun hM₁_orth j) k
    rw [Matrix.mul_apply] at hjk ⊢
    have hfact : ∑ i : Fin n, N.transpose j i * N i k =
        (M₁ i₀ j * M₁ i₀ k) * ∑ i : Fin n, M₁.transpose j i * M₁ i k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Matrix.transpose_apply, N, Matrix.of_apply]
      ring
    rw [hfact, hjk, Matrix.natCast_apply]
    by_cases hjk_eq : j = k
    · rw [hjk_eq, if_pos rfl, mem_pm_one_mul_self (hM₁_ent i₀ k), one_mul]
    · rw [if_neg hjk_eq]
      ring
  · intro i j hi
    have hi_eq : i = i₀ := Fin.ext hi
    rw [hi_eq]
    exact mem_pm_one_mul_self (hM₁_ent i₀ j)
  · intro i j hj
    have hj_eq : j = i₀ := Fin.ext hj
    rw [hj_eq]
    simp only [N, Matrix.of_apply, hM₁_col0, mul_one]
