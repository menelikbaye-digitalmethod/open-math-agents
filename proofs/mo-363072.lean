import OMAStatements.S_mo_363072
import Mathlib.Analysis.Convex.Birkhoff

theorem OMA.solution : type_of% @OMA.S_mo_363072.main := by
  classical
  intro n A B hrow hcol _ σ hon hoff hmax
  let m : ℝ := 1 + ∑ i, A i (σ i)
  have mp : 0 < m := by linarith [Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => hon k]
  let S : Matrix (Fin n) (Fin n) ℝ := fun i j => (if j = σ i then 1 else 0) - A i j / m
  have hS : S ∈ (doublyStochastic ℝ (Fin n) : Set _) := mem_doublyStochastic_iff_sum.2
    ⟨fun i j => by
      by_cases h : j = σ i
      · subst h; simp only [S, ite_true, sub_nonneg]
        exact (div_le_one mp).2 (by linarith [Finset.single_le_sum (f := fun k => A k (σ k)) (fun k _ => hon k) (Finset.mem_univ i)])
      · simp only [S, h, ite_false]; linarith [div_nonpos_of_nonpos_of_nonneg (hoff i j h) mp.le],
     fun i => by simp [S, Finset.sum_sub_distrib, ← Finset.sum_div, hrow i],
     fun j => by simp [S, Finset.sum_sub_distrib, ← Finset.sum_div, hcol j, ← σ.symm_apply_eq]⟩
  rw [doublyStochastic_eq_convexHull_permMatrix] at hS
  have hle : S ∈ {M : Matrix (Fin n) (Fin n) ℝ | ∑ i, ∑ j, M i j * B i j ≤ ∑ i, B i (σ i)} := convexHull_min
    (by rintro _ ⟨τ, rfl⟩; simpa [Equiv.Perm.permMatrix, Equiv.toPEquiv_apply, ite_mul] using hmax τ)
    (convex_halfSpace_le ⟨fun _ _ => by simp [add_mul, Finset.sum_add_distrib], fun _ _ => by simp [mul_assoc, Finset.mul_sum]⟩ _) hS
  have he : ∑ i, ∑ j, S i j * B i j = ∑ i, B i (σ i) - (∑ i, ∑ j, A i j * B i j) / m := by
    simp [S, sub_mul, Finset.sum_sub_distrib, ite_mul, div_mul_eq_mul_div, ← Finset.sum_div]
  dsimp at hle
  linarith [(le_div_iff₀ mp).1 (show 0 ≤ (∑ i, ∑ j, A i j * B i j) / m by linarith)]
