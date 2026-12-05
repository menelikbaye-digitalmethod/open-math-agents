import OMAStatements.S_mo_220685

open scoped Topology
open Filter OMA.S_mo_220685

theorem OMA.solution : type_of% @OMA.S_mo_220685.main := by
  classical
  intro n x y hx hxsum hy hysum
  have small : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ i, t < x i / y i :=
    Filter.eventually_all.mpr fun i => mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (div_pos (hx i) (hy i)))
  have pos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  have lt1 : ∀ᶠ t : ℝ in 𝓝[>] 0, t < 1 := mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)
  obtain ⟨t,ht,ht1,hxy⟩ := (Filter.Eventually.and pos (Filter.Eventually.and lt1 small)).exists
  let w (i : Fin n) := x i - t * y i
  have hw (i) : 0 < w i := sub_pos.mpr ((lt_div_iff₀ (hy i)).mp (hxy i))
  have hws : ∑ i, w i = 1 - t := by
    simp [w, Finset.sum_sub_distrib, ← Finset.mul_sum, hxsum, hysum]
  let B : Matrix (Fin n) (Fin n) ℝ := fun i j => (if i=j then 1-t else 0) + t*y j
  have hB (i j : Fin n) : 0 < B i j := by
    dsimp [B]
    split_ifs <;> linarith [mul_pos ht (hy j)]
  have rows (i : Fin n) : ∑ j, B i j = 1 := by
    simp [B, Finset.sum_add_distrib, ← Finset.mul_sum, hysum]
  have mix (z : Fin n → ℝ) (j : Fin n) : ∑ i, z i * B i j =
      z j * (1-t) + (∑ i, z i) * (t*y j) := by
    simp [B, mul_add, Finset.sum_add_distrib, mul_ite, ← Finset.sum_mul]
  let A : Matrix (Fin n) (Fin n) ℝ := fun i j => (w i / x i) * B i j
  have hn (i j : Fin n) : normalizeRows A i j = B i j := by
    simp [normalizeRows, A, ← Finset.mul_sum, rows, (hw i).ne', (hx i).ne']
  refine ⟨A, 1-t, fun i j => mul_pos (div_pos (hw i) (hx i)) (hB i j), sub_pos.mpr ht1, ?_, ?_⟩
  · intro j
    calc
      _ = ∑ i, w i * B i j := by
        apply Finset.sum_congr rfl
        intro i _
        dsimp [A]
        field_simp [(hx i).ne']
      _ = _ := by rw [mix, hws]; dsimp [w]; ring
  · intro j
    simp_rw [hn]
    rw [mix, hysum]
    ring

