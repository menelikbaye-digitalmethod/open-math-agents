import OMAStatements.S_mo_309424

-- Credit: @menelikbaye-digitalmethod

open Finset

theorem OMA.solution : type_of% @OMA.S_mo_309424.main := by
  classical
  intro I J _ _ p hp ht r c q S chi embed
  have hr (i : I) : 0 ≤ r i := sum_nonneg fun j _ => hp i j
  have hc (j : J) : 0 ≤ c j := sum_nonneg fun i _ => hp i j
  have nonneg (a : S) : 0 ≤ (p a.val.1 a.val.2 - q a.val)^2 / q a.val :=
    div_nonneg (sq_nonneg _) a.property.le
  have zero : chi = 0 ↔ ∀ i j, p i j = r i * c j := by
    constructor
    · intro h i j
      by_cases hq : 0 < q (i,j)
      · let a : S := ⟨(i,j), hq⟩
        have he := (sum_eq_zero_iff_of_nonneg (fun a _ => nonneg a)).mp h a (mem_univ a)
        exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((div_eq_zero_iff.mp he).resolve_right hq.ne'))
      · have e : r i * c j = 0 := le_antisymm (le_of_not_gt hq) (mul_nonneg (hr i) (hc j))
        have row : p i j ≤ r i := single_le_sum (fun j _ => hp i j) (mem_univ j)
        have col : p i j ≤ c j := single_le_sum (fun i _ => hp i j) (mem_univ i)
        rw [e]
        rcases mul_eq_zero.mp e with h | h <;> linarith [hp i j]
    · intro h
      exact sum_eq_zero fun a _ => by simp [q, h a.val.1 a.val.2]
  refine ⟨?_, zero, ?_, ?_⟩
  · rw [EuclideanSpace.dist_sq_eq]
    apply sum_congr rfl
    intro a _
    change _ = dist (Real.sqrt (q a.val) * (p a.val.1 a.val.2 / q a.val))
      (Real.sqrt (q a.val) * 1) ^ 2
    rw [Real.dist_eq, sq_abs, mul_one, ← mul_sub_one, mul_pow, Real.sq_sqrt a.property.le]
    field_simp [a.property.ne']
    <;> ring
  · rw [zero]
    constructor
    · intro h
      refine ⟨r,hr,?_,fun i j => (h i j).trans (mul_comm _ _)⟩
      dsimp [r]
      rw [sum_comm]
      exact ht
    · rintro ⟨v, _, _, hv⟩ i j
      have he : r i = v i := by
        dsimp [r]
        simp_rw [hv i]
        rw [← sum_mul, show ∑ j, c j = 1 from ht, one_mul]
      rw [he,hv,mul_comm]
  · intro l u hl hu h
    rw [sum_div, sum_div]
    exact ⟨sum_le_sum fun a _ => div_le_div_of_nonneg_left (sq_nonneg _) a.property (h a).2,
      sum_le_sum fun a _ => div_le_div_of_nonneg_left (sq_nonneg _) hl (h a).1⟩
