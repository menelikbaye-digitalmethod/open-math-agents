import OMAStatements.S_arxiv_2304_14231

open OMA.S_arxiv_2304_14231

set_option maxHeartbeats 1000000 in
private theorem polygon (k : ℕ) (hk : k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5) :
    ∃ x y : Fin k → ℝ, ∀ i j, i ≠ j →
      1 ≤ (x i - x j) ^ 2 + (y i - y j) ^ 2 ∧
        (x i - x j) ^ 2 + (y i - y j) ^ 2 ≤ (flowBound k) ^ 2 := by
  rcases hk with rfl | rfl | rfl | rfl
  · refine ⟨![0, 1], ![0, 0], ?_⟩
    intro i j hij
    fin_cases i <;> fin_cases j <;> norm_num at hij <;> norm_num [flowBound, Matrix.cons_val]
  · refine ⟨![0, 1, 1 / 2], ![0, 0, √(3 : ℝ) / 2], ?_⟩
    have h3 : (√(3 : ℝ)) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    intro i j hij
    fin_cases i <;> fin_cases j <;> norm_num at hij <;> norm_num [flowBound, Matrix.cons_val] <;>
      (try constructor) <;> nlinarith
  · refine ⟨![0, 1, 1, 0], ![0, 0, 1, 1], ?_⟩
    intro i j hij
    fin_cases i <;> fin_cases j <;> norm_num at hij <;>
      norm_num [flowBound, Matrix.cons_val, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  · let a := √(5 : ℝ)
    have a_nonneg : 0 ≤ a := Real.sqrt_nonneg _
    have a_sq : a ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have a_pos : 0 < a := Real.sqrt_pos.mpr (by norm_num)
    have a_lt : a < 3 := by nlinarith
    let c := (a - 1) / 4
    let s := √((10 + 2 * a) / 16)
    let t := √((10 - 2 * a) / 16)
    have s_nonneg : 0 ≤ s := Real.sqrt_nonneg _
    have t_nonneg : 0 ≤ t := Real.sqrt_nonneg _
    have s_sq : s ^ 2 = (10 + 2 * a) / 16 := Real.sq_sqrt (by linarith)
    have t_sq : t ^ 2 = (10 - 2 * a) / 16 := Real.sq_sqrt (by linarith)
    have st_sq : (s * t) ^ 2 = (a / 4) ^ 2 := by
      rw [mul_pow, s_sq, t_sq]
      nlinarith
    have st : s * t = a / 4 := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp st_sq with h | h
      · exact h
      · linarith [mul_nonneg s_nonneg t_nonneg]
    have hcap : (flowBound 5) ^ 2 = (3 + a) / 2 := by
      change (if 5 ≤ 3 then (1 : ℝ) else if 5 = 4 then √(2 : ℝ) else (1 + a) / 2) ^ 2 = _
      norm_num
      nlinarith
    refine ⟨![0, 1, 1 + c, 1 / 2, -c], ![0, 0, s, s + t, s], ?_⟩
    intro i j hij
    rw [hcap]
    fin_cases i <;> fin_cases j <;> norm_num at hij <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', c] <;>
      (try constructor) <;> nlinarith only [a_nonneg, a_sq, s_sq, t_sq, st]

private theorem combine {V E : Type} [DecidableEq V] [Fintype E]
    (tail head : E → V) {k : ℕ} (pos neg : E → Fin k)
    (h : ∀ i : Fin k, Circulation tail head (fun e =>
      (if pos e = i then 1 else 0) - (if neg e = i then 1 else 0)))
    (p : Fin k → ℝ) : Circulation tail head (fun e => p (pos e) - p (neg e)) := by
  intro v
  let sign : E → ℝ := fun e => (if tail e = v then 1 else 0) - (if head e = v then 1 else 0)
  let term : E → Fin k → ℝ := fun e i =>
    (if pos e = i then 1 else 0) - (if neg e = i then 1 else 0)
  change (∑ e, sign e * (p (pos e) - p (neg e))) = 0
  have hp (e : E) : p (pos e) - p (neg e) = ∑ i, term e i * p i := by
    simp only [term, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, if_true]
  simp_rw [hp, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [← mul_assoc, ← Finset.sum_mul]
  have hz (i : Fin k) : (∑ e, sign e * term e i) = 0 := h i v
  simp [hz]

theorem OMA.solution : type_of% @OMA.S_arxiv_2304_14231.main := by
  intro V E _ _ tail head k hk pos neg distinct h
  obtain ⟨x, y, bounds⟩ := polygon k hk
  refine ⟨fun e => x (pos e) - x (neg e), fun e => y (pos e) - y (neg e),
    combine tail head pos neg h x, combine tail head pos neg h y, ?_⟩
  intro e
  have cap_nonneg : 0 ≤ flowBound k := by
    unfold flowBound
    split
    · norm_num
    split
    · positivity
    · positivity
  obtain ⟨lo, hi⟩ := bounds (pos e) (neg e) (distinct e)
  exact ⟨by simpa using Real.sqrt_le_sqrt lo,
    by simpa only [Real.sqrt_sq cap_nonneg] using Real.sqrt_le_sqrt hi⟩
