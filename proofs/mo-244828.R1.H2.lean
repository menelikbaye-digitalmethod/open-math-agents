import OMAReductions.R_mo_244828_R1

open OMA.S_mo_244828 Filter
open scoped Topology

private theorem mass_sum (n : ℕ) : ∑ x : Box n, endpointMass x = 1 := by
  classical
  have count := Finset.sum_card_fiberwise_eq_card_filter
    (Finset.univ : Finset (Walk n)) (Finset.univ : Finset (Box n)) (@endpoint n)
  simp only [Finset.mem_univ, Finset.filter_true, Finset.card_univ] at count
  have hpos : (0 : ℝ) < Fintype.card (Walk n) := by exact_mod_cast Fintype.card_pos
  simp only [endpointMass, ← Finset.sum_div, ← Nat.cast_sum]
  rw [count, div_self hpos.ne']

private theorem square_bound (n : ℕ) :
    1 ≤ ((2*(n : ℝ)+1)^3) * ∑ x : Box n, (endpointMass x)^2 := by
  have h := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := @endpointMass n)
  rw [mass_sum, one_pow, Finset.card_univ] at h
  have card : Fintype.card (Box n) = (2*n+1)^3 := by simp [Box, Fintype.card_pi]
  rw [card] at h
  push_cast at h
  exact h

theorem OMA.solution : OMA.R_mo_244828_R1.H2 := by
  intro p hp
  have hr : 1 < (1+p)^2 := by nlinarith
  have decay := tendsto_pow_const_div_const_pow_of_one_lt 3 hr
  have small := (tendsto_order.mp decay).2 (1/27 : ℝ) (by norm_num)
  obtain ⟨n, hn, hn'⟩ := (small.and (eventually_ge_atTop (1:ℕ))).exists
  have npos : (1 : ℝ) ≤ n := by exact_mod_cast hn'
  have powpos : 0 < ((1+p)^2)^n := pow_pos (by linarith) _
  have decay' := (div_lt_iff₀ powpos).1 hn
  have linear : 2*(n:ℝ)+1 ≤ 3*n := by linarith
  have cube := pow_le_pow_left₀ (by positivity : 0 ≤ 2*(n:ℝ)+1) linear 3
  have larger : (2*(n:ℝ)+1)^3 < (1+p)^(2*n) := by
    rw [pow_mul]
    nlinarith
  have denom : 0 < (2*(n:ℝ)+1)^3 := by positivity
  have lower := square_bound n
  let S : ℝ := ∑ x : Box n, (endpointMass x)^2
  have spos : 0 < S := by
    by_contra! h
    exact (by linarith : ¬ (1 : ℝ) ≤ 0) (lower.trans (mul_nonpos_of_nonneg_of_nonpos denom.le h))
  refine ⟨n, ?_⟩
  exact lt_of_le_of_lt lower (mul_lt_mul_of_pos_right larger spos)
