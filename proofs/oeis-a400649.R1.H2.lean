import OMAReductions.R_oeis_a400649_R1
import Mathlib

/-!
# Proof of `oeis-a400649.R1.H2`

Proves that whenever `2 ≤ q`, `m^2 = 2 * q + 1`, and the unrounded Newton error
`E(Q, t)` satisfies `E(Q, t) ≤ Q / 8` and `m + 5 / 4 ≤ E(Q, t + 1) < m + 2` for
both `Q = q` and `Q = q + 1`, the integer Newton iteration hits `q` for the first
time at step `t + 3` and `q + 1` for the first time at step `t + 2`.
-/

open OMA.S_oeis_a400649

private noncomputable def err (Q t : ℕ) : ℝ :=
  2 * (Q : ℝ) / ((((Q : ℝ) + 1) / ((Q : ℝ) - 1)) ^ (2 ^ t) - 1)

private noncomputable def g (Q : ℕ) (r : ℝ) : ℝ :=
  (r + (Q : ℝ) ^ 2 / r) / 2

private lemma err_pos {Q : ℕ} (hQ : 2 ≤ Q) (t : ℕ) : 0 < err Q t := by
  have hQr : (2 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ
  have hQ1 : 0 < (Q : ℝ) - 1 := by linarith
  have hrat : 1 < ((Q : ℝ) + 1) / ((Q : ℝ) - 1) := (one_lt_div hQ1).mpr (by linarith)
  have hpow : 1 < (((Q : ℝ) + 1) / ((Q : ℝ) - 1)) ^ (2 ^ t) :=
    one_lt_pow₀ hrat (by positivity)
  unfold err
  exact div_pos (by linarith) (by linarith)

private lemma err_zero {Q : ℕ} (hQ : 2 ≤ Q) : (Q : ℝ) + err Q 0 = (Q : ℝ) ^ 2 := by
  have hQr : (2 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ
  have hQ1 : (Q : ℝ) - 1 ≠ 0 := by linarith
  unfold err
  simp only [pow_zero, pow_one]
  have hd : ((Q : ℝ) + 1) / ((Q : ℝ) - 1) - 1 = 2 / ((Q : ℝ) - 1) := by
    field_simp
    ring
  rw [hd]
  field_simp
  ring

private lemma rational_step {Q u : ℝ} (hQ : Q ≠ 0) (hu : u - 1 ≠ 0) (hu_add : u + 1 ≠ 0)
    (hu2 : u ^ 2 - 1 ≠ 0) :
    Q + 2 * Q / (u ^ 2 - 1) =
      ((Q + 2 * Q / (u - 1)) + Q ^ 2 / (Q + 2 * Q / (u - 1))) / 2 := by
  have h1 : Q + 2 * Q / (u - 1) = Q * (u + 1) / (u - 1) := by
    field_simp
    ring
  rw [h1]
  field_simp
  ring

private lemma err_succ {Q : ℕ} (hQ : 2 ≤ Q) (k : ℕ) :
    (Q : ℝ) + err Q (k + 1) = g Q ((Q : ℝ) + err Q k) := by
  have hQr : (2 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ
  have hQ1 : 0 < (Q : ℝ) - 1 := by linarith
  set u : ℝ := (((Q : ℝ) + 1) / ((Q : ℝ) - 1)) ^ (2 ^ k) with hu_def
  have hrat : 1 < ((Q : ℝ) + 1) / ((Q : ℝ) - 1) := (one_lt_div hQ1).mpr (by linarith)
  have hu1 : 1 < u := one_lt_pow₀ hrat (by positivity)
  have hu_sub : u - 1 ≠ 0 := by linarith
  have hu_add : u + 1 ≠ 0 := by linarith
  have hu2_sub : u ^ 2 - 1 ≠ 0 := by nlinarith
  have hpow2 : (((Q : ℝ) + 1) / ((Q : ℝ) - 1)) ^ (2 ^ (k + 1)) = u ^ 2 := by
    rw [pow_succ, pow_mul, ← hu_def]
  unfold err g
  rw [hpow2, ← hu_def]
  exact rational_step (by linarith) hu_sub hu_add hu2_sub

private lemma nat_step_bounds {Q x : ℕ} (hQ : 2 ≤ Q) (hx : Q ≤ x) :
    Q ≤ step Q x ∧ g Q (x : ℝ) - 1 < (step Q x : ℝ) ∧ (step Q x : ℝ) ≤ g Q (x : ℝ) := by
  have hx0 : 0 < x := by omega
  have hdiv1 : x * (Q ^ 2 / x) + Q ^ 2 % x = Q ^ 2 := Nat.div_add_mod (Q ^ 2) x
  have hmod1 : Q ^ 2 % x < x := Nat.mod_lt (Q ^ 2) hx0
  set s : ℕ := x + Q ^ 2 / x
  have hdiv2 : 2 * (s / 2) + s % 2 = s := Nat.div_add_mod s 2
  have hmod2 : s % 2 < 2 := Nat.mod_lt s (by decide)
  have hid : 2 * x * step Q x + x * (s % 2) + Q ^ 2 % x = x ^ 2 + Q ^ 2 := by
    have hmul : x * (2 * (s / 2) + s % 2) = x * s := congrArg (x * ·) hdiv2
    dsimp [step, s] at hmul ⊢
    linarith [hdiv1,
      show x * (2 * ((x + Q ^ 2 / x) / 2) + (x + Q ^ 2 / x) % 2) =
        2 * x * ((x + Q ^ 2 / x) / 2) + x * ((x + Q ^ 2 / x) % 2) by ring,
      show x * (x + Q ^ 2 / x) = x ^ 2 + x * (Q ^ 2 / x) by ring]
  have hxs_le : x * (s % 2) ≤ x := by
    have hs1 : s % 2 ≤ 1 := by omega
    simpa using Nat.mul_le_mul_left x hs1
  have hlo_nat : x ^ 2 + Q ^ 2 < 2 * x * step Q x + 2 * x := by omega
  have hhi_nat : 2 * x * step Q x ≤ x ^ 2 + Q ^ 2 := by omega
  have hsq_nat : 2 * Q * x ≤ x ^ 2 + Q ^ 2 := by
    zify
    nlinarith [sq_nonneg ((x : ℤ) - Q)]
  have hQ_step : Q ≤ step Q x := by nlinarith
  have hx_real : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx0
  have h2x_pos : (0 : ℝ) < 2 * (x : ℝ) := by positivity
  have hlo_r : (x : ℝ) ^ 2 + (Q : ℝ) ^ 2 < 2 * (x : ℝ) * (step Q x : ℝ) + 2 * (x : ℝ) := by
    exact_mod_cast hlo_nat
  have hhi_r : 2 * (x : ℝ) * (step Q x : ℝ) ≤ (x : ℝ) ^ 2 + (Q : ℝ) ^ 2 := by
    exact_mod_cast hhi_nat
  have hg_eq : g Q (x : ℝ) = ((x : ℝ) ^ 2 + (Q : ℝ) ^ 2) / (2 * (x : ℝ)) := by
    unfold g
    field_simp
  refine ⟨hQ_step, ?_, ?_⟩
  · rw [hg_eq]
    have hdiv_lt : ((x : ℝ) ^ 2 + (Q : ℝ) ^ 2) / (2 * (x : ℝ)) < (step Q x : ℝ) + 1 :=
      (div_lt_iff₀ h2x_pos).mpr (by linarith)
    linarith
  · rw [hg_eq]
    exact (le_div_iff₀ h2x_pos).mpr (by linarith)

private lemma g_diff {Q : ℕ} {r x : ℝ} (hr : 0 < r) (hx : 0 < x) :
    g Q r - g Q x = (r - x) / 2 * (1 - (Q : ℝ) ^ 2 / (r * x)) := by
  unfold g
  have hr0 : r ≠ 0 := hr.ne'
  have hx0 : x ≠ 0 := hx.ne'
  field_simp
  ring

private lemma iter_track {Q : ℕ} (hQ : 2 ≤ Q) (k : ℕ) :
    Q ≤ (step Q)^[k] (Q ^ 2) ∧
      (((step Q)^[k] (Q ^ 2) : ℕ) : ℝ) ≤ (Q : ℝ) + err Q k ∧
      (Q : ℝ) + err Q k - (((step Q)^[k] (Q ^ 2) : ℕ) : ℝ) < 2 := by
  induction k with
  | zero =>
    simp only [Function.iterate_zero, id_eq]
    rw [err_zero hQ]
    refine ⟨by nlinarith, ?_, ?_⟩
    · push_cast; linarith
    · push_cast; linarith
  | succ k ih =>
    obtain ⟨hQx, hx_le_r, hdiff⟩ := ih
    rw [Function.iterate_succ_apply', err_succ hQ k]
    set xk : ℕ := (step Q)^[k] (Q ^ 2)
    set rk : ℝ := (Q : ℝ) + err Q k
    obtain ⟨hQ_next, hstep_lo, hstep_hi⟩ := nat_step_bounds hQ hQx
    have hQr : (2 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ
    have hQx_r : (Q : ℝ) ≤ (xk : ℝ) := by exact_mod_cast hQx
    have hxk_pos : (0 : ℝ) < (xk : ℝ) := by linarith
    have hrk_pos : (0 : ℝ) < rk := by linarith
    have hQ2_le : (Q : ℝ) ^ 2 ≤ rk * (xk : ℝ) := by nlinarith
    have hfrac_le : (Q : ℝ) ^ 2 / (rk * (xk : ℝ)) ≤ 1 :=
      (div_le_one (mul_pos hrk_pos hxk_pos)).mpr hQ2_le
    have hfrac_pos : 0 < (Q : ℝ) ^ 2 / (rk * (xk : ℝ)) := by positivity
    have hg_sub := g_diff (Q := Q) hrk_pos hxk_pos
    have hg_nonneg : 0 ≤ g Q rk - g Q (xk : ℝ) := by
      rw [hg_sub]
      exact mul_nonneg (by linarith) (by linarith)
    have hg_lt_one : g Q rk - g Q (xk : ℝ) < 1 := by
      rw [hg_sub]
      have h1 : 1 - (Q : ℝ) ^ 2 / (rk * (xk : ℝ)) ≤ 1 := by linarith
      have h2 : (rk - (xk : ℝ)) / 2 * (1 - (Q : ℝ) ^ 2 / (rk * (xk : ℝ))) ≤
          (rk - (xk : ℝ)) / 2 * 1 :=
        mul_le_mul_of_nonneg_left h1 (by linarith)
      linarith
    exact ⟨hQ_next, by linarith, by linarith⟩

private lemma exact_iter_at_succ {Q m t : ℕ} (hQ : 2 ≤ Q)
    (he0 : err Q t ≤ (Q : ℝ) / 8)
    (he1_lo : (m : ℝ) + 5 / 4 ≤ err Q (t + 1))
    (he1_hi : err Q (t + 1) < (m : ℝ) + 2) :
    (step Q)^[t + 1] (Q ^ 2) = Q + m + 1 := by
  obtain ⟨hQx, hx_le_r, hdiff⟩ := iter_track hQ t
  set xt : ℕ := (step Q)^[t] (Q ^ 2)
  set rt : ℝ := (Q : ℝ) + err Q t
  have hnext_eq : (step Q)^[t + 1] (Q ^ 2) = step Q xt := Function.iterate_succ_apply' _ _ _
  rw [hnext_eq]
  obtain ⟨_, hstep_lo, hstep_hi⟩ := nat_step_bounds hQ hQx
  have hQr : (2 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ
  have hQx_r : (Q : ℝ) ≤ (xt : ℝ) := by exact_mod_cast hQx
  have hxt_pos : (0 : ℝ) < (xt : ℝ) := by linarith
  have hrt_pos : (0 : ℝ) < rt := by linarith
  have hrt_ub : rt ≤ 9 * (Q : ℝ) / 8 := by
    dsimp [rt]
    linarith
  have hprod_ub : rt * (xt : ℝ) ≤ 81 * (Q : ℝ) ^ 2 / 64 := by nlinarith
  have hfrac_lb : 64 / 81 ≤ (Q : ℝ) ^ 2 / (rt * (xt : ℝ)) :=
    (le_div_iff₀ (mul_pos hrt_pos hxt_pos)).mpr (by linarith)
  have hg_sub := g_diff (Q := Q) hrt_pos hxt_pos
  have hg_nonneg : 0 ≤ g Q rt - g Q (xt : ℝ) := by
    rw [hg_sub]
    have hQ2_le : (Q : ℝ) ^ 2 ≤ rt * (xt : ℝ) := by nlinarith
    have hfrac_le : (Q : ℝ) ^ 2 / (rt * (xt : ℝ)) ≤ 1 :=
      (div_le_one (mul_pos hrt_pos hxt_pos)).mpr hQ2_le
    exact mul_nonneg (by linarith) (by linarith)
  have hg_lt_quarter : g Q rt - g Q (xt : ℝ) < 1 / 4 := by
    rw [hg_sub]
    have h1 : 1 - (Q : ℝ) ^ 2 / (rt * (xt : ℝ)) ≤ 17 / 81 := by linarith
    have h2 : (rt - (xt : ℝ)) / 2 * (1 - (Q : ℝ) ^ 2 / (rt * (xt : ℝ))) ≤
        (rt - (xt : ℝ)) / 2 * (17 / 81) :=
      mul_le_mul_of_nonneg_left h1 (by linarith)
    linarith
  have hr_succ : (Q : ℝ) + err Q (t + 1) = g Q rt := err_succ hQ t
  have hub_real : (step Q xt : ℝ) < ((Q + m + 2 : ℕ) : ℝ) := by
    push_cast
    linarith
  have hlb_real : ((Q + m : ℕ) : ℝ) < (step Q xt : ℝ) := by
    push_cast
    linarith
  have hub_nat : step Q xt < Q + m + 2 := by exact_mod_cast hub_real
  have hlb_nat : Q + m < step Q xt := by exact_mod_cast hlb_real
  omega

private lemma step_fixed {Q : ℕ} (hQ : 1 ≤ Q) : step Q Q = Q := by
  unfold step
  rw [pow_two, Nat.mul_div_cancel _ (by omega)]
  omega

private lemma iter_fixed {Q : ℕ} (hQ : 1 ≤ Q) (d : ℕ) : (step Q)^[d] Q = Q := by
  induction d with
  | zero => rfl
  | succ d ih => rw [Function.iterate_succ_apply', ih, step_fixed hQ]

private lemma not_hit_before {Q N : ℕ} (hQ : 1 ≤ Q)
    (hne : (step Q)^[N] (Q ^ 2) ≠ Q) {i : ℕ} (hi : i ≤ N) :
    (step Q)^[i] (Q ^ 2) ≠ Q := by
  intro heq
  apply hne
  have hsplit : N = (N - i) + i := by omega
  rw [hsplit, Function.iterate_add_apply, heq, iter_fixed hQ]

theorem OMA.solution : OMA.R_oeis_a400649_R1.H2 := by
  intro q m t hq hsq hwin
  have hm3 : 3 ≤ m := by
    by_contra! hm2
    interval_cases m <;> omega
  have hm_le : m ≤ q + 1 := by nlinarith
  obtain ⟨heq0, heq1_lo, heq1_hi⟩ := hwin q (Or.inl rfl)
  obtain ⟨heqp0, heqp1_lo, heqp1_hi⟩ := hwin (q + 1) (Or.inr rfl)
  have hxit_q : (step q)^[t + 1] (q ^ 2) = q + m + 1 :=
    exact_iter_at_succ hq heq0 heq1_lo heq1_hi
  have hxit_qp : (step (q + 1))^[t + 1] ((q + 1) ^ 2) = q + 1 + m + 1 :=
    exact_iter_at_succ (by omega) heqp0 heqp1_lo heqp1_hi
  have hstep_q1 : step q (q + m + 1) = q + 1 := by
    have hq2_eq : q ^ 2 = (q + m + 1) * (q + 1 - m) := by
      zify [hm_le]
      have hsq_z : (m : ℤ) ^ 2 = 2 * (q : ℤ) + 1 := by exact_mod_cast hsq
      nlinarith
    unfold step
    rw [hq2_eq, Nat.mul_div_right _ (by omega)]
    omega
  have hstep_q2 : step q (q + 1) = q := by
    have hq2_div : q ^ 2 / (q + 1) = q - 1 := by
      have hq2_eq : q ^ 2 = 1 + (q + 1) * (q - 1) := by
        zify [show 1 ≤ q by omega]
        ring
      have h0 : 1 / (q + 1) = 0 := Nat.div_eq_of_lt (by omega)
      rw [hq2_eq, Nat.add_mul_div_left 1 (q - 1) (by omega), h0, zero_add]
    unfold step
    rw [hq2_div]
    omega
  have hstep_qp1 : step (q + 1) (q + 1 + m + 1) = q + 1 := by
    have hqp2_div : (q + 1) ^ 2 / (q + 1 + m + 1) = q + 1 - m := by
      have hqp2_eq : (q + 1) ^ 2 = (q + m) + (q + 1 + m + 1) * (q + 1 - m) := by
        zify [hm_le]
        have hsq_z : (m : ℤ) ^ 2 = 2 * (q : ℤ) + 1 := by exact_mod_cast hsq
        nlinarith
      have h0 : (q + m) / (q + 1 + m + 1) = 0 := Nat.div_eq_of_lt (by omega)
      rw [hqp2_eq, Nat.add_mul_div_left (q + m) (q + 1 - m) (by omega), h0, zero_add]
    unfold step
    rw [hqp2_div]
    omega
  have hit_q_t2 : (step q)^[t + 2] (q ^ 2) = q + 1 := by
    rw [show t + 2 = (t + 1) + 1 by omega, Function.iterate_succ_apply', hxit_q, hstep_q1]
  have hit_q_t3 : (step q)^[t + 3] (q ^ 2) = q := by
    rw [show t + 3 = (t + 2) + 1 by omega, Function.iterate_succ_apply', hit_q_t2, hstep_q2]
  have hit_qp_t2 : (step (q + 1))^[t + 2] ((q + 1) ^ 2) = q + 1 := by
    rw [show t + 2 = (t + 1) + 1 by omega, Function.iterate_succ_apply', hxit_qp, hstep_qp1]
  refine ⟨⟨hit_q_t3, ?_⟩, ⟨hit_qp_t2, ?_⟩⟩
  · intro i hi
    by_contra! hlt
    exact not_hit_before (Q := q) (N := t + 2) (by omega)
      (by rw [hit_q_t2]; omega) (by omega) hi
  · intro i hi
    by_contra! hlt
    exact not_hit_before (Q := q + 1) (N := t + 1) (by omega)
      (by rw [hxit_qp]; omega) (by omega) hi
