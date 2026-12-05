import OMAStatements.S_oeis_a309341

namespace Proof_S_oeis_a309341

open Finset Filter Asymptotics
open scoped BigOperators Topology

/-- The least nonnegative residue of `-x` modulo a positive `m`, for positive `x`. -/
private def residue (x m : ℕ) : ℕ :=
  m - 1 - (x - 1) % m

private lemma residue_lt (x : ℕ) {m : ℕ} (hm : 0 < m) : residue x m < m := by
  exact (Nat.sub_le _ _).trans_lt (by omega)

private lemma residue_add {x m : ℕ} (hx : 0 < x) (hm : 0 < m) :
    residue x m + x = m * ((x - 1) / m + 1) := by
  have hmod := Nat.mod_lt (x - 1) hm
  have hdiv := Nat.mod_add_div (x - 1) m
  simp only [residue, Nat.mul_add, Nat.mul_one]
  omega

private lemma rem_eq {n : ℕ} (hn : 0 < n) (j : ℕ) :
    n * j % (n + j) = residue (n * n) (n + j) := by
  let m := n + j
  let x := n * n
  let q := (x - 1) / m + 1
  change n * j % m = residue x m
  have hm : 0 < m := by dsimp [m]; omega
  have hx : 0 < x := Nat.mul_pos hn hn
  have hnm : n * m = x + n * j := by simp [m, x, Nat.mul_add]
  have hq : q ≤ n := by
    apply Nat.succ_le_of_lt
    apply (Nat.div_lt_iff_lt_mul hm).2
    omega
  have hr : residue x m + x = m * q := residue_add hx hm
  have he : n * j = m * (n - q) + residue x m := by
    have hsplit : m * (n - q) + m * q = n * m := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hq, Nat.mul_comm]
    rw [← hr, hnm] at hsplit
    omega
  calc
    n * j % m = (m * (n - q) + residue x m) % m := congrArg (· % m) he
    _ = residue x m := by
      rw [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (residue_lt x hm)]

private noncomputable def triangle (d : ℕ) : ℝ := (d : ℝ) * ((d : ℝ) + 1) / 2

private lemma sum_triangle (d : ℕ) :
    (∑ i ∈ range d, ((i : ℝ) + 1)) = triangle d := by
  induction d with
  | zero => simp [triangle]
  | succ d ih =>
    rw [sum_range_succ, ih]
    simp only [triangle, Nat.cast_succ]
    ring

private lemma sum_range_ite_lt {d x : ℕ} (hd : d ≤ x) (f : ℕ → ℝ) :
    (∑ i ∈ range x, if i < d then f i else 0) = ∑ i ∈ range d, f i := by
  rw [← sum_filter]
  congr 1
  ext i
  simp only [mem_filter, mem_range]
  omega

/-- Count the pairs of positive integers whose product is less than `x`, weighted by
the first integer. Summing over the second integer gives triangular numbers. -/
private lemma count_multiples (x : ℕ) :
    (∑ m ∈ range x, ((m : ℝ) + 1) * (↑((x - 1) / (m + 1) : ℕ) : ℝ)) =
      ∑ k ∈ range x, triangle ((x - 1) / (k + 1)) := by
  have hle (i : ℕ) : (x - 1) / (i + 1) ≤ x :=
    (Nat.div_le_self _ _).trans (Nat.sub_le _ _)
  calc
    _ = ∑ m ∈ range x, ∑ k ∈ range x,
        if k < (x - 1) / (m + 1) then (m : ℝ) + 1 else 0 := by
      refine sum_congr rfl (fun m _ => ?_)
      rw [sum_range_ite_lt (hle m), sum_const, card_range, nsmul_eq_mul]
      exact mul_comm _ _
    _ = ∑ k ∈ range x, ∑ m ∈ range x,
        if m < (x - 1) / (k + 1) then (m : ℝ) + 1 else 0 := by
      rw [sum_comm]
      refine sum_congr rfl (fun k _ => sum_congr rfl (fun m _ => ?_))
      have h : k < (x - 1) / (m + 1) ↔ m < (x - 1) / (k + 1) := by
        change k + 1 ≤ (x - 1) / (m + 1) ↔ m + 1 ≤ (x - 1) / (k + 1)
        rw [Nat.le_div_iff_mul_le (Nat.succ_pos m),
          Nat.le_div_iff_mul_le (Nat.succ_pos k), Nat.mul_comm (k + 1) (m + 1)]
      simp only [h]
    _ = _ := by
      refine sum_congr rfl (fun k _ => ?_)
      rw [sum_range_ite_lt (hle k), sum_triangle]

private def total (x : ℕ) : ℝ :=
  ∑ m ∈ range x, (residue x (m + 1) : ℝ)

private lemma total_eq {x : ℕ} (hx : 0 < x) :
    total x =
      (∑ k ∈ range x, triangle ((x - 1) / (k + 1))) + triangle x - (x : ℝ) ^ 2 := by
  unfold total
  calc
    _ = ∑ m ∈ range x,
        (((m : ℝ) + 1) * (↑((x - 1) / (m + 1) : ℕ) : ℝ) + ((m : ℝ) + 1) - x) := by
      refine sum_congr rfl (fun m _ => ?_)
      have h := congrArg (fun y : ℕ => (y : ℝ)) (residue_add hx (Nat.succ_pos m))
      push_cast at h
      linarith [h, mul_add ((m : ℝ) + 1) (↑((x - 1) / (m + 1) : ℕ) : ℝ) 1]
    _ = _ := by
      rw [sum_sub_distrib, sum_add_distrib, count_multiples, sum_triangle, sum_const,
        card_range, nsmul_eq_mul, pow_two]

/-- The terms with moduli at most `n`, which lie outside the original sum. -/
private def omitted (n : ℕ) : ℝ :=
  ∑ m ∈ range n, (residue (n * n) (m + 1) : ℝ)

private lemma total_square_eq {n : ℕ} (hn : 0 < n) :
    total (n * n) = omitted n + (OMA.S_oeis_a309341.a n : ℝ) := by
  have hsplit : n + n * (n - 1) = n * n := by
    rw [Nat.mul_sub_left_distrib, Nat.mul_one]
    have := Nat.le_mul_self n
    omega
  calc
    _ = ∑ m ∈ range (n + n * (n - 1)), (residue (n * n) (m + 1) : ℝ) := by
      rw [hsplit, total]
    _ = _ := by
      rw [sum_range_add]
      unfold omitted OMA.S_oeis_a309341.a
      push_cast
      congr 1
      have he : Icc 1 (n * (n - 1)) = Ico 1 (n * (n - 1) + 1) := by
        ext j
        simp only [mem_Icc, mem_Ico]
        omega
      rw [he, sum_Ico_eq_sum_range, Nat.add_sub_cancel]
      refine sum_congr rfl (fun j _ => ?_)
      rw [rem_eq hn, Nat.add_assoc n j 1, Nat.add_comm j 1]

private lemma omitted_nonneg (n : ℕ) : 0 ≤ omitted n :=
  sum_nonneg (fun _ _ => Nat.cast_nonneg _)

private lemma omitted_le (n : ℕ) : omitted n ≤ (n : ℝ) ^ 2 := by
  calc
    _ ≤ ∑ _ ∈ range n, (n : ℝ) := by
      refine sum_le_sum (fun m hm => ?_)
      have h : residue (n * n) (m + 1) < m + 1 := residue_lt _ (Nat.succ_pos m)
      exact_mod_cast (show residue (n * n) (m + 1) ≤ n by
        have := mem_range.mp hm
        omega)
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul, pow_two]

private noncomputable def term (x k : ℕ) : ℝ :=
  triangle ((x - 1) / (k + 1)) / (x : ℝ) ^ 2

private lemma inv_nat_tendsto_zero :
    Tendsto (fun x : ℕ => (x : ℝ)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop

private lemma div_bounds {x k : ℕ} (hx : 0 < x) :
    let q : ℝ := ((x - 1) / (k + 1) : ℕ)
    let b : ℝ := (k : ℝ) + 1
    q * b ≤ x ∧ (x : ℝ) ≤ (q + 1) * b := by
  have hlo : (x - 1) / (k + 1) * (k + 1) ≤ x :=
    (Nat.div_mul_le_self _ _).trans (Nat.sub_le _ _)
  have hhi : x ≤ ((x - 1) / (k + 1) + 1) * (k + 1) := by
    have h := (Nat.div_lt_iff_lt_mul (Nat.succ_pos k)).1
      (Nat.lt_succ_self ((x - 1) / (k + 1)))
    change x - 1 < ((x - 1) / (k + 1) + 1) * (k + 1) at h
    omega
  dsimp only
  exact ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩

private lemma div_ratio_tendsto (k : ℕ) :
    Tendsto (fun x : ℕ => (↑((x - 1) / (k + 1) : ℕ) : ℝ) / (x : ℝ))
      atTop (𝓝 (1 / ((k : ℝ) + 1))) := by
  have hk : 0 < (k : ℝ) + 1 := by positivity
  have hl : Tendsto (fun x : ℕ => 1 / ((k : ℝ) + 1) - (x : ℝ)⁻¹)
      atTop (𝓝 (1 / ((k : ℝ) + 1))) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub inv_nat_tendsto_zero
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with x hx
    have hx' : 0 < (x : ℝ) := by exact_mod_cast hx
    have hh := (div_bounds (k := k) hx).2
    rw [← one_div, sub_div' hx'.ne', div_le_div_iff_of_pos_right hx']
    have hh' := (div_le_iff₀ hk).2 hh
    have hq : (x : ℝ) / ((k : ℝ) + 1) - 1 ≤ ↑((x - 1) / (k + 1) : ℕ) := by
      linarith
    simpa only [div_eq_mul_inv, one_mul, mul_comm] using hq
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with x hx
    have hx' : 0 < (x : ℝ) := by exact_mod_cast hx
    rw [div_le_div_iff₀ hx' hk, one_mul]
    exact (div_bounds (k := k) hx).1

private lemma term_tendsto (k : ℕ) :
    Tendsto (fun x => term x k) atTop (𝓝 ((1 / ((k : ℝ) + 1) ^ 2) / 2)) := by
  have h := div_ratio_tendsto k
  have h' := h.add inv_nat_tendsto_zero
  simp only [add_zero] at h'
  convert (h.mul h').div_const (2 : ℝ) using 1
  · funext x
    simp only [term, triangle, div_eq_mul_inv]
    ring
  · have hpow : (1 / ((k : ℝ) + 1)) ^ 2 = 1 / ((k : ℝ) + 1) ^ 2 := by
      rw [div_pow, one_pow]
    rw [← hpow, pow_two]

private lemma term_le {x : ℕ} (hx : 0 < x) (k : ℕ) :
    ‖term x k‖ ≤ 1 / ((k : ℝ) + 1) ^ 2 := by
  let d := (x - 1) / (k + 1)
  have hd : 0 ≤ (d : ℝ) := Nat.cast_nonneg _
  have hx' : 0 < (x : ℝ) := by exact_mod_cast hx
  have hk : 0 < (k : ℝ) + 1 := by positivity
  have hd' : (d : ℝ) / (x : ℝ) ≤ 1 / ((k : ℝ) + 1) := by
    rw [div_le_div_iff₀ hx' hk, one_mul]
    exact (div_bounds (k := k) hx).1
  rw [Real.norm_eq_abs, abs_of_nonneg (by unfold term triangle; positivity)]
  calc
    term x k ≤ (d : ℝ) ^ 2 / (x : ℝ) ^ 2 := by
      unfold term
      change triangle d / (x : ℝ) ^ 2 ≤ _
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      by_cases hzero : d = 0
      · simp [triangle, hzero]
      · have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hzero)
        unfold triangle
        nlinarith [mul_nonneg hd (sub_nonneg.mpr hd1)]
    _ ≤ _ := by
      simpa only [div_pow, one_pow] using
        pow_le_pow_left₀ (show 0 ≤ (d : ℝ) / (x : ℝ) by positivity) hd' 2

private lemma shifted_zeta :
    HasSum (fun k : ℕ => 1 / ((k : ℝ) + 1) ^ 2) (Real.pi ^ 2 / 6) := by
  simpa only [Nat.cast_add, Nat.cast_one] using
    (hasSum_nat_add_iff (f := fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) 1).2
    (by simpa using hasSum_zeta_two)

/-- The normalized triangular numbers are dominated by the summable inverse squares. -/
private lemma sum_term_tendsto :
    Tendsto (fun x => ∑' k, term x k) atTop (𝓝 (Real.pi ^ 2 / 12)) := by
  have h := tendsto_tsum_of_dominated_convergence shifted_zeta.summable term_tendsto
    (eventually_gt_atTop (0 : ℕ) |>.mono (fun _ hx => term_le hx))
  have hz := (shifted_zeta.div_const (2 : ℝ)).tsum_eq
  rw [hz] at h
  convert h using 2
  ring

private lemma sum_term_eq (x : ℕ) :
    (∑' k, term x k) = (∑ k ∈ range x, triangle ((x - 1) / (k + 1))) / (x : ℝ) ^ 2 := by
  rw [tsum_eq_sum (s := range x)]
  · simp only [term, sum_div]
  · intro k hk
    have h : x - 1 < k + 1 := by
      simp only [mem_range] at hk
      omega
    simp [term, triangle, Nat.div_eq_of_lt h]

private lemma total_tendsto :
    Tendsto (fun x => total x / (x : ℝ) ^ 2) atTop
      (𝓝 (Real.pi ^ 2 / 12 - 1 / 2)) := by
  have hc : Tendsto (fun x : ℕ => (1 + (x : ℝ)⁻¹) / 2) atTop (𝓝 (1 / 2)) := by
    simpa only [add_zero] using (tendsto_const_nhds.add inv_nat_tendsto_zero).div_const (2 : ℝ)
  have h := (sum_term_tendsto.add hc).sub
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1))
  have h' : Tendsto (fun x => (∑' k, term x k) + (1 + (x : ℝ)⁻¹) / 2 - 1) atTop
      (𝓝 (Real.pi ^ 2 / 12 - 1 / 2)) := by
    convert h using 2
    ring
  refine h'.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with x hx
  have hx' : (x : ℝ) ≠ 0 := by positivity
  rw [sum_term_eq, total_eq hx, sub_div, add_div, div_self (pow_ne_zero _ hx')]
  unfold triangle
  field_simp

private lemma omitted_tendsto :
    Tendsto (fun n => omitted n / (n : ℝ) ^ 4) atTop (𝓝 0) := by
  apply squeeze_zero' _ _ (show Tendsto (fun n : ℕ => ((n : ℝ)⁻¹) ^ 2) atTop (𝓝 0) by
    simpa using inv_nat_tendsto_zero.pow 2)
  · exact Eventually.of_forall (fun n => div_nonneg (omitted_nonneg n) (by positivity))
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hn' : (n : ℝ) ≠ 0 := by positivity
    calc
      _ ≤ (n : ℝ) ^ 2 / (n : ℝ) ^ 4 := div_le_div_of_nonneg_right (omitted_le n) (by positivity)
      _ = _ := by field_simp

private noncomputable def constant : ℝ := Real.pi ^ 2 / 12 - 1 / 2

private lemma ratio_tendsto :
    Tendsto (fun n => (OMA.S_oeis_a309341.a n : ℝ) / (n : ℝ) ^ 4) atTop
      (𝓝 constant) := by
  have hs : Tendsto (fun n : ℕ => n * n) atTop atTop :=
    tendsto_atTop_mono Nat.le_mul_self tendsto_id
  have ht : Tendsto (fun n : ℕ => total (n * n) / (n : ℝ) ^ 4) atTop (𝓝 constant) := by
    unfold constant
    convert total_tendsto.comp hs using 1
    funext n
    simp only [Function.comp_apply, Nat.cast_mul]
    ring
  have h := ht.sub omitted_tendsto
  rw [sub_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  rw [total_square_eq hn, add_div]
  ring

private lemma constant_bounds : 0.32246 ≤ constant ∧ constant < 0.32247 := by
  have hlo := Real.pi_gt_d6
  have hhi := Real.pi_lt_d6
  have hp := Real.pi_pos
  constructor
  · unfold constant
    nlinarith [mul_nonneg (sub_nonneg.mpr hlo.le)
      (show 0 ≤ Real.pi + 3.141592 by positivity)]
  · unfold constant
    nlinarith [mul_nonneg (sub_nonneg.mpr hhi.le)
      (show 0 ≤ (3.141593 : ℝ) + Real.pi by positivity)]

lemma result :
    ∃ c : ℝ, 0.32246 ≤ c ∧ c < 0.32247 ∧
      Asymptotics.IsEquivalent atTop (fun n : ℕ => (OMA.S_oeis_a309341.a n : ℝ))
        (fun n : ℕ => c * (n : ℝ) ^ 4) := by
  refine ⟨constant, constant_bounds.1, constant_bounds.2, ?_⟩
  apply isEquivalent_of_tendsto_one
  have hc : 0 < constant := lt_of_lt_of_le (by norm_num) constant_bounds.1
  have h := ratio_tendsto.div_const constant
  rw [div_self hc.ne'] at h
  convert h using 1
  funext n
  simp only [Pi.div_apply]
  rw [div_div, mul_comm]

end Proof_S_oeis_a309341

theorem OMA.solution : type_of% @OMA.S_oeis_a309341.main := by
  exact Proof_S_oeis_a309341.result
