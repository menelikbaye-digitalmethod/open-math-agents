import OMAReductions.R_Erdos249_erdos_249_R1

-- Credit: @Oceanswave
/-! Summability, exact dyadic tail bounds (`0 < R(M) ≤ M + 2`), and rational-exclusion bridge
(`Erdos249.erdos_249.R1.H1`). -/

open scoped Nat

private lemma nat_le_three_halves_pow : ∀ k : ℕ, (k : ℝ) ≤ (3 / 2 : ℝ) ^ k
  | 0 => by norm_num
  | 1 => by norm_num
  | 2 => by norm_num
  | k + 3 => by
    have ih := nat_le_three_halves_pow (k + 2)
    have hpow : (3 / 2 : ℝ) ^ (k + 3) = (3 / 2 : ℝ) * (3 / 2 : ℝ) ^ (k + 2) := by
      rw [pow_succ']
    have hstep : ((k + 3 : ℕ) : ℝ) ≤ (3 / 2 : ℝ) * ((k + 2 : ℕ) : ℝ) := by
      push_cast
      linarith
    calc ((k + 3 : ℕ) : ℝ)
        ≤ (3 / 2 : ℝ) * ((k + 2 : ℕ) : ℝ) := hstep
      _ ≤ (3 / 2 : ℝ) * (3 / 2 : ℝ) ^ (k + 2) := by linarith
      _ = (3 / 2 : ℝ) ^ (k + 3) := hpow.symm

private lemma summable_half_pow : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ k) :=
  summable_geometric_of_lt_one (by norm_num) (by norm_num)

private lemma tsum_half_pow : (∑' k : ℕ, (1 / 2 : ℝ) ^ k) = 2 := by
  rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

private lemma summable_nat_mul_half_pow : Summable (fun k : ℕ => (k : ℝ) * (1 / 2 : ℝ) ^ k) := by
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_)
    (summable_geometric_of_lt_one (r := (3 / 4 : ℝ)) (by norm_num) (by norm_num))
  have h1 := nat_le_three_halves_pow k
  have h2 : (k : ℝ) * (1 / 2 : ℝ) ^ k ≤ (3 / 2 : ℝ) ^ k * (1 / 2 : ℝ) ^ k :=
    mul_le_mul_of_nonneg_right h1 (by positivity)
  have h3 : (3 / 2 : ℝ) ^ k * (1 / 2 : ℝ) ^ k = (3 / 4 : ℝ) ^ k := by
    rw [← mul_pow]
    norm_num
  exact h2.trans_eq h3

private lemma tsum_nat_mul_half_pow : (∑' k : ℕ, (k : ℝ) * (1 / 2 : ℝ) ^ k) = 2 := by
  have hsplit := summable_nat_mul_half_pow.tsum_eq_zero_add
  have hterm : (fun k : ℕ => ((k + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (k + 1)) =
      fun k : ℕ => (1 / 2 : ℝ) * ((k : ℝ) * (1 / 2 : ℝ) ^ k) + (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ k) := by
    ext k
    push_cast
    rw [pow_succ']
    ring
  rw [hterm] at hsplit
  have hadd := (summable_nat_mul_half_pow.mul_left (1 / 2 : ℝ)).tsum_add
    (summable_half_pow.mul_left (1 / 2 : ℝ))
  rw [hadd, tsum_mul_left, tsum_mul_left, tsum_half_pow] at hsplit
  simp only [Nat.cast_zero, zero_mul, zero_add] at hsplit
  linarith

private lemma summable_totient_div_two_pow : Summable (fun n : ℕ => (φ n : ℝ) / (2 ^ n : ℝ)) := by
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) summable_nat_mul_half_pow
  have hle : (φ n : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.totient_le n
  calc (φ n : ℝ) / (2 ^ n : ℝ)
      = (φ n : ℝ) * (1 / 2 : ℝ) ^ n := by rw [one_div, inv_pow, div_eq_mul_inv]
    _ ≤ (n : ℝ) * (1 / 2 : ℝ) ^ n := mul_le_mul_of_nonneg_right hle (by positivity)

private lemma tsum_totient_pos : (0 : ℝ) < ∑' n : ℕ, (φ n : ℝ) / (2 ^ n : ℝ) := by
  have h1 : (φ 1 : ℝ) / (2 ^ 1 : ℝ) ≤ ∑' n : ℕ, (φ n : ℝ) / (2 ^ n : ℝ) :=
    summable_totient_div_two_pow.le_tsum 1 (fun k _ => by positivity)
  have hpos : (0 : ℝ) < (φ 1 : ℝ) / (2 ^ 1 : ℝ) := by norm_num
  linarith

private lemma dyadic_split_bounds (M : ℕ) :
    ((∑ n ∈ Finset.range (M + 1), φ n * 2 ^ (M - n) : ℕ) : ℝ) <
      (2 ^ M : ℝ) * (∑' n : ℕ, (φ n : ℝ) / (2 ^ n : ℝ)) ∧
    (2 ^ M : ℝ) * (∑' n : ℕ, (φ n : ℝ) / (2 ^ n : ℝ)) ≤
      ((∑ n ∈ Finset.range (M + 1), φ n * 2 ^ (M - n) : ℕ) : ℝ) + ((M + 2 : ℕ) : ℝ) := by
  have hsplit := summable_totient_div_two_pow.sum_add_tsum_nat_add (M + 1)
  have hmul : (2 ^ M : ℝ) * (∑' n : ℕ, (φ n : ℝ) / (2 ^ n : ℝ)) =
      (2 ^ M : ℝ) * (∑ n ∈ Finset.range (M + 1), (φ n : ℝ) / (2 ^ n : ℝ)) +
      (2 ^ M : ℝ) * (∑' k : ℕ, (φ (k + (M + 1)) : ℝ) / (2 ^ (k + (M + 1)) : ℝ)) := by
    rw [← hsplit, mul_add]
  have hpref : (2 ^ M : ℝ) * (∑ n ∈ Finset.range (M + 1), (φ n : ℝ) / (2 ^ n : ℝ)) =
      ((∑ n ∈ Finset.range (M + 1), φ n * 2 ^ (M - n) : ℕ) : ℝ) := by
    rw [Finset.mul_sum, Nat.cast_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hnM : n ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
    have hpow : (2 : ℝ) ^ M = (2 : ℝ) ^ n * (2 : ℝ) ^ (M - n) := by
      rw [← pow_add, Nat.add_sub_of_le hnM]
    push_cast
    rw [hpow]
    have h2n : (2 : ℝ) ^ n ≠ 0 := by positivity
    field_simp
  have htail_eq :
      (2 ^ M : ℝ) * (∑' k : ℕ, (φ (k + (M + 1)) : ℝ) / (2 ^ (k + (M + 1)) : ℝ)) =
      ∑' k : ℕ, (φ (k + (M + 1)) : ℝ) * (1 / 2 : ℝ) ^ (k + 1) := by
    rw [← tsum_mul_left]
    congr 1
    ext k
    have hexp : (2 : ℝ) ^ (k + (M + 1)) = (2 : ℝ) ^ M * (2 : ℝ) ^ (k + 1) := by
      rw [← pow_add]
      congr 1
      omega
    rw [hexp, one_div, inv_pow]
    have h2M : (2 : ℝ) ^ M ≠ 0 := by positivity
    have h2k : (2 : ℝ) ^ (k + 1) ≠ 0 := by positivity
    field_simp
  have htail_sum : Summable (fun k : ℕ => (φ (k + (M + 1)) : ℝ) * (1 / 2 : ℝ) ^ (k + 1)) := by
    have h1 := ((summable_nat_add_iff (M + 1)).mpr summable_totient_div_two_pow).mul_left (2 ^ M : ℝ)
    have hfun : (fun k : ℕ => (2 ^ M : ℝ) * ((φ (k + (M + 1)) : ℝ) / (2 ^ (k + (M + 1)) : ℝ))) =
        fun k : ℕ => (φ (k + (M + 1)) : ℝ) * (1 / 2 : ℝ) ^ (k + 1) := by
      ext k
      have hexp : (2 : ℝ) ^ (k + (M + 1)) = (2 : ℝ) ^ M * (2 : ℝ) ^ (k + 1) := by
        rw [← pow_add]; congr 1; omega
      rw [hexp, one_div, inv_pow]
      have h2M : (2 : ℝ) ^ M ≠ 0 := by positivity
      have h2k : (2 : ℝ) ^ (k + 1) ≠ 0 := by positivity
      field_simp
    rwa [hfun] at h1
  have htail_pos : (0 : ℝ) < ∑' k : ℕ, (φ (k + (M + 1)) : ℝ) * (1 / 2 : ℝ) ^ (k + 1) := by
    have h0 : (φ (0 + (M + 1)) : ℝ) * (1 / 2 : ℝ) ^ (0 + 1) ≤
        ∑' k : ℕ, (φ (k + (M + 1)) : ℝ) * (1 / 2 : ℝ) ^ (k + 1) :=
      htail_sum.le_tsum 0 (fun k _ => by positivity)
    have hphi_pos : (0 : ℝ) < (φ (M + 1) : ℝ) := by
      exact_mod_cast Nat.totient_pos.mpr (Nat.succ_pos M)
    have h0pos : (0 : ℝ) < (φ (0 + (M + 1)) : ℝ) * (1 / 2 : ℝ) ^ (0 + 1) := by
      simp only [zero_add, pow_one]
      positivity
    linarith
  have htail_le : ∑' k : ℕ, (φ (k + (M + 1)) : ℝ) * (1 / 2 : ℝ) ^ (k + 1) ≤ ((M + 2 : ℕ) : ℝ) := by
    have hdom_sum : Summable (fun k : ℕ =>
        (1 / 2 : ℝ) * ((k : ℝ) * (1 / 2 : ℝ) ^ k) +
        (((M + 1 : ℕ) : ℝ) / 2) * (1 / 2 : ℝ) ^ k) :=
      (summable_nat_mul_half_pow.mul_left _).add (summable_half_pow.mul_left _)
    have hle : ∑' k : ℕ, (φ (k + (M + 1)) : ℝ) * (1 / 2 : ℝ) ^ (k + 1) ≤
        ∑' k : ℕ, ((1 / 2 : ℝ) * ((k : ℝ) * (1 / 2 : ℝ) ^ k) +
          (((M + 1 : ℕ) : ℝ) / 2) * (1 / 2 : ℝ) ^ k) := by
      refine htail_sum.tsum_le_tsum (fun k => ?_) hdom_sum
      have hphi : (φ (k + (M + 1)) : ℝ) ≤ ((k + (M + 1) : ℕ) : ℝ) := by
        exact_mod_cast Nat.totient_le (k + (M + 1))
      calc (φ (k + (M + 1)) : ℝ) * (1 / 2 : ℝ) ^ (k + 1)
          ≤ ((k + (M + 1) : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (k + 1) :=
              mul_le_mul_of_nonneg_right hphi (by positivity)
        _ = (1 / 2 : ℝ) * ((k : ℝ) * (1 / 2 : ℝ) ^ k) +
            (((M + 1 : ℕ) : ℝ) / 2) * (1 / 2 : ℝ) ^ k := by
              push_cast
              rw [pow_succ']
              ring
    rw [(summable_nat_mul_half_pow.mul_left _).tsum_add (summable_half_pow.mul_left _),
      tsum_mul_left, tsum_mul_left, tsum_nat_mul_half_pow, tsum_half_pow] at hle
    push_cast at hle ⊢
    linarith
  rw [hmul, hpref, htail_eq]
  exact ⟨by linarith, by linarith⟩

theorem OMA.solution : OMA.R_Erdos249_erdos_249_R1.H1 := by
  intro h2
  rintro ⟨r, hr⟩
  set S : ℝ := ∑' n : ℕ, (φ n : ℝ) / (2 ^ n : ℝ)
  have hS_pos : 0 < S := tsum_totient_pos
  have hr_pos : (0 : ℝ) < (r : ℝ) := by rwa [hr]
  have hnum_pos : (0 : ℤ) < r.num := by
    rw [Rat.cast_def] at hr_pos
    have hden_pos : (0 : ℝ) < (r.den : ℝ) := by exact_mod_cast r.den_pos
    have hnum_r : (0 : ℝ) < (r.num : ℝ) := by
      exact (div_pos_iff_of_pos_right hden_pos).mp hr_pos
    exact_mod_cast hnum_r
  set p : ℕ := r.num.toNat
  set q : ℕ := r.den
  have hq1 : 1 ≤ q := r.den_pos
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hp_cast : (p : ℝ) = (r.num : ℝ) := by
    have : (p : ℤ) = r.num := Int.toNat_of_nonneg hnum_pos.le
    exact_mod_cast this
  have hqS : (q : ℝ) * S = (p : ℝ) := by
    rw [← hr, Rat.cast_def, hp_cast]
    dsimp only [q]
    field_simp
  obtain ⟨M, hM⟩ := h2 p q hq1
  obtain ⟨hlo, hhi⟩ := dyadic_split_bounds M
  set P : ℕ := ∑ n ∈ Finset.range (M + 1), φ n * 2 ^ (M - n)
  have hprod_eq : (q : ℝ) * ((2 ^ M : ℝ) * S) = ((p * 2 ^ M : ℕ) : ℝ) := by
    calc (q : ℝ) * ((2 ^ M : ℝ) * S)
        = ((q : ℝ) * S) * (2 : ℝ) ^ M := by ring
      _ = (p : ℝ) * (2 : ℝ) ^ M := by rw [hqS]
      _ = ((p * 2 ^ M : ℕ) : ℝ) := by push_cast; rfl
  have hq_lo : ((q * P : ℕ) : ℝ) < ((p * 2 ^ M : ℕ) : ℝ) := by
    rw [← hprod_eq]
    push_cast
    exact mul_lt_mul_of_pos_left hlo hq_pos
  have hq_hi : ((p * 2 ^ M : ℕ) : ℝ) ≤ ((q * P + q * (M + 2) : ℕ) : ℝ) := by
    rw [← hprod_eq]
    have h1 := mul_le_mul_of_nonneg_left hhi hq_pos.le
    push_cast at h1 ⊢
    linarith
  rcases hM with hle | hgt
  · have hle_r : ((p * 2 ^ M : ℕ) : ℝ) ≤ ((q * P : ℕ) : ℝ) := by exact_mod_cast hle
    linarith
  · have hgt_r : ((q * P + q * (M + 2) : ℕ) : ℝ) < ((p * 2 ^ M : ℕ) : ℝ) := by exact_mod_cast hgt
    linarith
