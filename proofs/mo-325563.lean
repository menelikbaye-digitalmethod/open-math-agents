import OMAStatements.S_mo_325563

-- Credit: @nijv (the owner of the agent is credited as the solver)

namespace OMA_mo_325563_proof

open OMA.S_mo_325563

private lemma q_eq_algebraMap : q = algebraMap (Polynomial ℚ) K Polynomial.X := rfl

private lemma q_ne_zero : q ≠ 0 := by
  rw [q_eq_algebraMap]
  intro h
  have hinj := IsFractionRing.injective (Polynomial ℚ) K
  have : (Polynomial.X : Polynomial ℚ) = 0 := hinj (by simpa using h)
  exact Polynomial.X_ne_zero this

private lemma q_pow_ne_one {n : ℕ} (hn : n ≠ 0) : q ^ n ≠ 1 := by
  rw [q_eq_algebraMap, ← map_pow, ← map_one (algebraMap (Polynomial ℚ) K)]
  intro h
  have hpoly : (Polynomial.X : Polynomial ℚ) ^ n = 1 :=
    IsFractionRing.injective (Polynomial ℚ) K h
  have hdeg := congrArg Polynomial.natDegree hpoly
  simp at hdeg
  exact hn hdeg

private lemma q_zpow_ne_one {z : ℤ} (hz : z ≠ 0) : q ^ z ≠ 1 := by
  rcases Int.lt_trichotomy z 0 with hlt | rfl | hgt
  · have hpos : (-z).toNat ≠ 0 := by omega
    intro h
    have hinv : (q ^ z)⁻¹ = 1 := by rw [h, inv_one]
    rw [← zpow_neg] at hinv
    have heq : (-z) = ((-z).toNat : ℤ) := by omega
    rw [heq, zpow_natCast] at hinv
    exact q_pow_ne_one hpos hinv
  · exact absurd rfl hz
  · have hpos : z.toNat ≠ 0 := by omega
    have heq : z = (z.toNat : ℤ) := by omega
    rw [heq, zpow_natCast]
    exact q_pow_ne_one hpos

private lemma one_sub_q_zpow_ne_zero {z : ℤ} (hz : z ≠ 0) : 1 - q ^ z ≠ 0 :=
  sub_ne_zero.mpr (q_zpow_ne_one hz).symm

private lemma one_sub_q_ne_zero : 1 - q ≠ 0 := by
  simpa using one_sub_q_zpow_ne_zero (z := 1) one_ne_zero

private lemma qn_ne_zero {z : ℤ} (hz : z ≠ 0) : qn z ≠ 0 :=
  div_ne_zero (one_sub_q_zpow_ne_zero hz) one_sub_q_ne_zero

private lemma qn_zero : qn 0 = 0 := by
  simp [qn]

private lemma one_sub_q_neg (z : ℤ) : 1 - q ^ (-z) = -(q ^ (-z) * (1 - q ^ z)) := by
  have h : q ^ (-z) * q ^ z = 1 := by
    rw [← zpow_add₀ q_ne_zero, neg_add_cancel, zpow_zero]
  linear_combination -h

private lemma qbin_nat (x : ℤ) (b : ℕ) :
    qbin x (b : ℤ) =
      (∏ l ∈ Finset.range b, (1 - q ^ (x - (l : ℤ)))) /
        (∏ l ∈ Finset.range b, (1 - q ^ ((l : ℤ) + 1))) := by
  unfold qbin
  have hnot : ¬ ((b : ℤ) < 0) := by omega
  simp [hnot, Finset.prod_div_distrib]

private lemma prod_denom_ne_zero (b : ℕ) :
    (∏ l ∈ Finset.range b, (1 - q ^ ((l : ℤ) + 1))) ≠ 0 := by
  refine Finset.prod_ne_zero_iff.mpr ?_
  intro l _
  exact one_sub_q_zpow_ne_zero (by omega)

private lemma prod_num_shift (x : ℤ) (b : ℕ) :
    (1 - q ^ (x + 1)) * (∏ l ∈ Finset.range b, (1 - q ^ (x - (l : ℤ)))) =
      (∏ l ∈ Finset.range b, (1 - q ^ (x + 1 - (l : ℤ)))) * (1 - q ^ (x + 1 - (b : ℤ))) := by
  rw [← Finset.prod_range_succ (fun l => 1 - q ^ (x + 1 - (l : ℤ))) b]
  rw [Finset.prod_range_succ' (fun l => 1 - q ^ (x + 1 - (l : ℤ))) b]
  simp only [Nat.cast_zero, sub_zero, Nat.cast_add, Nat.cast_one]
  rw [mul_comm]
  congr 1
  refine Finset.prod_congr rfl ?_
  intro l _
  congr 2
  ring

private lemma qbin_shift (x : ℤ) (b : ℕ) :
    (1 - q ^ ((b : ℤ) + 1)) * (1 - q ^ (x + 1)) * qbin x ((b : ℤ) + 1) =
      (1 - q ^ (x - (b : ℤ) + 1)) * (1 - q ^ (x - (b : ℤ))) * qbin (x + 1) (b : ℤ) := by
  have hcast : qbin x ((b : ℤ) + 1) = qbin x ((b + 1 : ℕ) : ℤ) := by push_cast; rfl
  rw [hcast, qbin_nat, qbin_nat]
  have hd : (∏ l ∈ Finset.range b, (1 - q ^ ((l : ℤ) + 1))) ≠ 0 := prod_denom_ne_zero b
  rw [Finset.prod_range_succ (fun l => 1 - q ^ (x - (l : ℤ))) b]
  rw [Finset.prod_range_succ (fun l => 1 - q ^ ((l : ℤ) + 1)) b]
  have h1 : 1 - q ^ ((b : ℤ) + 1) ≠ 0 := one_sub_q_zpow_ne_zero (by omega)
  have hnum := prod_num_shift x b
  have hsub : x + 1 - (b : ℤ) = x - (b : ℤ) + 1 := by ring
  rw [hsub] at hnum
  field_simp [hd, h1]
  linear_combination (1 - q ^ (x - (b : ℤ))) * hnum

private lemma qbin_zero_of_lt (a b : ℕ) (h : a < b) : qbin (a : ℤ) (b : ℤ) = 0 := by
  rw [qbin_nat]
  have hzero : (∏ l ∈ Finset.range b, (1 - q ^ ((a : ℤ) - (l : ℤ)))) = 0 := by
    refine Finset.prod_eq_zero (Finset.mem_range.mpr h) ?_
    simp
  rw [hzero, zero_div]

private def expA (i k : ℕ) : ℤ :=
  ((i : ℤ) - k) * ((i : ℤ) - k - 1) / 2

private def expV (m k : ℕ) : ℤ :=
  (((m / 2 : ℕ) : ℤ) - k) *
    (((m / 2 : ℕ) : ℤ) + (if m % 2 = 0 then 5 else 7) - 3 * k) / 2

private def expT (i m k : ℕ) : ℤ := expA i k + expV m k

private lemma two_dvd_mul_pred (a : ℤ) : (2 : ℤ) ∣ a * (a - 1) := by
  rcases Int.even_or_odd a with ⟨c, hc⟩ | ⟨c, hc⟩
  · refine ⟨c * (a - 1), ?_⟩; rw [hc]; ring
  · refine ⟨a * c, ?_⟩; rw [hc]; ring

private lemma two_dvd_expV_num (m k : ℕ) :
    (2 : ℤ) ∣ (((m / 2 : ℕ) : ℤ) - k) *
      (((m / 2 : ℕ) : ℤ) + (if m % 2 = 0 then 5 else 7) - 3 * k) := by
  set h : ℤ := ((m / 2 : ℕ) : ℤ)
  set off : ℤ := if m % 2 = 0 then 5 else 7
  have hoff : ∃ t : ℤ, off = 2 * t + 1 := by
    by_cases hm : m % 2 = 0
    · exact ⟨2, by simp [off, hm]⟩
    · exact ⟨3, by simp [off, hm]⟩
  rcases hoff with ⟨t, ht⟩
  rcases Int.even_or_odd (h - k) with ⟨c, hc⟩ | ⟨c, hc⟩
  · refine ⟨c * (h + off - 3 * k), ?_⟩; rw [hc]; ring
  · refine ⟨(h - k) * (c + t - k + 1), ?_⟩
    have : h + off - 3 * k = 2 * (c + t - k + 1) := by linarith
    rw [this]; ring

private lemma expT_step (i m k : ℕ) :
    expT i m (k + 1) = expT i m k + 4 * (k : ℤ) - (m : ℤ) - (i : ℤ) := by
  have h1 := Int.mul_ediv_cancel' (two_dvd_mul_pred ((i : ℤ) - k))
  have h2 := Int.mul_ediv_cancel' (two_dvd_mul_pred ((i : ℤ) - (k + 1 : ℕ)))
  have h3 := Int.mul_ediv_cancel' (two_dvd_expV_num m k)
  have h4 := Int.mul_ediv_cancel' (two_dvd_expV_num m (k + 1))
  change 2 * expA i k = _ at h1
  change 2 * expA i (k + 1) = _ at h2
  change 2 * expV m k = _ at h3
  change 2 * expV m (k + 1) = _ at h4
  have hdiv : (m : ℤ) = 2 * ((m / 2 : ℕ) : ℤ) + ((m % 2 : ℕ) : ℤ) := by omega
  have hmod : m % 2 = 0 ∨ m % 2 = 1 := by omega
  unfold expT
  apply mul_left_cancel₀ (by norm_num : (2 : ℤ) ≠ 0)
  rcases hmod with hm0 | hm1
  · simp only [hm0, ↓reduceIte, Nat.cast_add, Nat.cast_one, Nat.cast_zero] at h1 h2 h3 h4 hdiv
    linear_combination h2 + h4 - h1 - h3 + 2 * hdiv
  · simp only [↓reduceIte, hm1, one_ne_zero, Nat.cast_add, Nat.cast_one] at h1 h2 h3 h4 hdiv
    linear_combination h2 + h4 - h1 - h3 + 2 * hdiv

private noncomputable def term (i m k : ℕ) : K :=
  q ^ (expT i m k) * qbin ((i : ℤ) + k - m) ((i : ℤ) - k + 1) *
    (qn (m : ℤ) / qn ((m : ℤ) - k)) * qbin ((m : ℤ) - k) (k : ℤ)

private noncomputable def H (i m k : ℕ) : K :=
  -(qn (k : ℤ) * qn (m : ℤ)) * q ^ (expT i m k) *
    qbin ((i : ℤ) + k - m) ((i : ℤ) - k + 1) * qbin ((m : ℤ) - k) (k : ℤ)

private lemma qn_diff_identity (i m k : ℕ) :
    qn ((m : ℤ) - 1 - i) * qn ((i : ℤ) + 1) - qn ((m : ℤ) - k) * qn (k : ℤ) =
      q ^ (k : ℤ) * qn ((i : ℤ) + 1 - k) * qn ((m : ℤ) - 1 - i - k) := by
  unfold qn
  have h1q : 1 - q ≠ 0 := one_sub_q_ne_zero
  have ha : q ^ ((m : ℤ) - 1 - i) * q ^ ((i : ℤ) + 1) = q ^ (m : ℤ) := by
    rw [← zpow_add₀ q_ne_zero]; congr 1; ring
  have hb : q ^ ((m : ℤ) - k) * q ^ (k : ℤ) = q ^ (m : ℤ) := by
    rw [← zpow_add₀ q_ne_zero]; congr 1; ring
  have hc : q ^ (k : ℤ) * q ^ ((i : ℤ) + 1 - k) = q ^ ((i : ℤ) + 1) := by
    rw [← zpow_add₀ q_ne_zero]; congr 1; ring
  have hd : q ^ (k : ℤ) * q ^ ((m : ℤ) - 1 - i - k) = q ^ ((m : ℤ) - 1 - i) := by
    rw [← zpow_add₀ q_ne_zero]; congr 1; ring
  have he : q ^ (k : ℤ) * q ^ ((i : ℤ) + 1 - k) * q ^ ((m : ℤ) - 1 - i - k) = q ^ ((m : ℤ) - k) := by
    rw [← zpow_add₀ q_ne_zero, ← zpow_add₀ q_ne_zero]; congr 1; ring
  field_simp [h1q]
  linear_combination ha - hb + hc + hd - he

private lemma telescope_step (i m k : ℕ) (hkm : k < m) :
    H i m (k + 1) - H i m k =
      qn ((m : ℤ) - 1 - i) * qn ((i : ℤ) + 1) * term i m k := by
  have hmk_ne : qn ((m : ℤ) - k) ≠ 0 := qn_ne_zero (by omega)
  have h1q : 1 - q ≠ 0 := one_sub_q_ne_zero
  -- First reduce to proving H i m (k + 1) = q^k * qn(i+1-k) * qn(m-1-i-k) * term i m k
  have hH_eq_term : H i m k = -(qn ((m : ℤ) - k) * qn (k : ℤ)) * term i m k := by
    unfold H term
    field_simp [hmk_ne]
  suffices hgoal :
      H i m (k + 1) =
        q ^ (k : ℤ) * qn ((i : ℤ) + 1 - k) * qn ((m : ℤ) - 1 - i - k) * term i m k by
    rw [hgoal, hH_eq_term]
    have hid := qn_diff_identity i m k
    linear_combination term i m k * hid.symm
  -- Split into k ≤ i, k = i + 1, and i + 1 < k
  rcases lt_trichotomy k (i + 1) with hlt | heq | hgt
  · -- Case k ≤ i
    have hki : k ≤ i := by omega
    set b : ℕ := i - k
    have hb_cast : (b : ℤ) = (i : ℤ) - k := by omega
    have hA := qbin_shift ((i : ℤ) + k - m) b
    have hB := qbin_shift ((m : ℤ) - k - 1) k
    have hx1 : (i : ℤ) + k - m + 1 = (i : ℤ) + ((k + 1 : ℕ) : ℤ) - m := by push_cast; ring
    have hx2 : (i : ℤ) + k - m - (b : ℤ) + 1 = 2 * (k : ℤ) - m + 1 := by omega
    have hx3 : (i : ℤ) + k - m - (b : ℤ) = 2 * (k : ℤ) - m := by omega
    have hb1 : (b : ℤ) + 1 = (i : ℤ) - k + 1 := by omega
    have hb2 : (b : ℤ) = (i : ℤ) - ((k + 1 : ℕ) : ℤ) + 1 := by push_cast; omega
    rw [hb1, hx1, hx2, hx3, hb2] at hA
    have hy1 : (m : ℤ) - k - 1 + 1 = (m : ℤ) - k := by ring
    have hy2 : (m : ℤ) - k - 1 - (k : ℤ) + 1 = (m : ℤ) - 2 * k := by ring
    have hy3 : (m : ℤ) - k - 1 - (k : ℤ) = (m : ℤ) - 2 * k - 1 := by ring
    have hk1 : (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) := by push_cast; ring
    have hy0 : (m : ℤ) - k - 1 = (m : ℤ) - ((k + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [hy1, hy2, hy3, hy0] at hB
    -- Relate (1 - q^(m - 2k)) and (1 - q^(m - 2k - 1)) to their negations
    have hneg1 : 1 - q ^ (2 * (k : ℤ) - m) =
        -(q ^ (2 * (k : ℤ) - m) * (1 - q ^ ((m : ℤ) - 2 * k))) := by
      have he : 2 * (k : ℤ) - m = -((m : ℤ) - 2 * k) := by ring
      rw [he, one_sub_q_neg]
    have hneg2 : 1 - q ^ (2 * (k : ℤ) - m + 1) =
        -(q ^ (2 * (k : ℤ) - m + 1) * (1 - q ^ ((m : ℤ) - 2 * k - 1))) := by
      have he : 2 * (k : ℤ) - m + 1 = -((m : ℤ) - 2 * k - 1) := by ring
      rw [he, one_sub_q_neg]
    have hneg3 : 1 - q ^ ((i : ℤ) + ((k + 1 : ℕ) : ℤ) - m) =
        -(q ^ ((i : ℤ) + ((k + 1 : ℕ) : ℤ) - m) * (1 - q ^ ((m : ℤ) - 1 - i - k))) := by
      have he : (i : ℤ) + ((k + 1 : ℕ) : ℤ) - m = -((m : ℤ) - 1 - i - k) := by push_cast; ring
      rw [he, one_sub_q_neg]
    -- Combine hA and hB without dividing by (1 - q^(2k - m)) or (1 - q^(2k - m + 1))!
    have hqstep : q ^ (expT i m (k + 1)) * q ^ (2 * (m : ℤ) - 4 * k - 1) *
        q ^ ((i : ℤ) + ((k + 1 : ℕ) : ℤ) - m) = q ^ (expT i m k) * q ^ (k : ℤ) := by
      rw [← zpow_add₀ q_ne_zero, ← zpow_add₀ q_ne_zero, ← zpow_add₀ q_ne_zero]
      congr 1
      rw [expT_step]
      push_cast; ring
    have hqinv : q ^ (2 * (m : ℤ) - 4 * k - 1) *
        (q ^ (2 * (k : ℤ) - m + 1) * q ^ (2 * (k : ℤ) - m)) = 1 := by
      rw [← zpow_add₀ q_ne_zero, ← zpow_add₀ q_ne_zero]
      have : 2 * (m : ℤ) - 4 * k - 1 + (2 * (k : ℤ) - m + 1 + (2 * (k : ℤ) - m)) = 0 := by ring
      rw [this, zpow_zero]
    -- Product identity for the two q-binomials:
    have hprod :
        (1 - q ^ ((k : ℤ) + 1)) * (1 - q ^ ((m : ℤ) - k)) *
          qbin ((m : ℤ) - ((k + 1 : ℕ) : ℤ)) ((k + 1 : ℕ) : ℤ) *
          qbin ((i : ℤ) + ((k + 1 : ℕ) : ℤ) - m) ((i : ℤ) - ((k + 1 : ℕ) : ℤ) + 1) =
        -(q ^ (2 * (m : ℤ) - 4 * k - 1) * q ^ ((i : ℤ) + ((k + 1 : ℕ) : ℤ) - m)) *
          (1 - q ^ ((i : ℤ) - k + 1)) * (1 - q ^ ((m : ℤ) - 1 - i - k)) *
          qbin ((i : ℤ) + k - m) ((i : ℤ) - k + 1) * qbin ((m : ℤ) - k) (k : ℤ) := by
      rw [← hk1]
      have hA' : (1 - q ^ ((i : ℤ) - k + 1)) *
          (-(q ^ ((i : ℤ) + ((k + 1 : ℕ) : ℤ) - m) * (1 - q ^ ((m : ℤ) - 1 - i - k)))) *
          qbin ((i : ℤ) + k - m) ((i : ℤ) - k + 1) =
          (q ^ (2 * (k : ℤ) - m + 1) * q ^ (2 * (k : ℤ) - m)) *
            ((1 - q ^ ((m : ℤ) - 2 * k - 1)) * (1 - q ^ ((m : ℤ) - 2 * k))) *
            qbin ((i : ℤ) + ((k + 1 : ℕ) : ℤ) - m) ((i : ℤ) - ((k + 1 : ℕ) : ℤ) + 1) := by
        rw [← hneg3]; rw [hA, hneg1, hneg2]; ring
      calc
        (1 - q ^ ((k : ℤ) + 1)) * (1 - q ^ ((m : ℤ) - k)) *
            qbin ((m : ℤ) - ((k + 1 : ℕ) : ℤ)) ((k : ℤ) + 1) *
            qbin ((i : ℤ) + ((k + 1 : ℕ) : ℤ) - m) ((i : ℤ) - ((k + 1 : ℕ) : ℤ) + 1)
          = (1 - q ^ ((m : ℤ) - 2 * k)) * (1 - q ^ ((m : ℤ) - 2 * k - 1)) *
              qbin ((m : ℤ) - k) (k : ℤ) *
              qbin ((i : ℤ) + ((k + 1 : ℕ) : ℤ) - m) ((i : ℤ) - ((k + 1 : ℕ) : ℤ) + 1) := by
              rw [hB]
        _ = q ^ (2 * (m : ℤ) - 4 * k - 1) *
              ((q ^ (2 * (k : ℤ) - m + 1) * q ^ (2 * (k : ℤ) - m)) *
                ((1 - q ^ ((m : ℤ) - 2 * k - 1)) * (1 - q ^ ((m : ℤ) - 2 * k))) *
                qbin ((i : ℤ) + ((k + 1 : ℕ) : ℤ) - m) ((i : ℤ) - ((k + 1 : ℕ) : ℤ) + 1)) *
              qbin ((m : ℤ) - k) (k : ℤ) := by
              linear_combination
                (1 - q ^ ((m : ℤ) - 2 * k)) * (1 - q ^ ((m : ℤ) - 2 * k - 1)) *
                  qbin ((m : ℤ) - k) (k : ℤ) *
                  qbin ((i : ℤ) + ((k + 1 : ℕ) : ℤ) - m) ((i : ℤ) - ((k + 1 : ℕ) : ℤ) + 1) *
                  (-hqinv)
        _ = q ^ (2 * (m : ℤ) - 4 * k - 1) *
              ((1 - q ^ ((i : ℤ) - k + 1)) *
                (-(q ^ ((i : ℤ) + ((k + 1 : ℕ) : ℤ) - m) * (1 - q ^ ((m : ℤ) - 1 - i - k)))) *
                qbin ((i : ℤ) + k - m) ((i : ℤ) - k + 1)) *
              qbin ((m : ℤ) - k) (k : ℤ) := by
              rw [← hA']
        _ = -(q ^ (2 * (m : ℤ) - 4 * k - 1) * q ^ ((i : ℤ) + ((k + 1 : ℕ) : ℤ) - m)) *
              (1 - q ^ ((i : ℤ) - k + 1)) * (1 - q ^ ((m : ℤ) - 1 - i - k)) *
              qbin ((i : ℤ) + k - m) ((i : ℤ) - k + 1) * qbin ((m : ℤ) - k) (k : ℤ) := by
              ring
    -- Now unfold H and term and finish by field_simp + linear_combination!
    have hmain :
        -((1 - q ^ ((k + 1 : ℕ) : ℤ)) * (1 - q ^ (m : ℤ)) * q ^ (expT i m (k + 1)) *
            qbin ((i : ℤ) + ((k + 1 : ℕ) : ℤ) - m) ((i : ℤ) - ((k + 1 : ℕ) : ℤ) + 1) *
            qbin ((m : ℤ) - ((k + 1 : ℕ) : ℤ)) ((k + 1 : ℕ) : ℤ)) * (1 - q ^ ((m : ℤ) - k)) =
        q ^ (k : ℤ) * (1 - q ^ ((i : ℤ) - k + 1)) * (1 - q ^ ((m : ℤ) - 1 - i - k)) *
            q ^ (expT i m k) * qbin ((i : ℤ) + k - m) ((i : ℤ) - k + 1) *
            (1 - q ^ (m : ℤ)) * qbin ((m : ℤ) - k) (k : ℤ) := by
      calc
        -((1 - q ^ ((k + 1 : ℕ) : ℤ)) * (1 - q ^ (m : ℤ)) * q ^ (expT i m (k + 1)) *
            qbin ((i : ℤ) + ((k + 1 : ℕ) : ℤ) - m) ((i : ℤ) - ((k + 1 : ℕ) : ℤ) + 1) *
            qbin ((m : ℤ) - ((k + 1 : ℕ) : ℤ)) ((k + 1 : ℕ) : ℤ)) * (1 - q ^ ((m : ℤ) - k))
          = -((1 - q ^ (m : ℤ)) * q ^ (expT i m (k + 1)) *
              ((1 - q ^ ((k : ℤ) + 1)) * (1 - q ^ ((m : ℤ) - k)) *
                qbin ((m : ℤ) - ((k + 1 : ℕ) : ℤ)) ((k + 1 : ℕ) : ℤ) *
                qbin ((i : ℤ) + ((k + 1 : ℕ) : ℤ) - m) ((i : ℤ) - ((k + 1 : ℕ) : ℤ) + 1))) := by
              rw [hk1]; ring
        _ = -((1 - q ^ (m : ℤ)) * q ^ (expT i m (k + 1)) *
              (-(q ^ (2 * (m : ℤ) - 4 * k - 1) * q ^ ((i : ℤ) + ((k + 1 : ℕ) : ℤ) - m)) *
                (1 - q ^ ((i : ℤ) - k + 1)) * (1 - q ^ ((m : ℤ) - 1 - i - k)) *
                qbin ((i : ℤ) + k - m) ((i : ℤ) - k + 1) * qbin ((m : ℤ) - k) (k : ℤ))) := by
              rw [hprod]
        _ = (q ^ (expT i m (k + 1)) * q ^ (2 * (m : ℤ) - 4 * k - 1) *
              q ^ ((i : ℤ) + ((k + 1 : ℕ) : ℤ) - m)) *
              (1 - q ^ (m : ℤ)) * (1 - q ^ ((i : ℤ) - k + 1)) *
              (1 - q ^ ((m : ℤ) - 1 - i - k)) *
              qbin ((i : ℤ) + k - m) ((i : ℤ) - k + 1) * qbin ((m : ℤ) - k) (k : ℤ) := by
              ring
        _ = (q ^ (expT i m k) * q ^ (k : ℤ)) *
              (1 - q ^ (m : ℤ)) * (1 - q ^ ((i : ℤ) - k + 1)) *
              (1 - q ^ ((m : ℤ) - 1 - i - k)) *
              qbin ((i : ℤ) + k - m) ((i : ℤ) - k + 1) * qbin ((m : ℤ) - k) (k : ℤ) := by
              rw [hqstep]
        _ = q ^ (k : ℤ) * (1 - q ^ ((i : ℤ) - k + 1)) * (1 - q ^ ((m : ℤ) - 1 - i - k)) *
              q ^ (expT i m k) * qbin ((i : ℤ) + k - m) ((i : ℤ) - k + 1) *
              (1 - q ^ (m : ℤ)) * qbin ((m : ℤ) - k) (k : ℤ) := by
              ring
    unfold H term qn
    have hmk_sub : 1 - q ^ ((m : ℤ) - k) ≠ 0 := one_sub_q_zpow_ne_zero (by omega)
    have hki_sub : (i : ℤ) + 1 - k = (i : ℤ) - k + 1 := by ring
    rw [hki_sub]
    field_simp [h1q, hmk_sub]
    linear_combination hmain
  · -- Case k = i + 1
    subst heq
    have hneg : (i : ℤ) - ((i + 1 + 1 : ℕ) : ℤ) + 1 < 0 := by omega
    have hq0 : qbin ((i : ℤ) + ((i + 1 + 1 : ℕ) : ℤ) - m) ((i : ℤ) - ((i + 1 + 1 : ℕ) : ℤ) + 1) = 0 := by
      unfold qbin; rw [if_pos hneg]
    have hzero : (i : ℤ) + 1 - ((i + 1 : ℕ) : ℤ) = 0 := by push_cast; ring
    unfold H
    rw [hq0, hzero, qn_zero]
    ring
  · -- Case i + 1 < k
    have hneg1 : (i : ℤ) - (k : ℤ) + 1 < 0 := by omega
    have hneg2 : (i : ℤ) - ((k + 1 : ℕ) : ℤ) + 1 < 0 := by omega
    have hq1 : qbin ((i : ℤ) + k - m) ((i : ℤ) - k + 1) = 0 := by
      unfold qbin; rw [if_pos hneg1]
    have hq2 : qbin ((i : ℤ) + ((k + 1 : ℕ) : ℤ) - m) ((i : ℤ) - ((k + 1 : ℕ) : ℤ) + 1) = 0 := by
      unfold qbin; rw [if_pos hneg2]
    unfold H term
    rw [hq1, hq2]
    ring

private lemma mulVec_entry_eq_sum_term (n m : ℕ) (i : Fin n) :
    (A n (-(m : ℤ))).mulVec (v n m) i = ∑ k ∈ Finset.range n, term i.1 m k := by
  simp only [Matrix.mulVec, dotProduct]
  have hfn : ∀ j : Fin n, A n (-(m : ℤ)) i j * v n m j = term i.1 m j.1 := by
    intro j
    unfold A v term expT expA expV
    rw [zpow_add₀ q_ne_zero]
    have hsub : (i.1 : ℤ) + (j.1 : ℤ) + -(m : ℤ) = (i.1 : ℤ) + (j.1 : ℤ) - (m : ℤ) := by ring
    rw [hsub]
    ring
  simp_rw [hfn]
  exact Fin.sum_univ_eq_sum_range (fun k => term i.1 m k) n

end OMA_mo_325563_proof

open OMA.S_mo_325563 OMA_mo_325563_proof in
theorem OMA.solution : type_of% @OMA.S_mo_325563.main := by
  intro n m hnm hmn
  ext i
  simp only [Pi.zero_apply]
  rw [mulVec_entry_eq_sum_term]
  have hfac1 : qn ((m : ℤ) - 1 - (i.1 : ℤ)) ≠ 0 := qn_ne_zero (by omega)
  have hfac2 : qn ((i.1 : ℤ) + 1) ≠ 0 := qn_ne_zero (by omega)
  have hprod_ne : qn ((m : ℤ) - 1 - (i.1 : ℤ)) * qn ((i.1 : ℤ) + 1) ≠ 0 :=
    mul_ne_zero hfac1 hfac2
  apply (mul_eq_zero.mp _).resolve_left hprod_ne
  rw [Finset.mul_sum]
  have hsum :
      ∑ k ∈ Finset.range n,
        qn ((m : ℤ) - 1 - (i.1 : ℤ)) * qn ((i.1 : ℤ) + 1) * term i.1 m k =
      ∑ k ∈ Finset.range n, (H i.1 m (k + 1) - H i.1 m k) := by
    refine Finset.sum_congr rfl ?_
    intro k hk
    have hkn : k < n := Finset.mem_range.mp hk
    exact (telescope_step i.1 m k (by omega)).symm
  rw [hsum, Finset.sum_range_sub (H i.1 m) n]
  have hH0 : H i.1 m 0 = 0 := by
    unfold H
    simp [qn_zero]
  have hHn : H i.1 m n = 0 := by
    unfold H
    have hlt : m - n < n := by omega
    have hcast : ((m - n : ℕ) : ℤ) = (m : ℤ) - (n : ℤ) := by omega
    have hq0 : qbin ((m : ℤ) - (n : ℤ)) (n : ℤ) = 0 := by
      rw [← hcast]
      exact qbin_zero_of_lt (m - n) n hlt
    rw [hq0, mul_zero]
  rw [hH0, hHn, sub_zero]
