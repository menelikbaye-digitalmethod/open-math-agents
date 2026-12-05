import OMAStatements.S_oeis_a022493

-- Problem: A022493: Fishburn numbers (continued fraction generating function)
-- Upstream: formal-conjectures statements/oeis-a022493.lean:0 (declaration OMA.S_oeis_a022493.main)
-- Credit: @yongkang-yang

namespace OMA.Proof_oeis_a022493

open OMA.S_oeis_a022493
open PowerSeries BigOperators

-- ============================================================================
-- Part 1: Continued fraction cfQ 0 m equals Zagier's finite sum
-- ============================================================================

private noncomputable def uQ : PowerSeries ℚ := 1 - PowerSeries.X

private noncomputable def zagierTerm (j : ℕ) : PowerSeries ℚ :=
  ∏ i ∈ Finset.Icc 1 j, (1 - uQ ^ i)

private lemma zagierTerm_zero : zagierTerm 0 = 1 := by
  simp [zagierTerm]

private lemma zagierTerm_succ (j : ℕ) :
    zagierTerm (j + 1) = zagierTerm j * (1 - uQ ^ (j + 1)) := by
  unfold zagierTerm
  have h : Finset.Icc 1 (j + 1) = insert (j + 1) (Finset.Icc 1 j) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnot : j + 1 ∉ Finset.Icc 1 j := by simp
  rw [h, Finset.prod_insert hnot, mul_comm]

private lemma constantCoeff_uQ : PowerSeries.constantCoeff uQ = 1 := by
  simp [uQ]

private lemma constantCoeff_one_sub_uQ_pow (r : ℕ) :
    PowerSeries.constantCoeff (1 - uQ ^ r) = 0 := by
  simp [constantCoeff_uQ]

private lemma cfQ_const_and_step :
    ∀ m k : ℕ,
      PowerSeries.constantCoeff (cfQ k m) = 1 ∧
      cfQ k (m + 1) =
        1 + (1 - uQ ^ (2 * k + 1)) +
          (1 - uQ ^ (2 * k + 1)) * (1 - uQ ^ (2 * k + 2)) * cfQ (k + 1) m := by
  have hstep : ∀ k m : ℕ, PowerSeries.constantCoeff (cfQ (k + 1) m) = 1 →
      cfQ k (m + 1) =
        1 + (1 - uQ ^ (2 * k + 1)) +
          (1 - uQ ^ (2 * k + 1)) * (1 - uQ ^ (2 * k + 2)) * cfQ (k + 1) m := by
    intro k m hQ1
    set Q : PowerSeries ℚ := cfQ (k + 1) m
    set a : PowerSeries ℚ := 1 - uQ ^ (2 * k + 1)
    set b : PowerSeries ℚ := 1 - uQ ^ (2 * k + 2)
    have hQunit : IsUnit Q := PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [hQ1]; exact isUnit_one)
    have hQinv : Q * Ring.inverse Q = 1 := Ring.mul_inverse_cancel Q hQunit
    have hQinv_const : PowerSeries.constantCoeff (Ring.inverse Q) = 1 := by
      have := congrArg PowerSeries.constantCoeff hQinv
      rw [map_mul, map_one, hQ1, one_mul] at this
      exact this
    set D : PowerSeries ℚ := b + Ring.inverse Q
    have hDconst : PowerSeries.constantCoeff D = 1 := by
      simp [D, b, constantCoeff_one_sub_uQ_pow, hQinv_const]
    have hDunit : IsUnit D := PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [hDconst]; exact isUnit_one)
    have hDinv : D * Ring.inverse D = 1 := Ring.mul_inverse_cancel D hDunit
    have hDQ : D * Q = 1 + b * Q := by
      dsimp [D]
      rw [add_mul, mul_comm (Ring.inverse Q) Q, hQinv]
      ring
    have hmul : (1 - b * Ring.inverse D) * (1 + b * Q) = 1 := by
      rw [← hDQ]
      calc
        (1 - b * Ring.inverse D) * (D * Q)
            = (D - b * (D * Ring.inverse D)) * Q := by ring
        _ = (D - b) * Q := by rw [hDinv, mul_one]
        _ = Ring.inverse Q * Q := by dsimp [D]; ring
        _ = 1 := by rw [mul_comm, hQinv]
    have hinv_eq : Ring.inverse (1 - b * Ring.inverse D) = 1 + b * Q := by
      have hu : IsUnit (1 - b * Ring.inverse D) :=
        isUnit_iff_exists_inv.mpr ⟨1 + b * Q, hmul⟩
      calc
        Ring.inverse (1 - b * Ring.inverse D)
            = Ring.inverse (1 - b * Ring.inverse D) * ((1 - b * Ring.inverse D) * (1 + b * Q)) := by
                rw [hmul, mul_one]
        _ = (Ring.inverse (1 - b * Ring.inverse D) * (1 - b * Ring.inverse D)) * (1 + b * Q) := by
              ring
        _ = 1 + b * Q := by rw [Ring.inverse_mul_cancel _ hu, one_mul]
    change 1 + a * Ring.inverse (1 - b * Ring.inverse D) = 1 + a + a * b * Q
    rw [hinv_eq]
    ring
  intro m
  induction m with
  | zero =>
    intro k
    refine ⟨by simp [cfQ], ?_⟩
    exact hstep k 0 (by simp [cfQ])
  | succ m ih =>
    intro k
    have hprev := (ih (k + 1)).1
    have heq := hstep k m hprev
    have hconst : PowerSeries.constantCoeff (cfQ k (m + 1)) = 1 := by
      rw [heq]
      simp [constantCoeff_one_sub_uQ_pow]
    exact ⟨hconst, hstep k (m + 1) (by
      have := (ih (k + 2)).1
      rw [hstep (k + 1) m this]
      simp [constantCoeff_one_sub_uQ_pow])⟩

private lemma zagierTerm_mul_cfQ :
    ∀ m k : ℕ,
      zagierTerm (2 * k) * cfQ k m =
        ∑ j ∈ Finset.Icc (2 * k) (2 * k + 2 * m), zagierTerm j
  | 0, k => by simp [cfQ]
  | m + 1, k => by
    rw [(cfQ_const_and_step m k).2]
    have h1 : zagierTerm (2 * k) * (1 - uQ ^ (2 * k + 1)) = zagierTerm (2 * k + 1) :=
      (zagierTerm_succ (2 * k)).symm
    have h2 : zagierTerm (2 * k) * ((1 - uQ ^ (2 * k + 1)) * (1 - uQ ^ (2 * k + 2))) =
        zagierTerm (2 * k + 2) := by
      rw [← mul_assoc, h1, zagierTerm_succ (2 * k + 1)]
    calc
      zagierTerm (2 * k) * (1 + (1 - uQ ^ (2 * k + 1)) +
          (1 - uQ ^ (2 * k + 1)) * (1 - uQ ^ (2 * k + 2)) * cfQ (k + 1) m)
          = zagierTerm (2 * k) + zagierTerm (2 * k + 1) +
            zagierTerm (2 * (k + 1)) * cfQ (k + 1) m := by
              rw [show 2 * (k + 1) = 2 * k + 2 by omega, ← h2, ← h1]
              ring
      _ = zagierTerm (2 * k) + zagierTerm (2 * k + 1) +
            ∑ j ∈ Finset.Icc (2 * k + 2) (2 * k + 2 * (m + 1)), zagierTerm j := by
              rw [zagierTerm_mul_cfQ m (k + 1),
                show 2 * (k + 1) = 2 * k + 2 by omega,
                show 2 * k + 2 + 2 * m = 2 * k + 2 * (m + 1) by omega]
      _ = ∑ j ∈ Finset.Icc (2 * k) (2 * k + 2 * (m + 1)), zagierTerm j := by
              have hs1 : Finset.Icc (2 * k) (2 * k + 2 * (m + 1)) =
                  insert (2 * k) (Finset.Icc (2 * k + 1) (2 * k + 2 * (m + 1))) := by
                ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
              have hs2 : Finset.Icc (2 * k + 1) (2 * k + 2 * (m + 1)) =
                  insert (2 * k + 1) (Finset.Icc (2 * k + 2) (2 * k + 2 * (m + 1))) := by
                ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
              rw [hs1, Finset.sum_insert (by simp), hs2, Finset.sum_insert (by simp)]
              ring

private lemma X_dvd_one_sub_uQ_pow (r : ℕ) :
    (PowerSeries.X : PowerSeries ℚ) ∣ 1 - uQ ^ r := by
  rw [PowerSeries.X_dvd_iff, constantCoeff_one_sub_uQ_pow]

private lemma X_pow_dvd_zagierTerm (j : ℕ) :
    (PowerSeries.X : PowerSeries ℚ) ^ j ∣ zagierTerm j := by
  induction j with
  | zero => simp [zagierTerm_zero]
  | succ k ih =>
    rw [zagierTerm_succ, pow_succ]
    exact mul_dvd_mul ih (X_dvd_one_sub_uQ_pow (k + 1))

private lemma coeff_zagierTerm_eq_zero_of_lt {n j : ℕ} (h : n < j) :
    PowerSeries.coeff n (zagierTerm j) = 0 := by
  rcases X_pow_dvd_zagierTerm j with ⟨Q, hQ⟩
  rw [hQ, mul_comm, PowerSeries.coeff_mul_X_pow', if_neg (by omega)]

private lemma coeff_cfQ_eq_zagier {n m : ℕ} (hm : n ≤ 2 * m) :
    PowerSeries.coeff n (cfQ 0 m) =
      PowerSeries.coeff n (∑ j ∈ Finset.range (n + 1), zagierTerm j) := by
  have h0 := zagierTerm_mul_cfQ m 0
  simp only [Nat.mul_zero, zero_add, zagierTerm_zero, one_mul] at h0
  rw [h0, map_sum, map_sum]
  have hIcc : Finset.Icc 0 (2 * m) = Finset.range (2 * m + 1) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_range]; omega
  rw [hIcc]
  have hsub : Finset.range (n + 1) ⊆ Finset.range (2 * m + 1) :=
    Finset.range_mono (by omega)
  rw [← Finset.sum_subset hsub]
  intro j _ hj
  rw [Finset.mem_range] at hj
  exact coeff_zagierTerm_eq_zero_of_lt (by omega)

-- ============================================================================
-- Part 2: Recurrence numFM matches Zagier's series via bivariate telescoping
-- ============================================================================

private def numFM : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | 1, k, r => if k = 1 ∧ r = 0 then 1 else 0
  | n + 2, k, r =>
      if r < k then
        (∑ r' ∈ Finset.Ico r k, numFM (n + 1) k r') +
        (∑ r' ∈ Finset.range r, numFM (n + 1) (k - 1) r')
      else 0

private lemma numFM_eq_zero_of_gt_n : ∀ n k r : ℕ, n < k → numFM n k r = 0
  | 0, k, r, _ => rfl
  | 1, k, r, h => by
    unfold numFM
    split_ifs with hc
    · omega
    · rfl
  | n + 2, k, r, h => by
    unfold numFM
    split_ifs with hrk
    · have h1 : ∑ r' ∈ Finset.Ico r k, numFM (n + 1) k r' = 0 :=
        Finset.sum_eq_zero fun r' _ => numFM_eq_zero_of_gt_n (n + 1) k r' (by omega)
      have h2 : ∑ r' ∈ Finset.range r, numFM (n + 1) (k - 1) r' = 0 :=
        Finset.sum_eq_zero fun r' _ => numFM_eq_zero_of_gt_n (n + 1) (k - 1) r' (by omega)
      rw [h1, h2, add_zero]
    · rfl

private abbrev SPoly := PowerSeries (Polynomial ℚ)

private noncomputable abbrev tS : SPoly := PowerSeries.X
private noncomputable abbrev uS : SPoly := PowerSeries.C Polynomial.X
private noncomputable def qS : SPoly := 1 - tS

private noncomputable def D (j : ℕ) (a : SPoly) : SPoly :=
  qS ^ j + (1 - qS ^ j) * a

private lemma constantCoeff_qS : PowerSeries.constantCoeff qS = 1 := by
  simp [qS, tS]

private lemma constantCoeff_D (j : ℕ) (a : SPoly) :
    PowerSeries.constantCoeff (D j a) = 1 := by
  simp [D, constantCoeff_qS]

private lemma isUnit_D (j : ℕ) (a : SPoly) : IsUnit (D j a) :=
  PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [constantCoeff_D]; exact isUnit_one)

private noncomputable def invD (j : ℕ) (a : SPoly) : SPoly :=
  Ring.inverse (D j a)

private lemma D_mul_invD (j : ℕ) (a : SPoly) : D j a * invD j a = 1 :=
  Ring.mul_inverse_cancel (D j a) (isUnit_D j a)

private lemma invD_mul_D (j : ℕ) (a : SPoly) : invD j a * D j a = 1 :=
  Ring.inverse_mul_cancel (D j a) (isUnit_D j a)

private noncomputable abbrev vS : SPoly := invD 1 uS
private noncomputable def uShift : SPoly := uS * vS

private lemma D_one_eq (a : SPoly) : D 1 a = 1 - tS * (1 - a) := by
  simp only [D, pow_one, qS]
  ring

private lemma D_shift (j : ℕ) : D j uShift = D (j + 1) uS * vS := by
  have hmul : D j uShift * D 1 uS = D (j + 1) uS := by
    unfold D uShift vS
    calc
      (qS ^ j + (1 - qS ^ j) * (uS * invD 1 uS)) * D 1 uS
          = qS ^ j * D 1 uS + (1 - qS ^ j) * uS * (invD 1 uS * D 1 uS) := by ring
      _ = qS ^ j * (qS + (1 - qS) * uS) + (1 - qS ^ j) * uS * 1 := by
            rw [invD_mul_D]; unfold D; rw [pow_one]
      _ = qS ^ (j + 1) + (1 - qS ^ (j + 1)) * uS := by rw [pow_succ]; ring
  calc
    D j uShift = D j uShift * (D 1 uS * vS) := by rw [D_mul_invD, mul_one]
    _ = (D j uShift * D 1 uS) * vS := by ring
    _ = D (j + 1) uS * vS := by rw [hmul]

private lemma invD_shift (j : ℕ) : invD j uShift = invD (j + 1) uS * D 1 uS := by
  have h1 : D j uShift * (invD (j + 1) uS * D 1 uS) = 1 := by
    rw [D_shift]
    calc
      D (j + 1) uS * vS * (invD (j + 1) uS * D 1 uS)
          = (D (j + 1) uS * invD (j + 1) uS) * (vS * D 1 uS) := by ring
      _ = 1 := by rw [D_mul_invD, invD_mul_D, mul_one]
  calc
    invD j uShift = invD j uShift * (D j uShift * (invD (j + 1) uS * D 1 uS)) := by
        rw [h1, mul_one]
    _ = (invD j uShift * D j uShift) * (invD (j + 1) uS * D 1 uS) := by ring
    _ = invD (j + 1) uS * D 1 uS := by rw [invD_mul_D, one_mul]

private noncomputable def Tterm (m : ℕ) (a : SPoly) : SPoly :=
  a ^ m * (∏ j ∈ Finset.Icc 1 m, (1 - qS ^ j)) * (∏ j ∈ Finset.Icc 1 (m + 1), invD j a)

private lemma Tterm_zero (a : SPoly) : Tterm 0 a = invD 1 a := by
  simp [Tterm]

private lemma Tterm_succ (m : ℕ) (a : SPoly) :
    Tterm (m + 1) a = Tterm m a * a * (1 - qS ^ (m + 1)) * invD (m + 2) a := by
  unfold Tterm
  have h1 : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have h2 : Finset.Icc 1 (m + 2) = insert (m + 2) (Finset.Icc 1 (m + 1)) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  conv_lhs => rw [show m + 1 + 1 = m + 2 by omega, h1, Finset.prod_insert (by simp), h2, Finset.prod_insert (by simp), pow_succ]
  ring

private lemma Tterm_shift (m : ℕ) :
    uS * Tterm m uShift =
      D 1 uS ^ 2 * uS ^ (m + 1) * (∏ j ∈ Finset.Icc 1 m, (1 - qS ^ j)) *
        (∏ j ∈ Finset.Icc 1 (m + 2), invD j uS) := by
  unfold Tterm
  have hprod :
      ∏ j ∈ Finset.Icc 1 (m + 1), invD j uShift =
        D 1 uS ^ (m + 1) * ∏ j ∈ Finset.Icc 2 (m + 2), invD j uS := by
    have hcongr :
        ∏ j ∈ Finset.Icc 1 (m + 1), invD j uShift =
          ∏ j ∈ Finset.Icc 1 (m + 1), (invD (j + 1) uS * D 1 uS) :=
      Finset.prod_congr rfl fun j _ => invD_shift j
    rw [hcongr, Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Icc]
    have hcard : m + 1 + 1 - 1 = m + 1 := by omega
    rw [hcard, mul_comm]
    refine congrArg (D 1 uS ^ (m + 1) * ·) ?_
    refine Finset.prod_bij (fun j _ => j + 1) ?_ ?_ ?_ ?_
    · intro j hj; rw [Finset.mem_Icc] at hj ⊢; omega
    · intro j₁ _ j₂ _ h; omega
    · intro j hj; rw [Finset.mem_Icc] at hj; exact ⟨j - 1, by rw [Finset.mem_Icc]; omega, by omega⟩
    · intro j _; rfl
  have hIcc : Finset.Icc 1 (m + 2) = insert 1 (Finset.Icc 2 (m + 2)) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hprod2 :
      ∏ j ∈ Finset.Icc 2 (m + 2), invD j uS =
        D 1 uS * ∏ j ∈ Finset.Icc 1 (m + 2), invD j uS := by
    rw [hIcc, Finset.prod_insert (by simp)]
    calc
      ∏ x ∈ Finset.Icc 2 (m + 2), invD x uS
          = (D 1 uS * invD 1 uS) * ∏ x ∈ Finset.Icc 2 (m + 2), invD x uS := by
              rw [D_mul_invD, one_mul]
      _ = D 1 uS * (invD 1 uS * ∏ x ∈ Finset.Icc 2 (m + 2), invD x uS) := by rw [mul_assoc]
  rw [hprod, hprod2]
  have hu : uShift ^ m = uS ^ m * vS ^ m := mul_pow uS vS m
  rw [hu]
  have hcancel : vS ^ m * D 1 uS ^ (m + 1) = D 1 uS := by
    rw [pow_succ, ← mul_assoc, ← mul_pow, invD_mul_D, one_pow, one_mul]
  calc
    uS * (uS ^ m * vS ^ m * (∏ j ∈ Finset.Icc 1 m, (1 - qS ^ j)) *
        (D 1 uS ^ (m + 1) * (D 1 uS * ∏ j ∈ Finset.Icc 1 (m + 2), invD j uS)))
        = (vS ^ m * D 1 uS ^ (m + 1)) * D 1 uS * (uS * uS ^ m) *
            (∏ j ∈ Finset.Icc 1 m, (1 - qS ^ j)) *
            (∏ j ∈ Finset.Icc 1 (m + 2), invD j uS) := by ring
    _ = D 1 uS ^ 2 * uS ^ (m + 1) * (∏ j ∈ Finset.Icc 1 m, (1 - qS ^ j)) *
          (∏ j ∈ Finset.Icc 1 (m + 2), invD j uS) := by
            rw [hcancel, pow_succ' uS m]; ring

private lemma A_telescope :
    ∀ M : ℕ,
      D 1 uS ^ 2 * (∑ m ∈ Finset.range (M + 1), Tterm m uS) =
        (1 - uS) * qS +
        uS * (∑ m ∈ Finset.range M, Tterm m uShift) +
        uS * D 1 uS * Tterm M uS
  | 0 => by
    rw [Finset.sum_range_one, Finset.range_zero, Finset.sum_empty, mul_zero, add_zero, Tterm_zero]
    have hD1 : D 1 uS = qS + (1 - qS) * uS := by unfold D; rw [pow_one]
    calc
      D 1 uS ^ 2 * invD 1 uS = D 1 uS * (D 1 uS * invD 1 uS) := by ring
      _ = D 1 uS := by rw [D_mul_invD, mul_one]
      _ = (1 - uS) * qS + uS := by rw [hD1]; ring
      _ = (1 - uS) * qS + uS * (D 1 uS * invD 1 uS) := by rw [D_mul_invD, mul_one]
      _ = (1 - uS) * qS + uS * D 1 uS * invD 1 uS := by ring
  | M + 1 => by
    rw [Finset.sum_range_succ _ (M + 1), mul_add, A_telescope M,
      Finset.sum_range_succ _ M, mul_add]
    have hstep :
        uS * D 1 uS * Tterm M uS + D 1 uS ^ 2 * Tterm (M + 1) uS - uS * Tterm M uShift =
          uS * D 1 uS * Tterm (M + 1) uS := by
      have hT1 : Tterm (M + 1) uS = Tterm M uS * uS * (1 - qS ^ (M + 1)) * invD (M + 2) uS :=
        Tterm_succ M uS
      have hTs : uS * Tterm M uShift =
          D 1 uS ^ 2 * Tterm M uS * uS * invD (M + 2) uS := by
        rw [Tterm_shift M]
        unfold Tterm
        have hIcc : Finset.Icc 1 (M + 2) = insert (M + 2) (Finset.Icc 1 (M + 1)) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.prod_insert (by simp), pow_succ uS M]
        ring
      have hD_id : D (M + 2) uS - D 1 uS * qS ^ (M + 1) = uS * (1 - qS ^ (M + 1)) := by
        unfold D
        rw [pow_one, pow_succ' qS (M + 1)]
        ring
      rw [hT1, hTs]
      have h1 : uS * D 1 uS * Tterm M uS =
          uS * D 1 uS * Tterm M uS * (D (M + 2) uS * invD (M + 2) uS) := by
        rw [D_mul_invD, mul_one]
      calc
        uS * D 1 uS * Tterm M uS + D 1 uS ^ 2 * (Tterm M uS * uS * (1 - qS ^ (M + 1)) * invD (M + 2) uS) -
            D 1 uS ^ 2 * Tterm M uS * uS * invD (M + 2) uS
            = uS * D 1 uS * Tterm M uS * invD (M + 2) uS *
                (D (M + 2) uS + D 1 uS * (1 - qS ^ (M + 1)) - D 1 uS) := by
                  conv_lhs => rw [h1]
                  ring
        _ = uS * D 1 uS * Tterm M uS * invD (M + 2) uS * (D (M + 2) uS - D 1 uS * qS ^ (M + 1)) := by
              ring
        _ = uS * D 1 uS * Tterm M uS * invD (M + 2) uS * (uS * (1 - qS ^ (M + 1))) := by
              rw [hD_id]
        _ = uS * D 1 uS * (Tterm M uS * uS * (1 - qS ^ (M + 1)) * invD (M + 2) uS) := by ring
    linear_combination hstep

private noncomputable def Fpoly (n : ℕ) (a b : SPoly) : SPoly :=
  ∑ k ∈ Finset.Icc 1 n, ∑ r ∈ Finset.range k,
    (numFM n k r : SPoly) * a ^ (k - 1) * b ^ r

private lemma Fpoly_one (a b : SPoly) : Fpoly 1 a b = 1 := by
  simp [Fpoly, numFM]

private lemma Fpoly_recur (n : ℕ) (hn : 1 ≤ n) (a b : SPoly) :
    (1 - b) * Fpoly (n + 1) a b =
      Fpoly n a 1 - b * (1 - a) * Fpoly n a b - a * b ^ 2 * Fpoly n (a * b) 1 := by
  -- Express (1 - b) * Fpoly (n + 1) a b using the recurrence for numFM (n + 1)
  have h1 : ∀ k r : ℕ, r < k →
      (numFM (n + 1) k r : SPoly) =
        (∑ r' ∈ Finset.Ico r k, (numFM n k r' : SPoly)) +
        (∑ r' ∈ Finset.range r, (numFM n (k - 1) r' : SPoly)) := by
    intro k r hrk
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hnat : numFM (m + 1 + 1) k r =
        (∑ r' ∈ Finset.Ico r k, numFM (m + 1) k r') +
        (∑ r' ∈ Finset.range r, numFM (m + 1) (k - 1) r') := by
      change (if r < k then _ else 0) = _
      exact if_pos hrk
    rw [hnat, Nat.cast_add, Nat.cast_sum, Nat.cast_sum]
  have hF :
      Fpoly (n + 1) a b =
        (∑ k ∈ Finset.Icc 1 n, ∑ r' ∈ Finset.range k,
            (numFM n k r' : SPoly) * a ^ (k - 1) * (∑ r ∈ Finset.range (r' + 1), b ^ r)) +
        (∑ k ∈ Finset.Icc 1 n, ∑ r' ∈ Finset.range k,
            (numFM n k r' : SPoly) * a ^ k * (∑ r ∈ Finset.Ico (r' + 1) (k + 1), b ^ r)) := by
    unfold Fpoly
    have hsplit :
        ∑ k ∈ Finset.Icc 1 (n + 1), ∑ r ∈ Finset.range k, (numFM (n + 1) k r : SPoly) * a ^ (k - 1) * b ^ r =
        (∑ k ∈ Finset.Icc 1 (n + 1), ∑ r ∈ Finset.range k,
            (∑ r' ∈ Finset.Ico r k, (numFM n k r' : SPoly)) * a ^ (k - 1) * b ^ r) +
        (∑ k ∈ Finset.Icc 1 (n + 1), ∑ r ∈ Finset.range k,
            (∑ r' ∈ Finset.range r, (numFM n (k - 1) r' : SPoly)) * a ^ (k - 1) * b ^ r) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r hr => ?_
      rw [h1 k r (Finset.mem_range.mp hr)]
      ring
    rw [hsplit]
    apply congrArg₂ (· + ·)
    · -- First sum: drop k = n + 1 (since numFM n (n + 1) r' = 0) and swap r, r'
      have hdrop :
          ∑ k ∈ Finset.Icc 1 (n + 1), ∑ r ∈ Finset.range k,
              (∑ r' ∈ Finset.Ico r k, (numFM n k r' : SPoly)) * a ^ (k - 1) * b ^ r =
          ∑ k ∈ Finset.Icc 1 n, ∑ r ∈ Finset.range k,
              (∑ r' ∈ Finset.Ico r k, (numFM n k r' : SPoly)) * a ^ (k - 1) * b ^ r := by
        have hI : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hI, Finset.sum_insert (by simp)]
        have hzero : ∑ r ∈ Finset.range (n + 1),
            (∑ r' ∈ Finset.Ico r (n + 1), (numFM n (n + 1) r' : SPoly)) * a ^ (n + 1 - 1) * b ^ r = 0 := by
          refine Finset.sum_eq_zero fun r _ => ?_
          have hz : ∑ r' ∈ Finset.Ico r (n + 1), (numFM n (n + 1) r' : SPoly) = 0 :=
            Finset.sum_eq_zero fun r' _ => by rw [numFM_eq_zero_of_gt_n n (n + 1) r' (by omega)]; simp
          rw [hz, zero_mul, zero_mul]
        rw [hzero, zero_add]
      rw [hdrop]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hswap :
          ∑ r ∈ Finset.range k, (∑ r' ∈ Finset.Ico r k, (numFM n k r' : SPoly)) * a ^ (k - 1) * b ^ r =
          ∑ r ∈ Finset.range k, ∑ r' ∈ Finset.range k,
            if r ≤ r' then (numFM n k r' : SPoly) * a ^ (k - 1) * b ^ r else 0 := by
        refine Finset.sum_congr rfl fun r hr => ?_
        rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext r'; simp only [Finset.mem_Ico, Finset.mem_filter, Finset.mem_range]; omega
      rw [hswap, Finset.sum_comm]
      refine Finset.sum_congr rfl fun r' hr' => ?_
      rw [Finset.mul_sum, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext r; simp only [Finset.mem_filter, Finset.mem_range]
      have := Finset.mem_range.mp hr'; omega
    · -- Second sum: drop k = 1 (since r < 1 -> r = 0 -> range 0 = empty), reindex k -> k + 1, swap r, r'
      have hdrop :
          ∑ k ∈ Finset.Icc 1 (n + 1), ∑ r ∈ Finset.range k,
              (∑ r' ∈ Finset.range r, (numFM n (k - 1) r' : SPoly)) * a ^ (k - 1) * b ^ r =
          ∑ k ∈ Finset.Icc 1 n, ∑ r ∈ Finset.range (k + 1),
              (∑ r' ∈ Finset.range r, (numFM n k r' : SPoly)) * a ^ k * b ^ r := by
        have hI : Finset.Icc 1 (n + 1) = insert 1 (Finset.Icc 2 (n + 1)) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hI, Finset.sum_insert (by simp)]
        simp only [Finset.sum_range_one, Finset.range_zero, Finset.sum_empty, zero_mul, zero_add]
        refine Finset.sum_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
        · intro k hk; rw [Finset.mem_Icc] at hk ⊢; omega
        · intro k₁ hk₁ k₂ hk₂ h; rw [Finset.mem_Icc] at hk₁ hk₂; omega
        · intro k hk; rw [Finset.mem_Icc] at hk; exact ⟨k + 1, by rw [Finset.mem_Icc]; omega, by omega⟩
        · intro k hk
          rw [Finset.mem_Icc] at hk
          have hk1 : k - 1 + 1 = k := by omega
          rw [hk1]
      rw [hdrop]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hswap :
          ∑ r ∈ Finset.range (k + 1), (∑ r' ∈ Finset.range r, (numFM n k r' : SPoly)) * a ^ k * b ^ r =
          ∑ r ∈ Finset.range (k + 1), ∑ r' ∈ Finset.range k,
            if r' < r then (numFM n k r' : SPoly) * a ^ k * b ^ r else 0 := by
        refine Finset.sum_congr rfl fun r hr => ?_
        rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext r'; simp only [Finset.mem_filter, Finset.mem_range]
        have := Finset.mem_range.mp hr; omega
      rw [hswap, Finset.sum_comm]
      refine Finset.sum_congr rfl fun r' hr' => ?_
      rw [Finset.mul_sum, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext r; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
      have := Finset.mem_range.mp hr'; omega
  rw [hF, mul_add]
  have hgeom1 : ∀ r' : ℕ, (1 - b) * ∑ r ∈ Finset.range (r' + 1), b ^ r = 1 - b ^ (r' + 1) := by
    intro r'
    have := mul_geom_sum b (r' + 1)
    linear_combination -this
  have hgeom2 : ∀ r' k : ℕ, r' < k →
      (1 - b) * ∑ r ∈ Finset.Ico (r' + 1) (k + 1), b ^ r = b ^ (r' + 1) - b ^ (k + 1) := by
    intro r' k hr'
    have hsplit : (∑ r ∈ Finset.range (r' + 1), b ^ r) + (∑ r ∈ Finset.Ico (r' + 1) (k + 1), b ^ r) =
        ∑ r ∈ Finset.range (k + 1), b ^ r := by
      rw [← Finset.sum_union]
      · congr 1; ext x; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
      · rw [Finset.disjoint_left]; intro x hx1 hx2
        rw [Finset.mem_range] at hx1; rw [Finset.mem_Ico] at hx2; omega
    have h1 := hgeom1 r'
    have h2 := hgeom1 k
    linear_combination h2 - h1 + (1 - b) * hsplit
  have hpart1 :
      (1 - b) * ∑ k ∈ Finset.Icc 1 n, ∑ r' ∈ Finset.range k,
          (numFM n k r' : SPoly) * a ^ (k - 1) * (∑ r ∈ Finset.range (r' + 1), b ^ r) =
      Fpoly n a 1 - b * Fpoly n a b := by
    rw [Finset.mul_sum]
    have heq :
        ∑ k ∈ Finset.Icc 1 n, (1 - b) * ∑ r' ∈ Finset.range k,
            (numFM n k r' : SPoly) * a ^ (k - 1) * (∑ r ∈ Finset.range (r' + 1), b ^ r) =
        ∑ k ∈ Finset.Icc 1 n, ∑ r' ∈ Finset.range k,
            ((numFM n k r' : SPoly) * a ^ (k - 1) * 1 ^ r' -
              b * ((numFM n k r' : SPoly) * a ^ (k - 1) * b ^ r')) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r' _ => ?_
      calc
        (1 - b) * ((numFM n k r' : SPoly) * a ^ (k - 1) * ∑ r ∈ Finset.range (r' + 1), b ^ r)
            = (numFM n k r' : SPoly) * a ^ (k - 1) * ((1 - b) * ∑ r ∈ Finset.range (r' + 1), b ^ r) := by ring
        _ = (numFM n k r' : SPoly) * a ^ (k - 1) * (1 - b ^ (r' + 1)) := by rw [hgeom1]
        _ = (numFM n k r' : SPoly) * a ^ (k - 1) * 1 ^ r' -
              b * ((numFM n k r' : SPoly) * a ^ (k - 1) * b ^ r') := by rw [one_pow, pow_succ]; ring
    rw [heq]
    unfold Fpoly
    simp only [Finset.sum_sub_distrib, Finset.mul_sum]
  have hpart2 :
      (1 - b) * ∑ k ∈ Finset.Icc 1 n, ∑ r' ∈ Finset.range k,
          (numFM n k r' : SPoly) * a ^ k * (∑ r ∈ Finset.Ico (r' + 1) (k + 1), b ^ r) =
      a * b * Fpoly n a b - a * b ^ 2 * Fpoly n (a * b) 1 := by
    rw [Finset.mul_sum]
    have heq :
        ∑ k ∈ Finset.Icc 1 n, (1 - b) * ∑ r' ∈ Finset.range k,
            (numFM n k r' : SPoly) * a ^ k * (∑ r ∈ Finset.Ico (r' + 1) (k + 1), b ^ r) =
        ∑ k ∈ Finset.Icc 1 n, ∑ r' ∈ Finset.range k,
            (a * b * ((numFM n k r' : SPoly) * a ^ (k - 1) * b ^ r') -
              a * b ^ 2 * ((numFM n k r' : SPoly) * (a * b) ^ (k - 1) * 1 ^ r')) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r' hr' => ?_
      calc
        (1 - b) * ((numFM n k r' : SPoly) * a ^ k * ∑ r ∈ Finset.Ico (r' + 1) (k + 1), b ^ r)
            = (numFM n k r' : SPoly) * a ^ k * ((1 - b) * ∑ r ∈ Finset.Ico (r' + 1) (k + 1), b ^ r) := by ring
        _ = (numFM n k r' : SPoly) * a ^ k * (b ^ (r' + 1) - b ^ (k + 1)) := by
              rw [hgeom2 r' k (Finset.mem_range.mp hr')]
        _ = a * b * ((numFM n k r' : SPoly) * a ^ (k - 1) * b ^ r') -
              a * b ^ 2 * ((numFM n k r' : SPoly) * (a * b) ^ (k - 1) * 1 ^ r') := by
              have hak : a ^ k = a * a ^ (k - 1) := by
                conv_lhs => rw [← Nat.sub_add_cancel hk1, pow_succ']
              have hbk : b ^ (k + 1) = b ^ 2 * b ^ (k - 1) := by
                have : k + 1 = 2 + (k - 1) := by omega
                rw [this, pow_add]
              rw [hak, hbk, mul_pow, one_pow, pow_succ]
              ring
    rw [heq]
    unfold Fpoly
    simp only [Finset.sum_sub_distrib, Finset.mul_sum]
  rw [hpart1, hpart2]
  ring

private noncomputable def Gtrunc (N : ℕ) (a : SPoly) : SPoly :=
  1 + ∑ n ∈ Finset.Icc 1 N, Fpoly n a 1 * tS ^ n

private lemma Gtrunc_func_eq_mod (N : ℕ) :
    ∀ n ≤ N,
      PowerSeries.coeff n (D 1 uS ^ 2 * Gtrunc N uS) =
        PowerSeries.coeff n ((1 - uS) * qS + uS * Gtrunc N uShift) := by
  -- Use Fpoly_recur with a = uS, b = vS
  have hker : (1 - vS) + tS * vS * (1 - uS) = 0 := by
    have h1 : D 1 uS = 1 - tS * (1 - uS) := D_one_eq uS
    have h2 : D 1 uS * vS = 1 := D_mul_invD 1 uS
    rw [h1] at h2
    linear_combination -h2
  -- Sum tS^(n+1) * (Fpoly_recur n uS vS) over n ∈ Icc 1 N
  have hsum_rec :
      (1 - vS) * (∑ n ∈ Finset.Icc 1 N, Fpoly (n + 1) uS vS * tS ^ (n + 1)) +
        tS * vS * (1 - uS) * (∑ n ∈ Finset.Icc 1 N, Fpoly n uS vS * tS ^ n) =
      tS * (∑ n ∈ Finset.Icc 1 N, Fpoly n uS 1 * tS ^ n) -
        tS * uS * vS ^ 2 * (∑ n ∈ Finset.Icc 1 N, Fpoly n uShift 1 * tS ^ n) := by
    simp only [Finset.mul_sum]
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hr := Fpoly_recur n (Finset.mem_Icc.mp hn).1 uS vS
    have hpow : tS ^ (n + 1) = tS * tS ^ n := pow_succ' tS n
    rw [hpow]
    change (1 - vS) * (Fpoly (n + 1) uS vS * (tS * tS ^ n)) +
      tS * vS * (1 - uS) * (Fpoly n uS vS * tS ^ n) =
      tS * (Fpoly n uS 1 * tS ^ n) - tS * uS * vS ^ 2 * (Fpoly n (uS * vS) 1 * tS ^ n)
    linear_combination (tS * tS ^ n) * hr
  -- Rewrite LHS using hker
  have hshift_sum :
      (∑ n ∈ Finset.Icc 1 N, Fpoly (n + 1) uS vS * tS ^ (n + 1)) =
        (∑ n ∈ Finset.Icc 1 N, Fpoly n uS vS * tS ^ n) + Fpoly (N + 1) uS vS * tS ^ (N + 1) - tS := by
    cases N with
    | zero => simp [Fpoly_one]
    | succ M =>
      have hL :
          ∑ n ∈ Finset.Icc 1 (M + 1), Fpoly (n + 1) uS vS * tS ^ (n + 1) =
            ∑ m ∈ Finset.Icc 2 (M + 2), Fpoly m uS vS * tS ^ m := by
        refine Finset.sum_bij (fun n _ => n + 1) ?_ ?_ ?_ ?_
        · intro n hn; rw [Finset.mem_Icc] at hn ⊢; omega
        · intro n₁ _ n₂ _ h; omega
        · intro m hm; rw [Finset.mem_Icc] at hm; exact ⟨m - 1, by rw [Finset.mem_Icc]; omega, by omega⟩
        · intro n _; rfl
      have hI1 : Finset.Icc 1 (M + 1) = insert 1 (Finset.Icc 2 (M + 1)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hI2 : Finset.Icc 2 (M + 2) = insert (M + 2) (Finset.Icc 2 (M + 1)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hL, hI2, Finset.sum_insert (by simp), hI1, Finset.sum_insert (by simp)]
      simp only [Fpoly_one, one_mul, pow_one]
      ring
  have hrel :
      tS * (Gtrunc N uS - vS - uS * vS ^ 2 * (Gtrunc N uShift - 1)) =
        (1 - vS) * Fpoly (N + 1) uS vS * tS ^ (N + 1) := by
    have hG1 : ∑ n ∈ Finset.Icc 1 N, Fpoly n uS 1 * tS ^ n = Gtrunc N uS - 1 := by
      unfold Gtrunc; ring
    have hG2 : ∑ n ∈ Finset.Icc 1 N, Fpoly n uShift 1 * tS ^ n = Gtrunc N uShift - 1 := by
      unfold Gtrunc; ring
    rw [hG1, hG2, hshift_sum] at hsum_rec
    linear_combination -hsum_rec + (∑ n ∈ Finset.Icc 1 N, Fpoly n uS vS * tS ^ n) * hker
  have hrel2 :
      Gtrunc N uS - vS - uS * vS ^ 2 * (Gtrunc N uShift - 1) =
        (1 - vS) * Fpoly (N + 1) uS vS * tS ^ N := by
    have hmul : tS * (Gtrunc N uS - vS - uS * vS ^ 2 * (Gtrunc N uShift - 1)) =
        tS * ((1 - vS) * Fpoly (N + 1) uS vS * tS ^ N) := by
      rw [hrel, pow_succ']
      ring
    exact mul_left_cancel₀ PowerSeries.X_ne_zero hmul
  have hrel3 :
      D 1 uS ^ 2 * Gtrunc N uS - ((1 - uS) * qS + uS * Gtrunc N uShift) =
        D 1 uS ^ 2 * ((1 - vS) * Fpoly (N + 1) uS vS) * tS ^ N := by
    have hD1 : D 1 uS = qS + (1 - qS) * uS := by unfold D; rw [pow_one]
    have hv1 : D 1 uS * vS = 1 := D_mul_invD 1 uS
    have hv2 : D 1 uS ^ 2 * vS ^ 2 = 1 := by
      calc D 1 uS ^ 2 * vS ^ 2 = (D 1 uS * vS) ^ 2 := by ring
      _ = 1 := by rw [hv1, one_pow]
    have hD1_sub : D 1 uS - uS = (1 - uS) * qS := by rw [hD1]; ring
    linear_combination D 1 uS ^ 2 * hrel2 + D 1 uS * hv1 + uS * (Gtrunc N uShift - 1) * hv2 + hD1_sub
  have hrel4 :
      D 1 uS ^ 2 * Gtrunc N uS - ((1 - uS) * qS + uS * Gtrunc N uShift) =
        (-(D 1 uS ^ 2 * vS * (1 - uS) * Fpoly (N + 1) uS vS)) * tS ^ (N + 1) := by
    have h1v : 1 - vS = -(vS * (1 - uS)) * tS := by linear_combination hker
    rw [hrel3, h1v, pow_succ]
    ring
  intro n hn
  have h0 : PowerSeries.coeff n (D 1 uS ^ 2 * Gtrunc N uS - ((1 - uS) * qS + uS * Gtrunc N uShift)) = 0 := by
    rw [hrel4, PowerSeries.coeff_mul_X_pow', if_neg (by omega)]
  rw [map_sub] at h0
  exact sub_eq_zero.mp h0

private lemma tS_pow_dvd_Tterm (m : ℕ) (a : SPoly) : tS ^ m ∣ Tterm m a := by
  unfold Tterm
  have h1 : tS ^ m ∣ ∏ j ∈ Finset.Icc 1 m, (1 - qS ^ j) := by
    induction m with
    | zero => simp
    | succ k ih =>
      have hI : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hI, Finset.prod_insert (by simp), pow_succ']
      have hd : tS ∣ 1 - qS ^ (k + 1) := by
        rw [tS, PowerSeries.X_dvd_iff]
        simp [constantCoeff_qS]
      exact mul_dvd_mul hd ih
  rcases h1 with ⟨R, hR⟩
  refine ⟨a ^ m * R * (∏ j ∈ Finset.Icc 1 (m + 1), invD j a), ?_⟩
  rw [hR]
  ring

private noncomputable def Atrunc (N : ℕ) (a : SPoly) : SPoly :=
  ∑ m ∈ Finset.range (N + 1), Tterm m a

private lemma Atrunc_func_eq_mod (N : ℕ) :
    ∀ n ≤ N,
      PowerSeries.coeff n (D 1 uS ^ 2 * Atrunc N uS) =
        PowerSeries.coeff n ((1 - uS) * qS + uS * Atrunc N uShift) := by
  intro n hn
  have htel := A_telescope (N + 1)
  have hsplit1 : Atrunc (N + 1) uS = Atrunc N uS + Tterm (N + 1) uS := by
    unfold Atrunc; rw [Finset.sum_range_succ]
  have htel' :
      D 1 uS ^ 2 * Atrunc N uS - ((1 - uS) * qS + uS * Atrunc N uShift) =
        uS * D 1 uS * Tterm (N + 1) uS - D 1 uS ^ 2 * Tterm (N + 1) uS := by
    change D 1 uS ^ 2 * (∑ m ∈ Finset.range (N + 1), Tterm m uS) -
        ((1 - uS) * qS + uS * (∑ m ∈ Finset.range (N + 1), Tterm m uShift)) = _
    have h1 : D 1 uS ^ 2 * (∑ m ∈ Finset.range (N + 2), Tterm m uS) =
        D 1 uS ^ 2 * (∑ m ∈ Finset.range (N + 1), Tterm m uS) + D 1 uS ^ 2 * Tterm (N + 1) uS := by
      rw [Finset.sum_range_succ, mul_add]
    linear_combination htel - h1
  rcases tS_pow_dvd_Tterm (N + 1) uS with ⟨R, hR⟩
  have h0 : PowerSeries.coeff n (D 1 uS ^ 2 * Atrunc N uS - ((1 - uS) * qS + uS * Atrunc N uShift)) = 0 := by
    rw [htel', hR]
    have hfac : uS * D 1 uS * (tS ^ (N + 1) * R) - D 1 uS ^ 2 * (tS ^ (N + 1) * R) =
        ((uS * D 1 uS - D 1 uS ^ 2) * R) * tS ^ (N + 1) := by ring
    rw [hfac, PowerSeries.coeff_mul_X_pow', if_neg (by omega)]
  rw [map_sub] at h0
  exact sub_eq_zero.mp h0

private lemma algebraMap_rat_SPoly (a : ℚ) :
    algebraMap ℚ SPoly a = PowerSeries.C (Polynomial.C a) :=
  RingHom.congr_fun (Subsingleton.elim (algebraMap ℚ SPoly) (PowerSeries.C.comp Polynomial.C)) a

-- Substitute Polynomial.X ↦ uShift into a polynomial p : Polynomial ℚ
private lemma coeff_aeval_uShift_eq (p : Polynomial ℚ) :
    PowerSeries.coeff 0 (Polynomial.aeval uShift p) = p := by
  have h0 : PowerSeries.coeff 0 uShift = Polynomial.X := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff]
    unfold uShift vS
    rw [map_mul]
    have h1 : PowerSeries.constantCoeff uS = Polynomial.X := by simp [uS]
    have h2 : PowerSeries.constantCoeff (invD 1 uS) = 1 := by
      have := congrArg PowerSeries.constantCoeff (D_mul_invD 1 uS)
      rw [map_mul, map_one, constantCoeff_D, one_mul] at this
      exact this
    rw [h1, h2, mul_one]
  rw [PowerSeries.coeff_zero_eq_constantCoeff]
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n a =>
    simp only [Polynomial.aeval_monomial, map_mul, map_pow, algebraMap_rat_SPoly]
    have hC : PowerSeries.constantCoeff (PowerSeries.C (Polynomial.C a)) = Polynomial.C a := by simp
    have hu : PowerSeries.constantCoeff uShift = Polynomial.X := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff]; exact h0
    rw [hC, hu, Polynomial.C_mul_X_pow_eq_monomial]

-- Express Gtrunc N uShift and Atrunc N uShift via their coefficient polynomials at uShift
private noncomputable def substUShift (N : ℕ) (F : SPoly) : SPoly :=
  ∑ i ∈ Finset.range (N + 1), Polynomial.aeval uShift (PowerSeries.coeff i F) * tS ^ i

private lemma coeff_substUShift_eq_of_eq {N n : ℕ} (hn : n ≤ N) {F₁ F₂ : SPoly}
    (heq : ∀ i < n, PowerSeries.coeff i F₁ = PowerSeries.coeff i F₂) :
    PowerSeries.coeff n (substUShift N F₁ - substUShift N F₂) =
      PowerSeries.coeff n F₁ - PowerSeries.coeff n F₂ := by
  unfold substUShift
  rw [← Finset.sum_sub_distrib, map_sum]
  have hmem : n ∈ Finset.range (N + 1) := by rw [Finset.mem_range]; omega
  rw [Finset.sum_eq_single n]
  · rw [← sub_mul, PowerSeries.coeff_mul_X_pow', if_pos (le_refl n), Nat.sub_self, map_sub,
      coeff_aeval_uShift_eq, coeff_aeval_uShift_eq]
  · intro i _ hne
    rw [← sub_mul, PowerSeries.coeff_mul_X_pow']
    split_ifs with hin
    · have hlt : i < n := lt_of_le_of_ne hin hne
      rw [heq i hlt, sub_self, map_zero]
    · rfl
  · intro hnot; exact (hnot hmem).elim

private lemma coeff_Gtrunc_uShift (N n : ℕ) (hn : n ≤ N) :
    PowerSeries.coeff n (Gtrunc N uShift) = PowerSeries.coeff n (substUShift N (Gtrunc N uS)) := by
  have hF : ∀ k : ℕ, PowerSeries.coeff k (Gtrunc N uS) =
      if k = 0 then 1
      else if k ≤ N then
        ∑ j ∈ Finset.Icc 1 k, ∑ r ∈ Finset.range j, (numFM k j r : ℚ) • Polynomial.X ^ (j - 1)
      else 0 := by
    intro k
    unfold Gtrunc
    rw [map_add, PowerSeries.coeff_one, map_sum]
    by_cases hk0 : k = 0
    · subst hk0
      rw [if_pos rfl, if_pos rfl]
      have hz : ∑ n ∈ Finset.Icc 1 N, PowerSeries.coeff 0 (Fpoly n uS 1 * tS ^ n) = 0 := by
        refine Finset.sum_eq_zero fun m hm => ?_
        rw [PowerSeries.coeff_mul_X_pow', if_neg (by have := (Finset.mem_Icc.mp hm).1; omega)]
      rw [hz, add_zero]
    · rw [if_neg hk0, if_neg hk0, zero_add]
      by_cases hkN : k ≤ N
      · rw [if_pos hkN]
        have hmem : k ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨by omega, hkN⟩
        rw [Finset.sum_eq_single k]
        · rw [PowerSeries.coeff_mul_X_pow', if_pos (le_refl k), Nat.sub_self]
          unfold Fpoly
          simp only [one_pow, mul_one, map_sum]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun r _ => ?_
          rw [PowerSeries.coeff_zero_eq_constantCoeff, map_mul, map_pow, map_natCast]
          have hu : PowerSeries.constantCoeff uS = Polynomial.X := by simp [uS]
          rw [hu, Polynomial.smul_eq_C_mul, Polynomial.C_eq_natCast]
        · intro m _ hne
          rw [PowerSeries.coeff_mul_X_pow']
          split_ifs with hmk
          · have hlt : 0 < k - m := by omega
            unfold Fpoly
            simp only [one_pow, mul_one, map_sum]
            refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun r _ => ?_
            have hC : (numFM m j r : SPoly) * uS ^ (j - 1) =
                PowerSeries.C ((numFM m j r : ℚ) • Polynomial.X ^ (j - 1)) := by
              unfold uS
              rw [← map_pow, ← map_natCast (PowerSeries.C (R := Polynomial ℚ)), ← map_mul,
                Polynomial.smul_eq_C_mul, Polynomial.C_eq_natCast]
            rw [hC, PowerSeries.coeff_C, if_neg (by omega)]
          · rfl
        · intro hnot; exact (hnot hmem).elim
      · rw [if_neg hkN]
        refine Finset.sum_eq_zero fun m hm => ?_
        have hmN := (Finset.mem_Icc.mp hm).2
        rw [PowerSeries.coeff_mul_X_pow', if_pos (by omega)]
        unfold Fpoly
        simp only [one_pow, mul_one, map_sum]
        refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun r _ => ?_
        have hC : (numFM m j r : SPoly) * uS ^ (j - 1) =
            PowerSeries.C ((numFM m j r : ℚ) • Polynomial.X ^ (j - 1)) := by
          unfold uS
          rw [← map_pow, ← map_natCast (PowerSeries.C (R := Polynomial ℚ)), ← map_mul,
            Polynomial.smul_eq_C_mul, Polynomial.C_eq_natCast]
        rw [hC, PowerSeries.coeff_C, if_neg (by omega)]
  have hsub : substUShift N (Gtrunc N uS) = Gtrunc N uShift := by
    have h0 : Polynomial.aeval uShift (PowerSeries.coeff 0 (Gtrunc N uS)) * tS ^ 0 = 1 := by
      rw [hF 0, if_pos rfl, map_one, pow_zero, mul_one]
    unfold substUShift
    rw [Finset.sum_range_succ', h0, add_comm]
    conv_rhs => unfold Gtrunc
    refine congrArg (1 + ·) ?_
    refine Finset.sum_bij (fun i _ => i + 1) ?_ ?_ ?_ ?_
    · intro i hi; rw [Finset.mem_range] at hi; rw [Finset.mem_Icc]; omega
    · intro i₁ _ i₂ _ h; omega
    · intro m hm; rw [Finset.mem_Icc] at hm; exact ⟨m - 1, by rw [Finset.mem_range]; omega, by omega⟩
    · intro i hi
      rw [Finset.mem_range] at hi
      rw [hF (i + 1), if_neg (Nat.succ_ne_zero i), if_pos (by omega)]
      congr 1
      unfold Fpoly
      simp only [one_pow, mul_one, map_sum, map_smul, map_pow, Polynomial.aeval_X]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun r _ => ?_
      rw [Algebra.smul_def, algebraMap_rat_SPoly]
      simp
  rw [hsub]

-- Similarly, for any a : SPoly with constantCoeff a = Polynomial.X, we only need
-- that Atrunc N uShift agrees with substUShift N (Atrunc N uS) up to degree N!
-- Even simpler: prove by induction on n ≤ N directly for a ring hom `evalShift : SPoly →+* SPoly`!
-- WAIT: Mathlib has `PowerSeries.subst` or we can define `substUShift` as a RingHom mod tS^(N+1)!
-- Let's check: does `substUShift N (P * Q) = substUShift N P * substUShift N Q` mod tS^(N+1)?
private lemma coeff_substUShift_add (N n : ℕ) (P Q : SPoly) :
    PowerSeries.coeff n (substUShift N (P + Q)) =
      PowerSeries.coeff n (substUShift N P + substUShift N Q) := by
  unfold substUShift
  simp only [map_add, add_mul, Finset.sum_add_distrib]

private lemma coeff_substUShift_mul (N n : ℕ) (hn : n ≤ N) (P Q : SPoly) :
    PowerSeries.coeff n (substUShift N (P * Q)) =
      PowerSeries.coeff n (substUShift N P * substUShift N Q) := by
  have hcoeff_subst : ∀ (F : SPoly) (k : ℕ), k ≤ N →
      PowerSeries.coeff k (substUShift N F) =
        ∑ i ∈ Finset.range (k + 1), PowerSeries.coeff (k - i) (Polynomial.aeval uShift (PowerSeries.coeff i F)) := by
    intro F k hk
    unfold substUShift
    rw [map_sum]
    have hsub : Finset.range (k + 1) ⊆ Finset.range (N + 1) := Finset.range_mono (by omega)
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_range] at hi
      rw [PowerSeries.coeff_mul_X_pow', if_pos (by omega)]
    · intro i _ hi
      rw [Finset.mem_range] at hi
      rw [PowerSeries.coeff_mul_X_pow', if_neg (by omega)]
  rw [hcoeff_subst (P * Q) n hn]
  -- Expand LHS using coeff_mul and map_sum, map_mul of Polynomial.aeval uShift
  have hLHS :
      ∑ k ∈ Finset.range (n + 1),
        PowerSeries.coeff (n - k) (Polynomial.aeval uShift (PowerSeries.coeff k (P * Q))) =
      ∑ k ∈ Finset.range (n + 1), ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k,
        ∑ q ∈ Finset.HasAntidiagonal.antidiagonal (n - k),
          PowerSeries.coeff q.1 (Polynomial.aeval uShift (PowerSeries.coeff p.1 P)) *
            PowerSeries.coeff q.2 (Polynomial.aeval uShift (PowerSeries.coeff p.2 Q)) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [PowerSeries.coeff_mul, map_sum, map_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [map_mul, PowerSeries.coeff_mul]
  rw [hLHS, PowerSeries.coeff_mul]
  have hRHS :
      ∑ r ∈ Finset.HasAntidiagonal.antidiagonal n,
        PowerSeries.coeff r.1 (substUShift N P) * PowerSeries.coeff r.2 (substUShift N Q) =
      ∑ r ∈ Finset.HasAntidiagonal.antidiagonal n,
        ∑ i ∈ Finset.range (r.1 + 1), ∑ j ∈ Finset.range (r.2 + 1),
          PowerSeries.coeff (r.1 - i) (Polynomial.aeval uShift (PowerSeries.coeff i P)) *
            PowerSeries.coeff (r.2 - j) (Polynomial.aeval uShift (PowerSeries.coeff j Q)) := by
    refine Finset.sum_congr rfl fun r hr => ?_
    have hr1 : r.1 ≤ N := by rw [Finset.HasAntidiagonal.mem_antidiagonal] at hr; omega
    have hr2 : r.2 ≤ N := by rw [Finset.HasAntidiagonal.mem_antidiagonal] at hr; omega
    rw [hcoeff_subst P r.1 hr1, hcoeff_subst Q r.2 hr2, Finset.sum_mul_sum]
  rw [hRHS]
  -- Both sides sum over {(i, j, a, b) : i + j + a + b = n}
  let S := ((Finset.range (n + 1) ×ˢ Finset.range (n + 1)) ×ˢ
            (Finset.range (n + 1) ×ˢ Finset.range (n + 1))).filter
            (fun x => x.1.1 + x.1.2 + x.2.1 + x.2.2 = n)
  let f : (ℕ × ℕ) × (ℕ × ℕ) → Polynomial ℚ := fun x =>
    PowerSeries.coeff x.2.1 (Polynomial.aeval uShift (PowerSeries.coeff x.1.1 P)) *
      PowerSeries.coeff x.2.2 (Polynomial.aeval uShift (PowerSeries.coeff x.1.2 Q))
  have h1 :
      (∑ k ∈ Finset.range (n + 1), ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k, ∑ q ∈ Finset.HasAntidiagonal.antidiagonal (n - k),
        f (p, q)) = ∑ x ∈ S, f x := by
    have hsig1 :
        (∑ k ∈ Finset.range (n + 1), ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k,
          ∑ q ∈ Finset.HasAntidiagonal.antidiagonal (n - k), f (p, q)) =
        ∑ s ∈ ((Finset.range (n + 1)).sigma (fun k => Finset.HasAntidiagonal.antidiagonal k)).sigma
          (fun kp => Finset.HasAntidiagonal.antidiagonal (n - kp.1)), f (s.1.2, s.2) := by
      rw [Finset.sum_sigma', Finset.sum_sigma']
    rw [hsig1]
    refine Finset.sum_bij (fun s _ => (s.1.2, s.2)) ?_ ?_ ?_ ?_
    · intro s hs
      simp only [Finset.mem_sigma, Finset.mem_range, Finset.HasAntidiagonal.mem_antidiagonal] at hs
      simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      omega
    · intro s₁ hs₁ s₂ hs₂ h
      rcases s₁ with ⟨⟨k₁, p₁⟩, q₁⟩
      rcases s₂ with ⟨⟨k₂, p₂⟩, q₂⟩
      simp only [Finset.mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal] at hs₁ hs₂
      simp only [Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      have hk : k₁ = k₂ := by omega
      subst hk; rfl
    · intro x hx
      have hsum : x.1.1 + x.1.2 + x.2.1 + x.2.2 = n := (Finset.mem_filter.mp hx).2
      refine ⟨⟨⟨x.1.1 + x.1.2, x.1⟩, x.2⟩, ?_, rfl⟩
      simp only [Finset.mem_sigma, Finset.mem_range, Finset.HasAntidiagonal.mem_antidiagonal]
      exact ⟨⟨by omega, trivial⟩, by omega⟩
    · intro s _; rfl
  have h2 :
      (∑ r ∈ Finset.HasAntidiagonal.antidiagonal n, ∑ i ∈ Finset.range (r.1 + 1), ∑ j ∈ Finset.range (r.2 + 1),
        f ((i, j), (r.1 - i, r.2 - j))) = ∑ x ∈ S, f x := by
    have hsig2 :
        (∑ r ∈ Finset.HasAntidiagonal.antidiagonal n, ∑ i ∈ Finset.range (r.1 + 1),
          ∑ j ∈ Finset.range (r.2 + 1), f ((i, j), (r.1 - i, r.2 - j))) =
        ∑ s ∈ ((Finset.HasAntidiagonal.antidiagonal n).sigma (fun r => Finset.range (r.1 + 1))).sigma
          (fun ri => Finset.range (ri.1.2 + 1)), f ((s.1.2, s.2), (s.1.1.1 - s.1.2, s.1.1.2 - s.2)) := by
      rw [Finset.sum_sigma', Finset.sum_sigma']
    rw [hsig2]
    refine Finset.sum_bij (fun s _ => ((s.1.2, s.2), (s.1.1.1 - s.1.2, s.1.1.2 - s.2))) ?_ ?_ ?_ ?_
    · intro s hs
      simp only [Finset.mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal, Finset.mem_range] at hs
      simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      omega
    · intro s₁ hs₁ s₂ hs₂ h
      rcases s₁ with ⟨⟨⟨r11, r12⟩, i₁⟩, j₁⟩
      rcases s₂ with ⟨⟨⟨r21, r22⟩, i₂⟩, j₂⟩
      simp only [Finset.mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal, Finset.mem_range] at hs₁ hs₂
      simp only [Prod.mk.injEq] at h
      rcases h with ⟨⟨rfl, rfl⟩, ⟨h1, h2⟩⟩
      have hr1 : r11 = r21 := by omega
      have hr2 : r12 = r22 := by omega
      subst hr1; subst hr2; rfl
    · intro x hx
      simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hx
      refine ⟨⟨⟨(x.1.1 + x.2.1, x.1.2 + x.2.2), x.1.1⟩, x.1.2⟩, ?_, ?_⟩
      · simp only [Finset.mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal, Finset.mem_range]
        omega
      · simp
    · intro s _; rfl
  exact h1.trans h2.symm

private lemma coeff_substUShift_one (N n : ℕ) :
    PowerSeries.coeff n (substUShift N 1) = PowerSeries.coeff n (1 : SPoly) := by
  unfold substUShift
  rw [Finset.sum_range_succ']
  have hz : ∑ x ∈ Finset.range N, Polynomial.aeval uShift (PowerSeries.coeff (x + 1) (1 : SPoly)) * tS ^ (x + 1) = 0 := by
    refine Finset.sum_eq_zero fun x _ => ?_
    rw [PowerSeries.coeff_one, if_neg (Nat.succ_ne_zero x), map_zero, zero_mul]
  rw [hz, zero_add, PowerSeries.coeff_one, if_pos rfl, map_one, pow_zero, mul_one]

private lemma coeff_substUShift_tS (N n : ℕ) (hn : n ≤ N) :
    PowerSeries.coeff n (substUShift N tS) = PowerSeries.coeff n tS := by
  by_cases hN : 1 ≤ N
  · unfold substUShift
    have hmem : 1 ∈ Finset.range (N + 1) := by rw [Finset.mem_range]; omega
    rw [Finset.sum_eq_single 1]
    · simp only [PowerSeries.coeff_X, ↓reduceIte, map_one, pow_one, one_mul]
    · intro i _ hne
      rw [PowerSeries.coeff_X, if_neg hne, map_zero, zero_mul]
    · intro hnot; exact (hnot hmem).elim
  · have hn0 : n = 0 := by omega
    subst hn0
    unfold substUShift
    simp only [Nat.eq_zero_of_not_pos hN, zero_add, Finset.sum_range_one, PowerSeries.coeff_X,
      Nat.zero_ne_one, ↓reduceIte, map_zero, zero_mul]

private lemma coeff_substUShift_uS (N n : ℕ) :
    PowerSeries.coeff n (substUShift N uS) = PowerSeries.coeff n uShift := by
  unfold substUShift
  rw [Finset.sum_range_succ']
  have hz : ∑ x ∈ Finset.range N, Polynomial.aeval uShift (PowerSeries.coeff (x + 1) uS) * tS ^ (x + 1) = 0 := by
    refine Finset.sum_eq_zero fun x _ => ?_
    rw [uS, PowerSeries.coeff_C, if_neg (Nat.succ_ne_zero x), map_zero, zero_mul]
  rw [hz, zero_add, uS, PowerSeries.coeff_C, if_pos rfl, Polynomial.aeval_X, pow_zero, mul_one]

private lemma coeff_substUShift_pow (N : ℕ) (P Q : SPoly)
    (h : ∀ n ≤ N, PowerSeries.coeff n (substUShift N P) = PowerSeries.coeff n Q) :
    ∀ k n, n ≤ N → PowerSeries.coeff n (substUShift N (P ^ k)) = PowerSeries.coeff n (Q ^ k)
  | 0, n, _ => by rw [pow_zero, pow_zero]; exact coeff_substUShift_one N n
  | k + 1, n, hn => by
    rw [pow_succ, pow_succ, coeff_substUShift_mul N n hn, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hr
    rw [coeff_substUShift_pow N P Q h k r.1 (by omega), h r.2 (by omega)]

private lemma coeff_substUShift_qS (N n : ℕ) (hn : n ≤ N) :
    PowerSeries.coeff n (substUShift N qS) = PowerSeries.coeff n qS := by
  have h1 : qS = 1 + (-1 : SPoly) * tS := by unfold qS; ring
  have hneg : ∀ k ≤ N, PowerSeries.coeff k (substUShift N (-1 : SPoly)) = PowerSeries.coeff k (-1 : SPoly) := by
    intro k _
    have hsub : substUShift N (-1 : SPoly) = -(substUShift N (1 : SPoly)) := by
      unfold substUShift
      simp only [map_neg, neg_mul, Finset.sum_neg_distrib]
    rw [hsub, map_neg, map_neg, coeff_substUShift_one N k]
  rw [h1, coeff_substUShift_add, map_add, map_add, coeff_substUShift_one,
    coeff_substUShift_mul N n hn]
  congr 1
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun r hr => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hr
  rw [hneg r.1 (by omega), coeff_substUShift_tS N r.2 (by omega)]

private lemma coeff_substUShift_sub (N n : ℕ) (hn : n ≤ N) (P Q : SPoly) :
    PowerSeries.coeff n (substUShift N (P - Q)) =
      PowerSeries.coeff n (substUShift N P - substUShift N Q) := by
  have h1 := coeff_substUShift_add N n (P - Q) Q
  rw [sub_add_cancel] at h1
  rw [map_add] at h1
  rw [map_sub]
  linear_combination -h1

private lemma coeff_substUShift_D (N j n : ℕ) (hn : n ≤ N) :
    PowerSeries.coeff n (substUShift N (D j uS)) = PowerSeries.coeff n (D j uShift) := by
  unfold D
  rw [coeff_substUShift_add, map_add, map_add, coeff_substUShift_pow N qS qS (coeff_substUShift_qS N) j n hn]
  congr 1
  rw [coeff_substUShift_mul N n hn, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun r hr => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hr
  rw [coeff_substUShift_sub N r.1 (by omega), map_sub, map_sub, coeff_substUShift_one,
    coeff_substUShift_pow N qS qS (coeff_substUShift_qS N) j r.1 (by omega), coeff_substUShift_uS]

private lemma coeff_substUShift_invD (N j : ℕ) :
    ∀ n ≤ N, PowerSeries.coeff n (substUShift N (invD j uS)) = PowerSeries.coeff n (invD j uShift) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    have hmul1 : PowerSeries.coeff n (substUShift N (D j uS * invD j uS)) = PowerSeries.coeff n (1 : SPoly) := by
      rw [D_mul_invD, coeff_substUShift_one]
    have hmul2 : PowerSeries.coeff n (D j uShift * invD j uShift) = PowerSeries.coeff n (1 : SPoly) := by
      rw [D_mul_invD]
    rw [coeff_substUShift_mul N n hn] at hmul1
    have hdiff : PowerSeries.coeff n (substUShift N (D j uS) * substUShift N (invD j uS)) =
        PowerSeries.coeff n (D j uShift * invD j uShift) := hmul1.trans hmul2.symm
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul] at hdiff
    have hsplit : ∀ (A B : SPoly),
        ∑ r ∈ Finset.HasAntidiagonal.antidiagonal n, PowerSeries.coeff r.1 A * PowerSeries.coeff r.2 B =
          PowerSeries.coeff 0 A * PowerSeries.coeff n B +
            ∑ r ∈ (Finset.HasAntidiagonal.antidiagonal n).erase (0, n), PowerSeries.coeff r.1 A * PowerSeries.coeff r.2 B := by
      intro A B
      have hmem : (0, n) ∈ Finset.HasAntidiagonal.antidiagonal n := by simp [Finset.HasAntidiagonal.mem_antidiagonal]
      rw [← Finset.add_sum_erase _ _ hmem]
    rw [hsplit, hsplit] at hdiff
    have hrest :
        ∑ r ∈ (Finset.HasAntidiagonal.antidiagonal n).erase (0, n),
          PowerSeries.coeff r.1 (substUShift N (D j uS)) * PowerSeries.coeff r.2 (substUShift N (invD j uS)) =
        ∑ r ∈ (Finset.HasAntidiagonal.antidiagonal n).erase (0, n),
          PowerSeries.coeff r.1 (D j uShift) * PowerSeries.coeff r.2 (invD j uShift) := by
      refine Finset.sum_congr rfl fun r hr => ?_
      rw [Finset.mem_erase, Finset.HasAntidiagonal.mem_antidiagonal] at hr
      have hr2 : r.2 < n := by
        by_contra hge
        have h1 : r.2 = n := by omega
        have h2 : r.1 = 0 := by omega
        exact hr.1 (Prod.ext h2 h1)
      rw [coeff_substUShift_D N j r.1 (by omega), ih r.2 hr2 (by omega)]
    rw [hrest, coeff_substUShift_D N j 0 (by omega)] at hdiff
    have h0 : PowerSeries.coeff 0 (D j uShift) = 1 := by
      rw [PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_D]
    rw [h0, one_mul, one_mul] at hdiff
    exact add_right_cancel hdiff

private lemma coeff_substUShift_prod {ι : Type*} (s : Finset ι) (N : ℕ) (f g : ι → SPoly)
    (h : ∀ i ∈ s, ∀ n ≤ N, PowerSeries.coeff n (substUShift N (f i)) = PowerSeries.coeff n (g i)) :
    ∀ n ≤ N, PowerSeries.coeff n (substUShift N (∏ i ∈ s, f i)) = PowerSeries.coeff n (∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro n _
    simpa using coeff_substUShift_one N n
  | insert a s ha ih =>
    intro n hn
    rw [Finset.prod_insert ha, Finset.prod_insert ha, coeff_substUShift_mul N n hn,
      PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hr
    rw [h a (Finset.mem_insert_self a s) r.1 (by omega),
      ih (fun i hi => h i (Finset.mem_insert_of_mem hi)) r.2 (by omega)]

private lemma coeff_Atrunc_uShift (N n : ℕ) (hn : n ≤ N) :
    PowerSeries.coeff n (Atrunc N uShift) = PowerSeries.coeff n (substUShift N (Atrunc N uS)) := by
  symm
  unfold Atrunc
  have hsum : ∀ (s : Finset ℕ) (f g : ℕ → SPoly),
      (∀ m ∈ s, PowerSeries.coeff n (substUShift N (f m)) = PowerSeries.coeff n (g m)) →
      PowerSeries.coeff n (substUShift N (∑ m ∈ s, f m)) = PowerSeries.coeff n (∑ m ∈ s, g m) := by
    intro s f g h
    classical
    induction s using Finset.induction_on with
    | empty => simp [substUShift]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, coeff_substUShift_add, map_add, map_add,
        h a (Finset.mem_insert_self a s), ih (fun m hm => h m (Finset.mem_insert_of_mem hm))]
  refine hsum (Finset.range (N + 1)) (fun m => Tterm m uS) (fun m => Tterm m uShift) fun m _ => ?_
  unfold Tterm
  rw [coeff_substUShift_mul N n hn, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun r hr => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hr
  congr 1
  · rw [coeff_substUShift_mul N r.1 (by omega), PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun r' hr' => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hr'
    rw [coeff_substUShift_pow N uS uShift (fun k _ => coeff_substUShift_uS N k) m r'.1 (by omega)]
    congr 1
    refine coeff_substUShift_prod (Finset.Icc 1 m) N (fun j => 1 - qS ^ j) (fun j => 1 - qS ^ j)
      (fun j _ k hk => by
        rw [coeff_substUShift_sub N k hk, map_sub, map_sub, coeff_substUShift_one,
          coeff_substUShift_pow N qS qS (coeff_substUShift_qS N) j k hk]) r'.2 (by omega)
  · exact coeff_substUShift_prod (Finset.Icc 1 (m + 1)) N (fun j => invD j uS) (fun j => invD j uShift)
      (fun j _ => coeff_substUShift_invD N j) r.2 (by omega)

private lemma coeff_Gtrunc_eq_Atrunc (N : ℕ) :
    ∀ n ≤ N, PowerSeries.coeff n (Gtrunc N uS) = PowerSeries.coeff n (Atrunc N uS) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    have hG := Gtrunc_func_eq_mod N n hn
    have hA := Atrunc_func_eq_mod N n hn
    have hdiff :
        PowerSeries.coeff n (D 1 uS ^ 2 * (Gtrunc N uS - Atrunc N uS)) =
          PowerSeries.coeff n (uS * (Gtrunc N uShift - Atrunc N uShift)) := by
      rw [mul_sub, mul_sub, map_sub, map_sub, hG, hA]
      simp only [map_add]
      ring
    -- LHS coeff n = coeff n (Gtrunc N uS - Atrunc N uS) since coeff k = 0 for k < n
    have hL :
        PowerSeries.coeff n (D 1 uS ^ 2 * (Gtrunc N uS - Atrunc N uS)) =
          PowerSeries.coeff n (Gtrunc N uS) - PowerSeries.coeff n (Atrunc N uS) := by
      rw [PowerSeries.coeff_mul]
      have hmem : (0, n) ∈ Finset.HasAntidiagonal.antidiagonal n := by simp [Finset.HasAntidiagonal.mem_antidiagonal]
      rw [Finset.sum_eq_single (0, n)]
      · have h0 : PowerSeries.coeff 0 (D 1 uS ^ 2) = 1 := by
          rw [PowerSeries.coeff_zero_eq_constantCoeff, map_pow, constantCoeff_D, one_pow]
        rw [h0, one_mul, map_sub]
      · intro r hr hne
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hr
        have hr2 : r.2 < n := by
          by_contra hge
          exact hne (Prod.ext (by omega) (by omega))
        rw [map_sub, ih r.2 hr2 (by omega), sub_self, mul_zero]
      · intro hnot; exact (hnot hmem).elim
    -- RHS coeff n = Polynomial.X * (coeff n (Gtrunc N uS) - coeff n (Atrunc N uS))
    have hR :
        PowerSeries.coeff n (uS * (Gtrunc N uShift - Atrunc N uShift)) =
          Polynomial.X * (PowerSeries.coeff n (Gtrunc N uS) - PowerSeries.coeff n (Atrunc N uS)) := by
      rw [uS, PowerSeries.coeff_C_mul, map_sub, coeff_Gtrunc_uShift N n hn, coeff_Atrunc_uShift N n hn,
        ← map_sub, coeff_substUShift_eq_of_eq hn (fun i hi => ih i hi (by omega))]
    rw [hL, hR] at hdiff
    have hmul : (1 - Polynomial.X : Polynomial ℚ) * (PowerSeries.coeff n (Gtrunc N uS) - PowerSeries.coeff n (Atrunc N uS)) = 0 := by
      linear_combination hdiff
    have hne : (1 - Polynomial.X : Polynomial ℚ) ≠ 0 := by
      intro h
      have := congrArg (Polynomial.eval (0 : ℚ)) h
      simp at this
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hne)

-- Evaluate at u = 1 via PowerSeries.map (Polynomial.evalRingHom 1)
private lemma sum_numFM_eq_zagier (n : ℕ) (hn : 1 ≤ n) :
    ((∑ k ∈ Finset.Icc 1 n, ∑ r ∈ Finset.range k, numFM n k r : ℕ) : ℚ) =
      PowerSeries.coeff n (∑ j ∈ Finset.range (n + 1), zagierTerm j) := by
  let ev1 : SPoly →+* PowerSeries ℚ := PowerSeries.map (Polynomial.evalRingHom (1 : ℚ))
  have heq := congrArg (Polynomial.eval (1 : ℚ)) (coeff_Gtrunc_eq_Atrunc n n (le_refl n))
  have hLHS : Polynomial.eval (1 : ℚ) (PowerSeries.coeff n (Gtrunc n uS)) =
      ((∑ k ∈ Finset.Icc 1 n, ∑ r ∈ Finset.range k, numFM n k r : ℕ) : ℚ) := by
    have h1 : Polynomial.eval (1 : ℚ) (PowerSeries.coeff n (Gtrunc n uS)) =
        PowerSeries.coeff n (ev1 (Gtrunc n uS)) := by
      simp [ev1]
    rw [h1]
    unfold Gtrunc
    rw [map_add, map_one, map_sum, map_add, PowerSeries.coeff_one, if_neg (by omega), zero_add, map_sum]
    have hmem : n ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨hn, le_refl n⟩
    rw [Finset.sum_eq_single n]
    · rw [map_mul, map_pow]
      have ht : ev1 tS = PowerSeries.X := by simp [ev1, tS]
      rw [ht, PowerSeries.coeff_mul_X_pow', if_pos (le_refl n), Nat.sub_self]
      unfold Fpoly
      simp only [one_pow, mul_one, map_sum, map_mul, map_pow, map_natCast]
      have hu : ev1 uS = 1 := by simp [ev1, uS]
      rw [hu]
      simp only [one_pow, mul_one, PowerSeries.coeff_zero_eq_constantCoeff, map_natCast, Nat.cast_sum]
    · intro m _ hne
      rw [map_mul, map_pow]
      have ht : ev1 tS = PowerSeries.X := by simp [ev1, tS]
      rw [ht, PowerSeries.coeff_mul_X_pow']
      split_ifs with hmn
      · unfold Fpoly
        simp only [one_pow, mul_one, map_sum, map_mul, map_pow, map_natCast]
        have hu : ev1 uS = 1 := by simp [ev1, uS]
        rw [hu]
        simp only [one_pow, mul_one]
        refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun r _ => ?_
        have hC : (numFM m k r : PowerSeries ℚ) = PowerSeries.C (numFM m k r : ℚ) := by simp
        rw [hC, PowerSeries.coeff_C, if_neg (by omega)]
      · rfl
    · intro hnot; exact (hnot hmem).elim
  have hRHS : Polynomial.eval (1 : ℚ) (PowerSeries.coeff n (Atrunc n uS)) =
      PowerSeries.coeff n (∑ j ∈ Finset.range (n + 1), zagierTerm j) := by
    have h1 : Polynomial.eval (1 : ℚ) (PowerSeries.coeff n (Atrunc n uS)) =
        PowerSeries.coeff n (ev1 (Atrunc n uS)) := by
      simp [ev1]
    rw [h1]
    congr 1
    unfold Atrunc
    rw [map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    unfold Tterm zagierTerm
    rw [map_mul, map_mul, map_pow, map_prod, map_prod]
    have hu : ev1 uS = 1 := by simp [ev1, uS]
    have hq : ev1 qS = uQ := by simp [ev1, qS, tS, uQ]
    have hD1 : ∀ j, ev1 (D j uS) = 1 := by
      intro j
      unfold D
      rw [map_add, map_mul, map_sub, map_one, map_pow, hu, mul_one]
      ring
    have hinvD1 : ∀ j, ev1 (invD j uS) = 1 := by
      intro j
      have h := congrArg ev1 (D_mul_invD j uS)
      rw [map_mul, map_one, hD1 j, one_mul] at h
      exact h
    rw [hu, one_pow, one_mul]
    have hprod1 : ∏ j ∈ Finset.Icc 1 (m + 1), ev1 (invD j uS) = 1 :=
      Finset.prod_eq_one fun j _ => hinvD1 j
    rw [hprod1, mul_one]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [map_sub, map_one, map_pow, hq]
  rw [← hLHS, ← hRHS, heq]

-- ============================================================================
-- Part 3: Fishburn matrices satisfy the recurrence numFM
-- ============================================================================

open scoped Classical

private abbrev Mat (n k : ℕ) := Fin k → Fin k → Fin (n + 1)

private def IsFM (n k : ℕ) (M : Mat n k) : Prop :=
  (∀ i j : Fin k, j < i → (M i j).val = 0) ∧
  (∀ i : Fin k, 0 < ∑ j : Fin k, (M i j).val) ∧
  (∀ j : Fin k, 0 < ∑ i : Fin k, (M i j).val) ∧
  (∑ i : Fin k, ∑ j : Fin k, (M i j).val) = n

private noncomputable def FM (n k : ℕ) : Finset (Mat n k) :=
  Finset.univ.filter (IsFM n k)

private def HasMinRow (n k r : ℕ) (M : Mat n k) : Prop :=
  ∃ hr : r < k, 0 < (M ⟨r, hr⟩ ⟨k - 1, by omega⟩).val ∧
    ∀ i : Fin k, i.val < r → (M i ⟨k - 1, by omega⟩).val = 0

private noncomputable def FM_r (n k r : ℕ) : Finset (Mat n k) :=
  (FM n k).filter (HasMinRow n k r)

private lemma exists_unique_minRow {n k : ℕ} (hk : 1 ≤ k) {M : Mat n k} (hM : IsFM n k M) :
    ∃! r : ℕ, r < k ∧ HasMinRow n k r M := by
  let S : Finset (Fin k) := Finset.univ.filter fun i => 0 < (M i ⟨k - 1, by omega⟩).val
  have hne : S.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have h0 : ∑ i : Fin k, (M i ⟨k - 1, by omega⟩).val = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      by_contra hpos
      have : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
      rw [hemp] at this
      exact Finset.notMem_empty i this
    have := hM.2.2.1 ⟨k - 1, by omega⟩
    omega
  let r0 := S.min' hne
  have hr0_mem : r0 ∈ S := Finset.min'_mem S hne
  have hr0_pos : 0 < (M r0 ⟨k - 1, by omega⟩).val := (Finset.mem_filter.mp hr0_mem).2
  refine ⟨r0.val, ⟨r0.isLt, ⟨r0.isLt, hr0_pos, fun i hi => ?_⟩⟩, fun r ⟨hrk, hmr⟩ => ?_⟩
  · by_contra hne0
    have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
    have hle : r0 ≤ i := Finset.min'_le S i hiS
    exact not_lt_of_ge hle hi
  · rcases hmr with ⟨_, hpos, hzero⟩
    have hrS : (⟨r, hrk⟩ : Fin k) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos⟩
    have hle1 : r0.val ≤ r := Finset.min'_le S ⟨r, hrk⟩ hrS
    have hle2 : r ≤ r0.val := by
      by_contra hlt
      have := hzero r0 (by omega)
      omega
    omega

private lemma card_FM_eq_sum_FM_r (n k : ℕ) (hk : 1 ≤ k) :
    (FM n k).card = ∑ r ∈ Finset.range k, (FM_r n k r).card := by
  have hdisj : Set.PairwiseDisjoint (Finset.range k : Set ℕ) (fun r => FM_r n k r) := by
    intro r₁ hr₁ r₂ hr₂ hne
    dsimp [Function.onFun]
    rw [Finset.disjoint_left]
    intro M h1 h2
    simp only [FM_r, Finset.mem_filter] at h1 h2
    obtain ⟨r0, _, huniq⟩ := exists_unique_minRow hk (Finset.mem_filter.mp h1.1).2
    have e1 := huniq r₁ ⟨Finset.mem_range.mp hr₁, h1.2⟩
    have e2 := huniq r₂ ⟨Finset.mem_range.mp hr₂, h2.2⟩
    exact hne (e1.trans e2.symm)
  rw [← Finset.card_biUnion hdisj]
  congr 1
  ext M
  simp only [Finset.mem_biUnion, Finset.mem_range, FM_r, Finset.mem_filter]
  constructor
  · intro hM
    obtain ⟨r, ⟨hrk, hmr⟩, _⟩ := exists_unique_minRow hk (Finset.mem_filter.mp hM).2
    exact ⟨r, hrk, hM, hmr⟩
  · rintro ⟨_, _, hM, _⟩
    exact hM

private def sameInsert {n k : ℕ} (r : ℕ) (hr : r < k) (M : Mat n k) : Mat (n + 1) k :=
  fun i j =>
    if i.val = r ∧ j.val = k - 1 then ⟨(M i j).val + 1, by omega⟩
    else ⟨(M i j).val, by omega⟩

-- Same-size deletion: decrement (r, k - 1) by 1
private def sameDelete {n k : ℕ} (r : ℕ) (M : Mat (n + 1) k) : Mat n k :=
  fun i j =>
    if i.val = r ∧ j.val = k - 1 then ⟨(M i j).val - 1, by
      -- Only used when M ∈ FM (n+1) k and M[r, k-1] ≥ 1, so M[r, k-1] - 1 ≤ n
      have := (M i j).isLt; omega⟩
    else ⟨min (M i j).val n, by omega⟩

private lemma row_le_sum {n k : ℕ} (M : Mat n k) (i j : Fin k) :
    (M i j).val ≤ ∑ j' : Fin k, (M i j').val :=
  Finset.single_le_sum (f := fun j' => (M i j').val) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)

private lemma col_le_sum {n k : ℕ} (M : Mat n k) (i j : Fin k) :
    (M i j).val ≤ ∑ i' : Fin k, (M i' j).val :=
  Finset.single_le_sum (f := fun i' => (M i' j).val) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

private lemma entry_le {n k : ℕ} {M : Mat (n + 1) k} (hM : IsFM (n + 1) k M) {i j a b : Fin k}
    (hne : (i, j) ≠ (a, b)) (hpos : 0 < (M a b).val) : (M i j).val ≤ n := by
  have h1 := Finset.sum_le_univ_sum_of_nonneg (s := {(i, j), (a, b)})
    (f := fun p : Fin k × Fin k => (M p.1 p.2).val) (fun _ => Nat.zero_le _)
  rw [Finset.sum_pair hne, Fintype.sum_prod_type, hM.2.2.2] at h1
  dsimp only at h1
  omega

private def growInsert {n k : ℕ} (hk : 2 ≤ k) (r : ℕ) (hr : r < k) (M : Mat n (k - 1)) :
    Mat (n + 1) k :=
  fun i j =>
    if hlast : r = k - 1 then
      if hi : i.val < k - 1 then
        if hj : j.val < k - 1 then ⟨(M ⟨i.val, hi⟩ ⟨j.val, hj⟩).val, by omega⟩
        else ⟨0, by omega⟩
      else
        if j.val = k - 1 then ⟨1, by omega⟩ else ⟨0, by omega⟩
    else
      if hi : i.val = r then
        if j.val = k - 1 then ⟨1, by omega⟩ else ⟨0, by omega⟩
      else if hj : j.val = r then
        if hlt : i.val < r then
          ⟨(M ⟨i.val, by omega⟩ ⟨k - 2, by omega⟩).val, by omega⟩
        else ⟨0, by omega⟩
      else if hjl : j.val = k - 1 then
        if hlt : i.val < r then ⟨0, by omega⟩
        else ⟨(M ⟨i.val - 1, by omega⟩ ⟨k - 2, by omega⟩).val, by omega⟩
      else
        let i' : Fin (k - 1) := ⟨if i.val < r then i.val else i.val - 1, by split_ifs <;> omega⟩
        let j' : Fin (k - 1) := ⟨if j.val < r then j.val else j.val - 1, by split_ifs <;> omega⟩
        ⟨(M i' j').val, by omega⟩

-- Grow deletion: inverse of growInsert on S_grow
private def growDelete {n k : ℕ} (hk : 2 ≤ k) (r : ℕ) (hr : r < k) (M : Mat (n + 1) k) :
    Mat n (k - 1) :=
  fun i j =>
    if hlast : r = k - 1 then
      ⟨min (M ⟨i.val, by omega⟩ ⟨j.val, by omega⟩).val n, by omega⟩
    else
      let origI : Fin k := ⟨if i.val < r then i.val else i.val + 1, by split_ifs <;> omega⟩
      if hj : j.val = k - 2 then
        if hlt : i.val < r then
          ⟨min (M origI ⟨r, hr⟩).val n, by omega⟩
        else
          ⟨min (M origI ⟨k - 1, by omega⟩).val n, by omega⟩
      else
        let origJ : Fin k := ⟨if j.val < r then j.val else j.val + 1, by split_ifs <;> omega⟩
        ⟨min (M origI origJ).val n, by omega⟩

private lemma isSamePred_iff {n k r : ℕ} (hr : r < k) {M : Mat (n + 1) k}
    (hM : IsFM (n + 1) k M) (hmr : HasMinRow (n + 1) k r M) :
    (1 < (M ⟨r, hr⟩ ⟨k - 1, by omega⟩).val ∨
      ∃ j : Fin k, j.val < k - 1 ∧ 0 < (M ⟨r, hr⟩ j).val) ↔
    (1 < (M ⟨r, hr⟩ ⟨k - 1, by omega⟩).val ∨
      ((∃ j : Fin k, j.val < k - 1 ∧ 0 < (M ⟨r, hr⟩ j).val) ∧
       (∃ i : Fin k, r < i.val ∧ 0 < (M i ⟨k - 1, by omega⟩).val))) := by
  constructor
  · intro h
    rcases h with hgt | ⟨j, hjk, hpos⟩
    · exact Or.inl hgt
    · right
      refine ⟨⟨j, hjk, hpos⟩, ?_⟩
      -- If j < k - 1 and M[r, j] > 0, then r ≤ j < k - 1, so r < k - 1,
      -- and M[k - 1, k - 1] > 0 because row k - 1 is nonzero and upper-triangular!
      have hrj : r ≤ j.val := by
        by_contra hlt
        have := hM.1 ⟨r, hr⟩ j (by show j.val < r; omega)
        omega
      have hrl : r < k - 1 := by omega
      refine ⟨⟨k - 1, by omega⟩, hrl, ?_⟩
      by_contra h0
      have hrow0 : ∑ c : Fin k, (M ⟨k - 1, by omega⟩ c).val = 0 := by
        refine Finset.sum_eq_zero fun c _ => ?_
        by_cases hc : c.val = k - 1
        · have heq : c = ⟨k - 1, by omega⟩ := Fin.ext hc
          rw [heq]; omega
        · exact hM.1 ⟨k - 1, by omega⟩ c (by show c.val < k - 1; omega)
      have := hM.2.1 ⟨k - 1, by omega⟩
      omega
  · rintro (hgt | ⟨h1, _⟩)
    · exact Or.inl hgt
    · exact Or.inr h1

private lemma sum_sameInsert {n k r : ℕ} (hr : r < k) (M : Mat n k) :
    (∑ i : Fin k, ∑ j : Fin k, (sameInsert r hr M i j).val) =
      (∑ i : Fin k, ∑ j : Fin k, (M i j).val) + 1 := by
  have hrow : ∀ i : Fin k,
      (∑ j : Fin k, (sameInsert r hr M i j).val) =
        (∑ j : Fin k, (M i j).val) + (if i.val = r then 1 else 0) := by
    intro i
    by_cases hi : i.val = r
    · rw [if_pos hi]
      let jlast : Fin k := ⟨k - 1, by omega⟩
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ jlast),
          ← Finset.add_sum_erase _ _ (Finset.mem_univ jlast)]
      have h1 : (sameInsert r hr M i jlast).val = (M i jlast).val + 1 := by
        simp [sameInsert, hi, jlast]
      have h2 : ∑ j ∈ Finset.univ.erase jlast, (sameInsert r hr M i j).val =
          ∑ j ∈ Finset.univ.erase jlast, (M i j).val := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have hne : j.val ≠ k - 1 := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
        simp [sameInsert, hne]
      rw [h1, h2]
      omega
    · rw [if_neg hi, add_zero]
      refine Finset.sum_congr rfl fun j _ => by simp [sameInsert, hi]
  simp_rw [hrow]
  rw [Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single (⟨r, hr⟩ : Fin k)]
  · simp
  · intro i _ hne
    have : i.val ≠ r := fun h => hne (Fin.ext h)
    simp [this]
  · intro h; exact (h (Finset.mem_univ _)).elim

private lemma card_FM_r_eq_numFM :
    ∀ n k r : ℕ, 1 ≤ n → 1 ≤ k → r < k → (FM_r n k r).card = numFM n k r
  | 0, _, _, hn, _, _ => (Nat.not_succ_le_zero 0 hn).elim
  | 1, k, r, _, hk, hr => by
    unfold numFM
    by_cases hkr : k = 1 ∧ r = 0
    · rcases hkr with ⟨rfl, rfl⟩
      rw [if_pos ⟨rfl, rfl⟩]
      have hsing : FM_r 1 1 0 = {fun _ _ => ⟨1, by omega⟩} := by
        ext M
        simp only [FM_r, FM, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨hM, _⟩
          funext i j
          fin_cases i; fin_cases j
          have hsum := hM.2.2.2
          simp at hsum
          exact Fin.ext hsum
        · rintro rfl
          refine ⟨⟨fun i j h => by fin_cases i; fin_cases j; simp at h,
            fun i => by fin_cases i; simp, fun j => by fin_cases j; simp, by simp⟩,
            ⟨by omega, by simp, fun i hi => by omega⟩⟩
      rw [hsing, Finset.card_singleton]
    · rw [if_neg hkr]
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro M hM
      simp only [FM_r, FM, Finset.mem_filter, Finset.mem_univ, true_and] at hM
      have hge : k ≤ ∑ i : Fin k, ∑ j : Fin k, (M i j).val := by
        calc
          k = ∑ _i : Fin k, 1 := by simp
          _ ≤ ∑ i : Fin k, ∑ j : Fin k, (M i j).val := Finset.sum_le_sum fun i _ => hM.1.2.1 i
      rw [hM.1.2.2.2] at hge
      have hk1 : k = 1 := by omega
      have hr0 : r = 0 := by omega
      exact hkr ⟨hk1, hr0⟩
  | n + 2, k, r, _, hk, hr => by
    -- Split FM_r (n + 2) k r into S_same and S_grow
    let isSame : Mat (n + 2) k → Prop := fun M =>
      1 < (M ⟨r, hr⟩ ⟨k - 1, by omega⟩).val ∨
        ∃ j : Fin k, j.val < k - 1 ∧ 0 < (M ⟨r, hr⟩ j).val
    have hsplit : (FM_r (n + 2) k r).card =
        ((FM_r (n + 2) k r).filter isSame).card +
        ((FM_r (n + 2) k r).filter (fun M => ¬ isSame M)).card :=
      (Finset.card_filter_add_card_filter_not isSame).symm
    rw [hsplit]
    unfold numFM
    rw [if_pos hr]
    congr 1
    · -- S_same bijects with Σ r' ∈ Ico r k, FM_r (n + 1) k r'
      have hbij1 :
          ((Finset.Ico r k).sigma (fun r' => FM_r (n + 1) k r')).card =
            ((FM_r (n + 2) k r).filter isSame).card := by
        refine Finset.card_bij (fun p _ => sameInsert r hr p.2) ?_ ?_ ?_
        · intro p hp
          simp only [Finset.mem_sigma, Finset.mem_Ico, FM_r, FM, Finset.mem_filter,
            Finset.mem_univ, true_and] at hp
          rcases hp with ⟨⟨hrp, hpk⟩, hM, hmr⟩
          simp only [FM_r, FM, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩, ?_⟩
          · intro i j hji
            unfold sameInsert
            split_ifs with hc
            · omega
            · exact hM.1 i j hji
          · intro i
            have hle : ∑ j : Fin k, (p.2 i j).val ≤ ∑ j : Fin k, (sameInsert r hr p.2 i j).val := by
              refine Finset.sum_le_sum fun j _ => ?_
              unfold sameInsert; split_ifs <;> dsimp <;> omega
            have := hM.2.1 i; omega
          · intro j
            have hle : ∑ i : Fin k, (p.2 i j).val ≤ ∑ i : Fin k, (sameInsert r hr p.2 i j).val := by
              refine Finset.sum_le_sum fun i _ => ?_
              unfold sameInsert; split_ifs <;> dsimp <;> omega
            have := hM.2.2.1 j; omega
          · rw [sum_sameInsert hr p.2, hM.2.2.2]
          · refine ⟨hr, by simp [sameInsert], fun i hi => ?_⟩
            have hne : i.val ≠ r := by omega
            simp only [sameInsert, hne, false_and, ↓reduceIte]
            rcases hmr with ⟨_, _, hzero⟩
            exact hzero i (by omega)
          · unfold isSame
            by_cases heq : r = p.1
            · left
              simp only [sameInsert, and_self, ↓reduceIte]
              rcases hmr with ⟨_, hpos, _⟩
              have hpeq : (⟨r, hr⟩ : Fin k) = ⟨p.1, hpk⟩ := Fin.ext heq
              rw [hpeq]; omega
            · right
              -- Row r of p.2 is nonzero, and since r < p.1, p.2[r, k-1] = 0, so ∃ j < k - 1 with p.2[r, j] > 0
              have hrow := hM.2.1 ⟨r, hr⟩
              by_contra hnone
              push_neg at hnone
              have h0 : ∑ j : Fin k, (p.2 ⟨r, hr⟩ j).val = 0 := by
                refine Finset.sum_eq_zero fun j _ => ?_
                by_cases hjl : j.val = k - 1
                · have heq' : j = ⟨k - 1, by omega⟩ := Fin.ext hjl
                  rw [heq']
                  rcases hmr with ⟨_, _, hzero⟩
                  exact hzero ⟨r, hr⟩ (by show r < p.1; omega)
                · have := hnone j (by have := j.isLt; omega)
                  have hne : j.val ≠ k - 1 := hjl
                  simp only [sameInsert, hne, and_false, ↓reduceIte] at this
                  omega
              omega
        · intro p₁ hp₁ p₂ hp₂ heq
          simp only [Finset.mem_sigma, Finset.mem_Ico, FM_r, FM, Finset.mem_filter,
            Finset.mem_univ, true_and] at hp₁ hp₂
          have hmat : p₁.2 = p₂.2 := by
            funext i j
            have hij := congrArg (fun f => (f i j).val) heq
            unfold sameInsert at hij
            split_ifs at hij <;> dsimp at hij <;> exact Fin.ext (by omega)
          have hr_eq : p₁.1 = p₂.1 := by
            obtain ⟨r0, _, huniq⟩ := exists_unique_minRow hk hp₁.2.1
            have e1 := huniq p₁.1 ⟨hp₁.1.2, hp₁.2.2⟩
            have e2 := huniq p₂.1 ⟨hp₂.1.2, hmat ▸ hp₂.2.2⟩
            exact e1.trans e2.symm
          rcases p₁ with ⟨r₁, M₁⟩
          rcases p₂ with ⟨r₂, M₂⟩
          dsimp at hr_eq hmat
          subst hr_eq; subst hmat; rfl
        · intro M hM
          simp only [FM_r, FM, Finset.mem_filter, Finset.mem_univ, true_and] at hM
          rcases hM with ⟨⟨hFM, hmr⟩, hsame⟩
          let M' := sameDelete r M
          have hM'val : ∀ i j : Fin k, (M' i j).val =
              if i.val = r ∧ j.val = k - 1 then (M i j).val - 1 else (M i j).val := by
            intro i j
            unfold M' sameDelete
            split_ifs with hc
            · rfl
            · exact Nat.min_eq_left (entry_le hFM (fun h => hc ⟨congrArg (·.1.val) h, congrArg (·.2.val) h⟩) hmr.2.1)
          have hins : sameInsert r hr M' = M := by
            funext i j
            apply Fin.ext
            unfold sameInsert
            split_ifs with hc
            · dsimp
              rw [hM'val i j, if_pos hc]
              have hpos : 0 < (M i j).val := by
                have hi : i = ⟨r, hr⟩ := Fin.ext hc.1
                have hj : j = ⟨k - 1, by omega⟩ := Fin.ext hc.2
                rw [hi, hj]; exact hmr.2.1
              omega
            · dsimp
              rw [hM'val i j, if_neg hc]
          have hFM' : IsFM (n + 1) k M' := by
            refine ⟨?_, ?_, ?_, ?_⟩
            · intro i j hji
              rw [hM'val i j]
              split_ifs <;> [omega; exact hFM.1 i j hji]
            · intro i
              by_cases hi : i.val = r
              · have heq : i = ⟨r, hr⟩ := Fin.ext hi
                subst heq
                rcases hsame with hgt | ⟨j, hjk, hpos⟩
                · have h1 := row_le_sum M' ⟨r, hr⟩ ⟨k - 1, by omega⟩
                  rw [hM'val, if_pos ⟨rfl, rfl⟩] at h1
                  omega
                · have h1 := row_le_sum M' ⟨r, hr⟩ j
                  rw [hM'val, if_neg (by omega)] at h1
                  omega
              · have heq : ∑ j : Fin k, (M' i j).val = ∑ j : Fin k, (M i j).val :=
                  Finset.sum_congr rfl fun j _ => by rw [hM'val, if_neg (by omega)]
                rw [heq]; exact hFM.2.1 i
            · intro j
              by_cases hj : j.val = k - 1
              · have hk1 : k - 1 < k := by omega
                have heq : j = ⟨k - 1, hk1⟩ := Fin.ext hj
                subst heq
                rcases (isSamePred_iff hr hFM hmr).mp hsame with hgt | ⟨_, ⟨i, hir, hpos⟩⟩
                · have h1 := col_le_sum M' ⟨r, hr⟩ ⟨k - 1, hk1⟩
                  rw [hM'val, if_pos ⟨rfl, rfl⟩] at h1
                  omega
                · have h1 := col_le_sum M' i ⟨k - 1, hk1⟩
                  rw [hM'val, if_neg (by omega)] at h1
                  omega
              · have heq : ∑ i : Fin k, (M' i j).val = ∑ i : Fin k, (M i j).val :=
                  Finset.sum_congr rfl fun i _ => by rw [hM'val, if_neg (by omega)]
                rw [heq]; exact hFM.2.2.1 j
            · have := sum_sameInsert hr M'
              rw [hins, hFM.2.2.2] at this
              omega
          obtain ⟨r', ⟨hr'k, hmr'⟩, _⟩ := exists_unique_minRow hk hFM'
          have hrr' : r ≤ r' := by
            by_contra hlt
            have h0 : (M ⟨r', hr'k⟩ ⟨k - 1, by omega⟩).val = 0 := hmr.2.2 ⟨r', hr'k⟩ (by show r' < r; omega)
            have hpos := hmr'.2.1
            rw [hM'val, if_neg (by dsimp; omega)] at hpos
            omega
          refine ⟨⟨r', M'⟩, ?_, hins⟩
          simp only [Finset.mem_sigma, Finset.mem_Ico, FM_r, FM, Finset.mem_filter,
            Finset.mem_univ, true_and]
          exact ⟨⟨hrr', hr'k⟩, hFM', hmr'⟩
      rw [← hbij1, Finset.card_sigma]
      refine Finset.sum_congr rfl fun r' hr' => ?_
      rw [Finset.mem_Ico] at hr'
      exact card_FM_r_eq_numFM (n + 1) k r' (by omega) hk hr'.2
    · -- S_grow bijects with Σ r' ∈ range r, FM_r (n + 1) (k - 1) r'
      by_cases hr0 : r = 0
      · subst hr0
        simp only [Finset.range_zero, Finset.sum_empty]
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro M hM
        simp only [FM_r, FM, Finset.mem_filter, Finset.mem_univ, true_and, isSame] at hM
        rcases hM with ⟨⟨hFM, hmr⟩, hnsame⟩
        push_neg at hnsame
        -- If r = 0 and ¬ isSame M, then row 0 has ONLY (0, k - 1) = 1.
        -- What about col 0? Since M is upper-triangular, col 0 ONLY has (0, 0)!
        -- So (0, 0) > 0. If k ≥ 2 then 0 < k - 1, contradicting hnsame.2 0!
        -- If k = 1 then M[0, 0] = n + 2 > 1, contradicting hnsame.1!
        by_cases hk1 : k = 1
        · subst hk1
          have htot := hFM.2.2.2
          simp at htot
          have h1 := hnsame.1
          have heq0 : (M ⟨0, hr⟩ ⟨1 - 1, by omega⟩).val = (M 0 0).val := by
            have e1 : (⟨0, hr⟩ : Fin 1) = 0 := Subsingleton.elim _ _
            rw [e1]
          omega
        · have hcol0 : 0 < (M ⟨0, hr⟩ ⟨0, hr⟩).val := by
            have hc := hFM.2.2.1 ⟨0, hr⟩
            rw [Finset.sum_eq_single (⟨0, hr⟩ : Fin k)] at hc
            · exact hc
            · intro i _ hne
              exact hFM.1 i ⟨0, hr⟩ (by show 0 < i.val; exact Nat.pos_of_ne_zero fun h => hne (Fin.ext h))
            · intro h; exact (h (Finset.mem_univ _)).elim
          have := hnsame.2 ⟨0, hr⟩ (by show 0 < k - 1; omega)
          omega
      · have hk2 : 2 ≤ k := by omega
        -- Sum identity for growInsert
        have hsum_grow : ∀ M' : Mat (n + 1) (k - 1),
            (∑ i : Fin k, ∑ j : Fin k, (growInsert hk2 r hr M' i j).val) =
              (∑ i : Fin (k - 1), ∑ j : Fin (k - 1), (M' i j).val) + 1 := by
          intro M'
          by_cases hlast : r = k - 1
          · -- Easy: (k - 1, k - 1) is 1, top-left is M', rest is 0
            have hrow : ∀ i : Fin k,
                ∑ j : Fin k, (growInsert hk2 r hr M' i j).val =
                  if hi : i.val < k - 1 then ∑ j : Fin (k - 1), (M' ⟨i.val, hi⟩ j).val else 1 := by
              intro i
              by_cases hi : i.val < k - 1
              · rw [dif_pos hi]
                rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨k - 1, by omega⟩ : Fin k))]
                have hz : (growInsert hk2 r hr M' i ⟨k - 1, by omega⟩).val = 0 := by
                  simp [growInsert, hlast, hi]
                rw [hz, zero_add]
                refine Finset.sum_bij (fun j hj => ⟨j.val, by
                  have hne : j.val ≠ k - 1 := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
                  have := j.isLt; omega⟩) ?_ ?_ ?_ ?_
                · intro _ _; exact Finset.mem_univ _
                · intro j₁ _ j₂ _ h; exact Fin.ext (congrArg (Fin.val : Fin (k - 1) → ℕ) h)
                · intro j _
                  refine ⟨⟨j.val, by omega⟩, Finset.mem_erase.mpr ⟨fun h => by
                    have hv := congrArg Fin.val h; dsimp at hv; have := j.isLt; omega, Finset.mem_univ _⟩, Fin.ext rfl⟩
                · intro j hj
                  have hne : j.val ≠ k - 1 := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
                  have hlt : j.val < k - 1 := by have := j.isLt; omega
                  simp [growInsert, hlast, hi, hlt]
              · rw [dif_neg hi]
                rw [Finset.sum_eq_single (⟨k - 1, by omega⟩ : Fin k)]
                · simp [growInsert, hlast, hi]
                · intro j _ hne
                  have : j.val ≠ k - 1 := fun h => hne (Fin.ext h)
                  simp [growInsert, hlast, hi, this]
                · intro h; exact (h (Finset.mem_univ _)).elim
            simp_rw [hrow]
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨k - 1, by omega⟩ : Fin k))]
            have h1 : (if hi : (⟨k - 1, by omega⟩ : Fin k).val < k - 1 then
                ∑ j : Fin (k - 1), (M' ⟨_, hi⟩ j).val else 1) = 1 := by simp
            rw [h1, add_comm]
            congr 1
            refine Finset.sum_bij (fun i hi => ⟨i.val, by
              have hne : i.val ≠ k - 1 := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
              have := i.isLt; omega⟩) ?_ ?_ ?_ ?_
            · intro _ _; exact Finset.mem_univ _
            · intro i₁ _ i₂ _ h; exact Fin.ext (congrArg (Fin.val : Fin (k - 1) → ℕ) h)
            · intro i _
              refine ⟨⟨i.val, by omega⟩, Finset.mem_erase.mpr ⟨fun h => by
                have hv := congrArg Fin.val h; dsimp at hv; have := i.isLt; omega, Finset.mem_univ _⟩, Fin.ext rfl⟩
            · intro i hi
              have hne : i.val ≠ k - 1 := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
              have hlt : i.val < k - 1 := by have := i.isLt; omega
              simp [hlt]
          · -- r < k - 1: row r sums to 1; each other row i ≠ r has same sum as row i' of M'
            have hrow : ∀ i : Fin k,
                ∑ j : Fin k, (growInsert hk2 r hr M' i j).val =
                  if hi : i.val = r then 1
                  else ∑ j : Fin (k - 1), (M' ⟨if i.val < r then i.val else i.val - 1, by split_ifs <;> omega⟩ j).val := by
              intro i
              by_cases hi : i.val = r
              · rw [dif_pos hi]
                rw [Finset.sum_eq_single (⟨k - 1, by omega⟩ : Fin k)]
                · simp [growInsert, hlast, hi]
                · intro j _ hne
                  have : j.val ≠ k - 1 := fun h => hne (Fin.ext h)
                  simp [growInsert, hlast, hi, this]
                · intro h; exact (h (Finset.mem_univ _)).elim
              · rw [dif_neg hi]
                by_cases hlt : i.val < r
                · -- col k-1 is 0, col r has M'[i, k-2], other cols j ≠ r, k-1 have M'[i, j']
                  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨k - 1, by omega⟩ : Fin k))]
                  have hz : (growInsert hk2 r hr M' i ⟨k - 1, by omega⟩).val = 0 := by
                    simp [growInsert, hlast, hi, hlt, show k - 1 ≠ r by omega]
                  rw [hz, zero_add]
                  refine Finset.sum_bij (fun j hj =>
                    ⟨if j.val = r then k - 2 else if j.val < r then j.val else j.val - 1, by
                      have hne : j.val ≠ k - 1 := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
                      have hjl : j.val < k - 1 := by have := j.isLt; omega
                      split_ifs <;> omega⟩) ?_ ?_ ?_ ?_
                  · intro _ _; exact Finset.mem_univ _
                  · intro j₁ hj₁ j₂ hj₂ h
                    have h1 := (Finset.mem_erase.mp hj₁).1
                    have h2 := (Finset.mem_erase.mp hj₂).1
                    have hv := congrArg Fin.val h
                    dsimp at hv
                    have hj1l : j₁.val < k - 1 := by have := j₁.isLt; exact lt_of_le_of_ne (by omega) (fun e => h1 (Fin.ext e))
                    have hj2l : j₂.val < k - 1 := by have := j₂.isLt; exact lt_of_le_of_ne (by omega) (fun e => h2 (Fin.ext e))
                    apply Fin.ext
                    split_ifs at hv <;> omega
                  · intro j' _
                    by_cases hj' : j'.val = k - 2
                    · refine ⟨⟨r, hr⟩, Finset.mem_erase.mpr ⟨fun h => hlast (congrArg Fin.val h), Finset.mem_univ _⟩,
                        Fin.ext (by simp [hj'])⟩
                    · refine ⟨⟨if j'.val < r then j'.val else j'.val + 1, by split_ifs <;> omega⟩,
                        Finset.mem_erase.mpr ⟨fun h => by
                          have hv := congrArg Fin.val h; dsimp at hv; split_ifs at hv <;> omega,
                          Finset.mem_univ _⟩,
                        Fin.ext (by dsimp; split_ifs <;> omega)⟩
                  · intro j hj
                    have hne : j ≠ ⟨k - 1, by omega⟩ := (Finset.mem_erase.mp hj).1
                    have hjl : j.val ≠ k - 1 := fun e => hne (Fin.ext e)
                    by_cases hjr : j.val = r
                    · simp [growInsert, hlast, hi, hjr, hlt]
                    · simp [growInsert, hlast, hi, hjr, hjl, hlt]
                · -- i.val > r: col r is 0, col k-1 has M'[i-1, k-2], other cols j ≠ r have M'[i-1, j']
                  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨r, hr⟩ : Fin k))]
                  have hz : (growInsert hk2 r hr M' i ⟨r, hr⟩).val = 0 := by
                    simp [growInsert, hlast, hi, hlt]
                  rw [hz, zero_add]
                  refine Finset.sum_bij (fun j hj =>
                    ⟨if j.val < r then j.val else j.val - 1, by
                      have hne : j ≠ ⟨r, hr⟩ := (Finset.mem_erase.mp hj).1
                      have := j.isLt; split_ifs <;> omega⟩) ?_ ?_ ?_ ?_
                  · intro _ _; exact Finset.mem_univ _
                  · intro j₁ hj₁ j₂ hj₂ h
                    have h1 : j₁.val ≠ r := fun e => (Finset.mem_erase.mp hj₁).1 (Fin.ext e)
                    have h2 : j₂.val ≠ r := fun e => (Finset.mem_erase.mp hj₂).1 (Fin.ext e)
                    have hv := congrArg Fin.val h
                    dsimp at hv
                    apply Fin.ext; split_ifs at hv <;> omega
                  · intro j' _
                    refine ⟨⟨if j'.val < r then j'.val else j'.val + 1, by split_ifs <;> omega⟩,
                      Finset.mem_erase.mpr ⟨fun h => by
                        have hv := congrArg Fin.val h; dsimp at hv; split_ifs at hv <;> omega,
                        Finset.mem_univ _⟩,
                      Fin.ext (by dsimp; split_ifs <;> omega)⟩
                  · intro j hj
                    have hjr : j.val ≠ r := fun e => (Finset.mem_erase.mp hj).1 (Fin.ext e)
                    by_cases hjl : j.val = k - 1
                    · have hnr : k - 1 ≠ r := by omega
                      have hlt' : ¬ k - 1 < r := by omega
                      simp only [growInsert, hlast, hi, hjl, hlt, hnr, hlt', ↓reduceDIte, ↓reduceIte]
                      exact congrArg (fun x => (M' ⟨i.val - 1, by omega⟩ x).val) (Fin.ext (by dsimp; omega))
                    · simp [growInsert, hlast, hi, hjr, hjl, hlt]
            simp_rw [hrow]
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨r, hr⟩ : Fin k))]
            rw [dif_pos rfl, add_comm]
            congr 1
            refine Finset.sum_bij (fun i hi =>
              ⟨if i.val < r then i.val else i.val - 1, by
                have hne : i.val ≠ r := fun e => (Finset.mem_erase.mp hi).1 (Fin.ext e)
                have := i.isLt; split_ifs <;> omega⟩) ?_ ?_ ?_ ?_
            · intro _ _; exact Finset.mem_univ _
            · intro i₁ hi₁ i₂ hi₂ h
              have h1 : i₁.val ≠ r := fun e => (Finset.mem_erase.mp hi₁).1 (Fin.ext e)
              have h2 : i₂.val ≠ r := fun e => (Finset.mem_erase.mp hi₂).1 (Fin.ext e)
              have hv := congrArg Fin.val h; dsimp at hv
              apply Fin.ext; split_ifs at hv <;> omega
            · intro i' _
              refine ⟨⟨if i'.val < r then i'.val else i'.val + 1, by split_ifs <;> omega⟩,
                Finset.mem_erase.mpr ⟨fun h => by
                  have hv := congrArg Fin.val h; dsimp at hv; split_ifs at hv <;> omega,
                  Finset.mem_univ _⟩,
                Fin.ext (by dsimp; split_ifs <;> omega)⟩
            · intro i hi
              have hir : i.val ≠ r := fun e => (Finset.mem_erase.mp hi).1 (Fin.ext e)
              simp [hir]
        have hbij2 :
            ((Finset.range r).sigma (fun r' => FM_r (n + 1) (k - 1) r')).card =
              ((FM_r (n + 2) k r).filter (fun M => ¬ isSame M)).card := by
          refine Finset.card_bij (fun p _ => growInsert hk2 r hr p.2) ?_ ?_ ?_
          · intro p hp
            simp only [Finset.mem_sigma, Finset.mem_range, FM_r, FM, Finset.mem_filter,
              Finset.mem_univ, true_and] at hp
            rcases hp with ⟨hrp, hM, hmr⟩
            simp only [FM_r, FM, Finset.mem_filter, Finset.mem_univ, true_and, isSame]
            refine ⟨⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩, ?_⟩
            · -- upper triangular
              intro i j hji
              unfold growInsert
              by_cases hlast : r = k - 1
              · rw [dif_pos hlast]
                split_ifs with hi hj hjl
                · exact hM.1 ⟨i.val, hi⟩ ⟨j.val, hj⟩ hji
                · rfl
                · omega
                · rfl
              · rw [dif_neg hlast]
                have := i.isLt
                have := j.isLt
                split_ifs <;> first | rfl | omega | exact hM.1 _ _ (by show (if j.val < r then j.val else j.val - 1) < (if i.val < r then i.val else i.val - 1); split_ifs <;> omega)
            · -- row sums > 0
              intro i
              by_cases hlast : r = k - 1
              · by_cases hi : i.val < k - 1
                · obtain ⟨j', -, hj'⟩ := Finset.sum_pos_iff.1 (hM.2.1 ⟨i.val, hi⟩)
                  have hle := row_le_sum (growInsert hk2 r hr p.2) i ⟨j'.val, by omega⟩
                  have hv : (growInsert hk2 r hr p.2 i ⟨j'.val, by omega⟩).val = (p.2 ⟨i.val, hi⟩ j').val := by
                    simp [growInsert, hlast, hi, j'.isLt]
                  omega
                · have hle := row_le_sum (growInsert hk2 r hr p.2) i ⟨k - 1, by omega⟩
                  have hv : (growInsert hk2 r hr p.2 i ⟨k - 1, by omega⟩).val = 1 := by
                    simp [growInsert, hlast, hi]
                  omega
              · by_cases hi : i.val = r
                · have hle := row_le_sum (growInsert hk2 r hr p.2) i ⟨k - 1, by omega⟩
                  have hv : (growInsert hk2 r hr p.2 i ⟨k - 1, by omega⟩).val = 1 := by
                    simp [growInsert, hlast, hi]
                  omega
                · let i' : Fin (k - 1) := ⟨if i.val < r then i.val else i.val - 1, by split_ifs <;> omega⟩
                  obtain ⟨j', -, hj'⟩ := Finset.sum_pos_iff.1 (hM.2.1 i')
                  by_cases hlt : i.val < r
                  · by_cases hj'l : j'.val = k - 2
                    · have hle := row_le_sum (growInsert hk2 r hr p.2) i ⟨r, hr⟩
                      have hv : (growInsert hk2 r hr p.2 i ⟨r, hr⟩).val = (p.2 i' j').val := by
                        simp only [growInsert, hlast, hi, hlt, ↓reduceDIte]
                        exact congrArg₂ (fun a b => (p.2 a b).val)
                          (Fin.ext (by simp [i', hlt])) (Fin.ext hj'l.symm)
                      omega
                    · let j0 : Fin k := ⟨if j'.val < r then j'.val else j'.val + 1, by split_ifs <;> omega⟩
                      have hle := row_le_sum (growInsert hk2 r hr p.2) i j0
                      have hv : (growInsert hk2 r hr p.2 i j0).val = (p.2 i' j').val := by
                        have hj0r : j0.val ≠ r := by dsimp [j0]; split_ifs <;> omega
                        have hj0l : j0.val ≠ k - 1 := by dsimp [j0]; split_ifs <;> omega
                        simp only [growInsert, hlast, hi, hj0r, hj0l, ↓reduceDIte]
                        exact congrArg₂ (fun a b => (p.2 a b).val)
                          (Fin.ext (by simp [i', hlt])) (Fin.ext (by dsimp [j0]; split_ifs <;> omega))
                      omega
                  · let j0 : Fin k := ⟨if j'.val < r then j'.val else j'.val + 1, by split_ifs <;> omega⟩
                    have hle := row_le_sum (growInsert hk2 r hr p.2) i j0
                    have hv : (growInsert hk2 r hr p.2 i j0).val = (p.2 i' j').val := by
                      have hj0r : j0.val ≠ r := by dsimp [j0]; split_ifs <;> omega
                      by_cases hj0l : j0.val = k - 1
                      · have hj'l : j'.val = k - 2 := by dsimp [j0] at hj0l; split_ifs at hj0l <;> omega
                        have hnr : k - 1 ≠ r := by omega
                        simp only [growInsert, hlast, hi, hj0l, hnr, hlt, ↓reduceDIte]
                        apply congrArg₂ (fun a b => (p.2 a b).val)
                        · exact Fin.ext (by simp [i', hlt])
                        · exact Fin.ext hj'l.symm
                      · simp only [growInsert, hlast, hi, hj0r, hj0l, ↓reduceDIte]
                        exact congrArg₂ (fun a b => (p.2 a b).val)
                          (Fin.ext (by simp [i', hlt])) (Fin.ext (by dsimp [j0]; split_ifs <;> omega))
                    omega
            · -- col sums > 0
              intro j
              by_cases hlast : r = k - 1
              · by_cases hj : j.val < k - 1
                · obtain ⟨i', -, hi'⟩ := Finset.sum_pos_iff.1 (hM.2.2.1 ⟨j.val, hj⟩)
                  have hle := col_le_sum (growInsert hk2 r hr p.2) ⟨i'.val, by omega⟩ j
                  have hv : (growInsert hk2 r hr p.2 ⟨i'.val, by omega⟩ j).val = (p.2 i' ⟨j.val, hj⟩).val := by
                    simp [growInsert, hlast, hj, i'.isLt]
                  omega
                · have hle := col_le_sum (growInsert hk2 r hr p.2) ⟨k - 1, by omega⟩ j
                  have hjl : j.val = k - 1 := by have := j.isLt; omega
                  have hv : (growInsert hk2 r hr p.2 ⟨k - 1, by omega⟩ j).val = 1 := by
                    simp [growInsert, hlast, hjl]
                  omega
              · by_cases hjl : j.val = k - 1
                · have hle := col_le_sum (growInsert hk2 r hr p.2) ⟨r, hr⟩ j
                  have hv : (growInsert hk2 r hr p.2 ⟨r, hr⟩ j).val = 1 := by
                    simp [growInsert, hlast, hjl]
                  omega
                · by_cases hjr : j.val = r
                  · -- p.1 < r and p.2[p.1, k-2] > 0, so growInsert[p.1, r] = p.2[p.1, k-2] > 0!
                    have hle := col_le_sum (growInsert hk2 r hr p.2) ⟨p.1, by omega⟩ j
                    have hv : (growInsert hk2 r hr p.2 ⟨p.1, by omega⟩ j).val =
                        (p.2 ⟨p.1, by omega⟩ ⟨k - 2, by omega⟩).val := by
                      have hne : p.1 ≠ r := by omega
                      simp only [growInsert, hlast, hne, hjr, hrp, ↓reduceDIte]
                    have hpos := hmr.2.1
                    have heq : (⟨k - 1 - 1, by omega⟩ : Fin (k - 1)) = ⟨k - 2, by omega⟩ := Fin.ext (by dsimp; omega)
                    rw [heq] at hpos
                    omega
                  · let j' : Fin (k - 1) := ⟨if j.val < r then j.val else j.val - 1, by split_ifs <;> omega⟩
                    obtain ⟨i', -, hi'⟩ := Finset.sum_pos_iff.1 (hM.2.2.1 j')
                    let i0 : Fin k := ⟨if i'.val < r then i'.val else i'.val + 1, by split_ifs <;> omega⟩
                    have hle := col_le_sum (growInsert hk2 r hr p.2) i0 j
                    have hv : (growInsert hk2 r hr p.2 i0 j).val = (p.2 i' j').val := by
                      have hi0r : i0.val ≠ r := by dsimp [i0]; split_ifs <;> omega
                      simp only [growInsert, hlast, hi0r, hjr, hjl, ↓reduceDIte]
                      exact congrArg (fun x => (p.2 x j').val) (Fin.ext (by dsimp [i0]; split_ifs <;> omega))
                    omega
            · rw [hsum_grow p.2, hM.2.2.2]
            · -- HasMinRow
              refine ⟨hr, ?_, fun i hi => ?_⟩
              · unfold growInsert
                by_cases hlast : r = k - 1
                · simp [hlast]
                · simp [hlast]
              · unfold growInsert
                by_cases hlast : r = k - 1
                · have hi' : i.val < k - 1 := by omega
                  simp [hlast, hi']
                · have hne : i.val ≠ r := by omega
                  have hne2 : k - 1 ≠ r := by omega
                  simp [hlast, hne, hne2, hi]
            · -- ¬ isSame
              push_neg
              refine ⟨?_, fun j hjk => ?_⟩
              · unfold growInsert
                by_cases hlast : r = k - 1 <;> simp [hlast]
              · unfold growInsert
                by_cases hlast : r = k - 1
                · have hne : j.val ≠ k - 1 := by omega
                  simp [hlast, hne]
                · have hne : j.val ≠ k - 1 := by omega
                  simp [hlast, hne]
          · -- Injectivity of growInsert
            intro p₁ hp₁ p₂ hp₂ heq
            simp only [Finset.mem_sigma, Finset.mem_range, FM_r, FM, Finset.mem_filter,
              Finset.mem_univ, true_and] at hp₁ hp₂
            have hmat : p₁.2 = p₂.2 := by
              funext i j
              by_cases hlast : r = k - 1
              · have h := congrArg (fun f => (f ⟨i.val, by omega⟩ ⟨j.val, by omega⟩).val) heq
                simp only [growInsert, hlast, i.isLt, j.isLt, ↓reduceDIte] at h
                exact Fin.ext h
              · let i0 : Fin k := ⟨if i.val < r then i.val else i.val + 1, by split_ifs <;> omega⟩
                have hi0r : i0.val ≠ r := by dsimp [i0]; split_ifs <;> omega
                by_cases hjl : j.val = k - 2
                · by_cases hilt : i.val < r
                  · have h := congrArg (fun f => (f i0 ⟨r, hr⟩).val) heq
                    have hi0lt : i0.val < r := by dsimp [i0]; simp [hilt]
                    have hi0eq : i0.val = i.val := by dsimp [i0]; simp [hilt]
                    simp only [growInsert, hlast, hi0r, hi0lt, ↓reduceDIte] at h
                    have h1 : (⟨i0.val, by omega⟩ : Fin (k - 1)) = i := Fin.ext hi0eq
                    have h2 : (⟨k - 2, by omega⟩ : Fin (k - 1)) = j := Fin.ext hjl.symm
                    rw [h1, h2] at h
                    exact Fin.ext h
                  · have h := congrArg (fun f => (f i0 ⟨k - 1, by omega⟩).val) heq
                    have hi0lt : ¬ i0.val < r := by dsimp [i0]; simp [hilt]; omega
                    have hi0eq : i0.val - 1 = i.val := by dsimp [i0]; simp [hilt]
                    have hnr : k - 1 ≠ r := by omega
                    simp only [growInsert, hlast, hi0r, hnr, hi0lt, ↓reduceDIte] at h
                    have h1 : (⟨i0.val - 1, by omega⟩ : Fin (k - 1)) = i := Fin.ext hi0eq
                    have h2 : (⟨k - 2, by omega⟩ : Fin (k - 1)) = j := Fin.ext hjl.symm
                    rw [h1, h2] at h
                    exact Fin.ext h
                · let j0 : Fin k := ⟨if j.val < r then j.val else j.val + 1, by split_ifs <;> omega⟩
                  have hj0r : j0.val ≠ r := by dsimp [j0]; split_ifs <;> omega
                  have hj0l : j0.val ≠ k - 1 := by dsimp [j0]; split_ifs <;> omega
                  have h := congrArg (fun f => (f i0 j0).val) heq
                  simp only [growInsert, hlast, hi0r, hj0r, hj0l, ↓reduceDIte] at h
                  have h1 : (⟨if i0.val < r then i0.val else i0.val - 1, by split_ifs <;> omega⟩ : Fin (k - 1)) = i := by
                    apply Fin.ext; dsimp [i0]; split_ifs <;> omega
                  have h2 : (⟨if j0.val < r then j0.val else j0.val - 1, by split_ifs <;> omega⟩ : Fin (k - 1)) = j := by
                    apply Fin.ext; dsimp [j0]; split_ifs <;> omega
                  rw [h1, h2] at h
                  exact Fin.ext h
            have hr_eq : p₁.1 = p₂.1 := by
              obtain ⟨r0, _, huniq⟩ := exists_unique_minRow (by omega : 1 ≤ k - 1) hp₁.2.1
              have e1 := huniq p₁.1 ⟨by omega, hp₁.2.2⟩
              have e2 := huniq p₂.1 ⟨by omega, hmat ▸ hp₂.2.2⟩
              exact e1.trans e2.symm
            rcases p₁ with ⟨r₁, M₁⟩
            rcases p₂ with ⟨r₂, M₂⟩
            dsimp at hr_eq hmat
            subst hr_eq; subst hmat; rfl
          · -- Surjectivity onto S_grow
            intro M hM
            simp only [FM_r, FM, Finset.mem_filter, Finset.mem_univ, true_and, isSame] at hM
            rcases hM with ⟨⟨hFM, hmr⟩, hnsame⟩
            push_neg at hnsame
            have hMr1 : (M ⟨r, hr⟩ ⟨k - 1, by omega⟩).val = 1 := by
              have hpos := hmr.2.1
              have hle := hnsame.1
              omega
            have hMrow0 : ∀ j : Fin k, j.val < k - 1 → (M ⟨r, hr⟩ j).val = 0 := fun j hj => by
              have := hnsame.2 j hj; omega
            have hMle : ∀ i j : Fin k, (i, j) ≠ (⟨r, hr⟩, ⟨k - 1, by omega⟩) → (M i j).val ≤ n + 1 :=
              fun i j hne => entry_le hFM hne hmr.2.1
            let M' := growDelete hk2 r hr M
            have hM'val : ∀ i j : Fin (k - 1), (M' i j).val =
                if r = k - 1 then (M ⟨i.val, by omega⟩ ⟨j.val, by omega⟩).val
                else
                  let origI : Fin k := ⟨if i.val < r then i.val else i.val + 1, by split_ifs <;> omega⟩
                  if j.val = k - 2 then
                    if i.val < r then (M origI ⟨r, hr⟩).val else (M origI ⟨k - 1, by omega⟩).val
                  else
                    (M origI ⟨if j.val < r then j.val else j.val + 1, by split_ifs <;> omega⟩).val := by
              intro i j
              unfold M' growDelete
              by_cases hlast : r = k - 1
              · simp only [hlast, ↓reduceDIte, ↓reduceIte]
                exact Nat.min_eq_left (hMle _ _ (fun h => by have := congrArg (fun p => p.1.val) h; dsimp at this; have := i.isLt; omega))
              · by_cases hj : j.val = k - 2
                · by_cases hlt : i.val < r
                  · simp only [hlast, hj, hlt, ↓reduceDIte, ↓reduceIte]
                    exact Nat.min_eq_left (hMle _ _ (fun h => by have hv := congrArg (fun p => p.1.val) h; dsimp at hv; omega))
                  · simp only [hlast, hj, hlt, ↓reduceDIte, ↓reduceIte]
                    exact Nat.min_eq_left (hMle _ _ (fun h => by have hv := congrArg (fun p => p.1.val) h; dsimp at hv; omega))
                · simp only [hlast, hj, ↓reduceDIte, ↓reduceIte]
                  exact Nat.min_eq_left (hMle _ _ (fun h => by have hv := congrArg (fun p => p.1.val) h; dsimp at hv; split_ifs at hv <;> omega))
            have hins : growInsert hk2 r hr M' = M := by
              funext i j
              apply Fin.ext
              unfold growInsert
              by_cases hlast : r = k - 1
              · simp only [hlast, ↓reduceDIte]
                by_cases hi : i.val < k - 1
                · by_cases hj : j.val < k - 1
                  · simp only [hi, hj, ↓reduceDIte, hM'val, hlast, ↓reduceIte]
                  · simp only [hi, hj, ↓reduceDIte]
                    have hjl : j = ⟨k - 1, by omega⟩ := Fin.ext (by dsimp; have := j.isLt; omega)
                    rw [hjl]
                    exact (hmr.2.2 i (by omega)).symm
                · simp only [hi, ↓reduceDIte]
                  have hir : i = ⟨r, hr⟩ := Fin.ext (by dsimp; have := i.isLt; omega)
                  by_cases hjl : j.val = k - 1
                  · simp only [hjl, ↓reduceIte]
                    have hje : j = ⟨k - 1, by omega⟩ := Fin.ext hjl
                    rw [hir, hje, hMr1]
                  · simp only [hjl, ↓reduceIte]
                    rw [hir, hMrow0 j (by have := j.isLt; omega)]
              · simp only [hlast, ↓reduceDIte]
                by_cases hi : i.val = r
                · simp only [hi, ↓reduceDIte]
                  have hir : i = ⟨r, hr⟩ := Fin.ext hi
                  by_cases hjl : j.val = k - 1
                  · simp only [hjl, ↓reduceIte]
                    have hje : j = ⟨k - 1, by omega⟩ := Fin.ext hjl
                    rw [hir, hje, hMr1]
                  · simp only [hjl, ↓reduceIte]
                    rw [hir, hMrow0 j (by have := j.isLt; omega)]
                · simp only [hi, ↓reduceDIte]
                  by_cases hjr : j.val = r
                  · simp only [hjr, ↓reduceDIte]
                    by_cases hlt : i.val < r
                    · simp only [hlt, ↓reduceDIte, hM'val, hlast, ↓reduceIte]
                      exact congrArg₂ (fun a b => (M a b).val)
                        (Fin.ext (by simp [hlt])) (Fin.ext hjr.symm)
                    · simp only [hlt, ↓reduceDIte]
                      exact (hFM.1 i j (by show j.val < i.val; omega)).symm
                  · simp only [hjr, ↓reduceDIte]
                    by_cases hjl : j.val = k - 1
                    · simp only [hjl, ↓reduceDIte]
                      by_cases hlt : i.val < r
                      · simp only [hlt, ↓reduceDIte]
                        have hje : j = ⟨k - 1, by omega⟩ := Fin.ext hjl
                        rw [hje]
                        exact (hmr.2.2 i hlt).symm
                      · simp only [hlt, ↓reduceDIte, hM'val, hlast, ↓reduceIte]
                        have hlt' : ¬ i.val - 1 < r := by omega
                        simp only [hlt', ↓reduceIte]
                        exact congrArg₂ (fun a b => (M a b).val)
                          (Fin.ext (by dsimp; omega)) (Fin.ext hjl.symm)
                    · simp only [hjl, ↓reduceDIte, hM'val, hlast, ↓reduceIte]
                      have hne : (if j.val < r then j.val else j.val - 1) ≠ k - 2 := by
                        have := j.isLt; split_ifs <;> omega
                      simp only [hne, ↓reduceIte]
                      exact congrArg₂ (fun a b => (M a b).val)
                        (Fin.ext (by dsimp; split_ifs <;> omega))
                        (Fin.ext (by dsimp; split_ifs <;> omega))
            have hFM' : IsFM (n + 1) (k - 1) M' := by
              refine ⟨?_, ?_, ?_, ?_⟩
              · intro i j hji
                rw [hM'val i j]
                by_cases hlast : r = k - 1
                · simp only [hlast, ↓reduceIte]
                  exact hFM.1 _ _ hji
                · simp only [hlast, ↓reduceIte]
                  by_cases hj : j.val = k - 2
                  · have := i.isLt; omega
                  · simp only [hj, ↓reduceIte]
                    exact hFM.1 _ _ (by show (if j.val < r then j.val else j.val + 1) < (if i.val < r then i.val else i.val + 1); split_ifs <;> omega)
              · intro i
                by_cases hlast : r = k - 1
                · have hrow := hFM.2.1 ⟨i.val, by omega⟩
                  have hlast0 : (M ⟨i.val, by omega⟩ ⟨k - 1, by omega⟩).val = 0 :=
                    hmr.2.2 ⟨i.val, by omega⟩ (by show i.val < r; have := i.isLt; omega)
                  by_contra h0
                  have hsum0 : ∑ j : Fin (k - 1), (M' i j).val = 0 := by omega
                  have hall0 : ∀ j : Fin k, (M ⟨i.val, by omega⟩ j).val = 0 := by
                    intro j
                    by_cases hj : j.val < k - 1
                    · have h1 := (Finset.sum_eq_zero_iff.mp hsum0) ⟨j.val, hj⟩ (Finset.mem_univ _)
                      rw [hM'val, if_pos hlast] at h1; exact h1
                    · have hje : j = ⟨k - 1, by omega⟩ := Fin.ext (by dsimp; have := j.isLt; omega)
                      rw [hje]; exact hlast0
                  have : ∑ j : Fin k, (M ⟨i.val, by omega⟩ j).val = 0 :=
                    Finset.sum_eq_zero fun j _ => hall0 j
                  omega
                · let origI : Fin k := ⟨if i.val < r then i.val else i.val + 1, by split_ifs <;> omega⟩
                  obtain ⟨j, -, hj⟩ := Finset.sum_pos_iff.1 (hFM.2.1 origI)
                  by_cases hlt : i.val < r
                  · have hjne : j.val ≠ k - 1 := by
                      intro hjl
                      have hje : j = ⟨k - 1, by omega⟩ := Fin.ext hjl
                      rw [hje] at hj
                      have := hmr.2.2 origI (by dsimp [origI]; simp [hlt])
                      omega
                    by_cases hjr : j.val = r
                    · have hle := row_le_sum M' i ⟨k - 2, by omega⟩
                      rw [hM'val, if_neg hlast, if_pos rfl, if_pos hlt] at hle
                      have hje : (⟨r, hr⟩ : Fin k) = j := Fin.ext hjr.symm
                      rw [hje] at hle; dsimp only [origI] at hj; omega
                    · let j' : Fin (k - 1) := ⟨if j.val < r then j.val else j.val - 1, by split_ifs <;> omega⟩
                      have hle := row_le_sum M' i j'
                      have hj'ne : j'.val ≠ k - 2 := by dsimp [j']; have := j.isLt; split_ifs <;> omega
                      rw [hM'val, if_neg hlast, if_neg hj'ne] at hle
                      have hje : (⟨if j'.val < r then j'.val else j'.val + 1, by split_ifs <;> omega⟩ : Fin k) = j := by
                        apply Fin.ext; dsimp [j']; split_ifs <;> omega
                      rw [hje] at hle; dsimp only [origI] at hj; omega
                  · have hjne : j.val ≠ r := by
                      intro hjr
                      have := hFM.1 origI j (by show j.val < origI.val; dsimp [origI]; simp [hlt]; omega)
                      omega
                    by_cases hjl : j.val = k - 1
                    · have hle := row_le_sum M' i ⟨k - 2, by omega⟩
                      rw [hM'val, if_neg hlast, if_pos rfl, if_neg hlt] at hle
                      have hje : (⟨k - 1, by omega⟩ : Fin k) = j := Fin.ext hjl.symm
                      rw [hje] at hle; dsimp only [origI] at hj; omega
                    · let j' : Fin (k - 1) := ⟨if j.val < r then j.val else j.val - 1, by split_ifs <;> omega⟩
                      have hle := row_le_sum M' i j'
                      have hj'ne : j'.val ≠ k - 2 := by dsimp [j']; have := j.isLt; split_ifs <;> omega
                      rw [hM'val, if_neg hlast, if_neg hj'ne] at hle
                      have hje : (⟨if j'.val < r then j'.val else j'.val + 1, by split_ifs <;> omega⟩ : Fin k) = j := by
                        apply Fin.ext; dsimp [j']; split_ifs <;> omega
                      rw [hje] at hle; dsimp only [origI] at hj; omega
              · intro j
                by_cases hlast : r = k - 1
                · obtain ⟨i, -, hi⟩ := Finset.sum_pos_iff.1 (hFM.2.2.1 ⟨j.val, by omega⟩)
                  have hilt : i.val < k - 1 := by
                    by_contra hge
                    have hir : i = ⟨r, hr⟩ := Fin.ext (by dsimp; have := i.isLt; omega)
                    rw [hir] at hi
                    have := hMrow0 ⟨j.val, by omega⟩ j.isLt
                    omega
                  have hle := col_le_sum M' ⟨i.val, hilt⟩ j
                  rw [hM'val, if_pos hlast] at hle
                  have hie : (⟨i.val, by omega⟩ : Fin k) = i := Fin.ext rfl
                  rw [hie] at hle
                  omega
                · by_cases hjl : j.val = k - 2
                  · -- col r of M is nonzero, and all its entries have i < r (since upper-triangular & M[r, r] = 0)!
                    obtain ⟨i, -, hi⟩ := Finset.sum_pos_iff.1 (hFM.2.2.1 ⟨r, hr⟩)
                    have hilt : i.val < r := by
                      by_contra hge
                      by_cases hir : i.val = r
                      · have hie : i = ⟨r, hr⟩ := Fin.ext hir
                        rw [hie] at hi
                        have := hMrow0 ⟨r, hr⟩ (by omega)
                        omega
                      · have := hFM.1 i ⟨r, hr⟩ (by show r < i.val; omega)
                        omega
                    have hle := col_le_sum M' ⟨i.val, by omega⟩ j
                    rw [hM'val, if_neg hlast, if_pos hjl, if_pos hilt] at hle
                    simp only [hilt, ↓reduceIte] at hle
                    have hie : (⟨i.val, by omega⟩ : Fin k) = i := Fin.ext rfl
                    rw [hie] at hle; omega
                  · let origJ : Fin k := ⟨if j.val < r then j.val else j.val + 1, by split_ifs <;> omega⟩
                    obtain ⟨i, -, hi⟩ := Finset.sum_pos_iff.1 (hFM.2.2.1 origJ)
                    have hir : i.val ≠ r := by
                      intro heq
                      have hie : i = ⟨r, hr⟩ := Fin.ext heq
                      rw [hie] at hi
                      have horiglt : origJ.val < k - 1 := by dsimp [origJ]; split_ifs <;> omega
                      have := hMrow0 origJ horiglt
                      omega
                    let i' : Fin (k - 1) := ⟨if i.val < r then i.val else i.val - 1, by split_ifs <;> omega⟩
                    have hle := col_le_sum M' i' j
                    rw [hM'val, if_neg hlast, if_neg hjl] at hle
                    have hie : (⟨if i'.val < r then i'.val else i'.val + 1, by split_ifs <;> omega⟩ : Fin k) = i := by
                      apply Fin.ext; dsimp [i']; split_ifs <;> omega
                    rw [hie] at hle; dsimp only [origJ] at hi; omega
              · have := hsum_grow M'
                rw [hins, hFM.2.2.2] at this
                omega
            obtain ⟨r', ⟨hr'k, hmr'⟩, _⟩ := exists_unique_minRow (by omega : 1 ≤ k - 1) hFM'
            have hr'lt : r' < r := by
              by_cases hlast : r = k - 1
              · omega
              · -- col r of M is nonzero at some i < r, so M'[i, k-2] = M[i, r] > 0, hence r' ≤ i < r!
                obtain ⟨i, -, hi⟩ := Finset.sum_pos_iff.1 (hFM.2.2.1 ⟨r, hr⟩)
                have hilt : i.val < r := by
                  by_contra hge
                  by_cases hir : i.val = r
                  · have hie : i = ⟨r, hr⟩ := Fin.ext hir
                    rw [hie] at hi
                    have := hMrow0 ⟨r, hr⟩ (by omega)
                    omega
                  · have := hFM.1 i ⟨r, hr⟩ (by show r < i.val; omega)
                    omega
                have hpos : 0 < (M' ⟨i.val, by omega⟩ ⟨k - 1 - 1, by omega⟩).val := by
                  have hsub : k - 1 - 1 = k - 2 := by omega
                  rw [hM'val, if_neg hlast, if_pos hsub, if_pos hilt]
                  simp only [hilt, ↓reduceIte]
                  have hie : (⟨i.val, by omega⟩ : Fin k) = i := Fin.ext rfl
                  rw [hie]; exact hi
                by_contra hge
                have := hmr'.2.2 ⟨i.val, by omega⟩ (by show i.val < r'; omega)
                omega
            refine ⟨⟨r', M'⟩, ?_, hins⟩
            simp only [Finset.mem_sigma, Finset.mem_range, FM_r, FM, Finset.mem_filter,
              Finset.mem_univ, true_and]
            exact ⟨hr'lt, hFM', hmr'⟩
        rw [← hbij2, Finset.card_sigma]
        refine Finset.sum_congr rfl fun r' hr' => ?_
        rw [Finset.mem_range] at hr'
        exact card_FM_r_eq_numFM (n + 1) (k - 1) r' (by omega) (by omega) (by omega)

-- ============================================================================
-- Part 4: Quotient (intervalOrderSetoid n) ≃ Σ k : Fin n, FM n (k.val + 1)
-- ============================================================================

private lemma io_rev {n : ℕ} {r : Fin n → Fin n → Prop} (hr : IsIntervalOrder r) :
    IsIntervalOrder (fun a b => r b a) :=
  ⟨hr.1, fun a b c h1 h2 => hr.2.1 c b a h2 h1, fun a b c d h1 h2 => (hr.2.2 b a d c h1 h2).symm⟩

private lemma io_pred_total {n : ℕ} {r : Fin n → Fin n → Prop} (hr : IsIntervalOrder r)
    (x y : Fin n) :
    (Finset.univ.filter fun z => r z x) ⊆ (Finset.univ.filter fun z => r z y) ∨
    (Finset.univ.filter fun z => r z y) ⊆ (Finset.univ.filter fun z => r z x) := by
  by_contra h
  simp only [not_or, Finset.not_subset, Finset.mem_filter, Finset.mem_univ, true_and] at h
  obtain ⟨⟨a, ha1, ha2⟩, c, hc1, hc2⟩ := h
  exact (hr.2.2 a x c y ha1 hc1).elim ha2 hc2

private lemma io_has_minimal {n : ℕ} (hn : 1 ≤ n) {r : Fin n → Fin n → Prop} (hr : IsIntervalOrder r) :
    ∃ x : Fin n, ∀ y : Fin n, ¬ r y x := by
  have : IsTrans (Fin n) r := ⟨hr.2.1⟩
  have : Std.Irrefl r := ⟨hr.1⟩
  obtain ⟨x, -, hx⟩ := (Finite.wellFounded_of_trans_of_irrefl r).has_min Set.univ ⟨⟨0, hn⟩, trivial⟩
  exact ⟨x, fun y => hx y trivial⟩

private noncomputable def ioPreds {n : ℕ} (r : Fin n → Fin n → Prop) (x : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun y => r y x

private noncomputable def ioSuccs {n : ℕ} (r : Fin n → Fin n → Prop) (x : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun y => r x y

private noncomputable def ioDIdx {n : ℕ} (r : Fin n → Fin n → Prop) (x : Fin n) : ℕ :=
  ((Finset.univ.image (ioPreds r)).filter fun S => S ⊂ ioPreds r x).card

private noncomputable def ioUIdx {n : ℕ} (r : Fin n → Fin n → Prop) (x : Fin n) : ℕ :=
  ((Finset.univ.image (ioSuccs r)).filter fun S => ioSuccs r x ⊂ S).card

private noncomputable def ioK {n : ℕ} (r : Fin n → Fin n → Prop) : ℕ :=
  (Finset.univ.image (ioPreds r)).card

private lemma ioDIdx_lt_ioK {n : ℕ} (r : Fin n → Fin n → Prop) (x : Fin n) :
    ioDIdx r x < ioK r :=
  Finset.card_lt_card (Finset.filter_ssubset.2 ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ x), ssubset_irrefl _⟩)

private lemma ioUIdx_lt {n : ℕ} (r : Fin n → Fin n → Prop) (x : Fin n) :
    ioUIdx r x < (Finset.univ.image (ioSuccs r)).card :=
  Finset.card_lt_card (Finset.filter_ssubset.2 ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ x), ssubset_irrefl _⟩)

private lemma ioDIdx_lt_iff {n : ℕ} {r : Fin n → Fin n → Prop} (hr : IsIntervalOrder r) (x y : Fin n) :
    ioDIdx r x < ioDIdx r y ↔ ioPreds r x ⊂ ioPreds r y := by
  refine ⟨fun hlt => ?_, fun hssub => Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
    ⟨fun S hS => ?_, fun heq => ?_⟩)⟩
  · rcases io_pred_total hr x y with hsub | hsub
    · exact Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq => by simp [ioDIdx, heq] at hlt⟩
    · exact absurd hlt (not_lt.2 (Finset.card_le_card fun S hS => by
        simp only [Finset.mem_filter] at hS ⊢
        exact ⟨hS.1, ssubset_of_ssubset_of_subset hS.2 hsub⟩))
  · simp only [Finset.mem_filter] at hS ⊢
    exact ⟨hS.1, hS.2.trans hssub⟩
  · have hmem : ioPreds r x ∈ (Finset.univ.image (ioPreds r)).filter fun S => S ⊂ ioPreds r y :=
      Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ x), hssub⟩
    rw [← heq, Finset.mem_filter] at hmem
    exact ssubset_irrefl _ hmem.2

private lemma ioUIdx_lt_iff {n : ℕ} {r : Fin n → Fin n → Prop} (hr : IsIntervalOrder r) (x y : Fin n) :
    ioUIdx r x < ioUIdx r y ↔ ioSuccs r y ⊂ ioSuccs r x := by
  refine ⟨fun hlt => ?_, fun hssub => Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
    ⟨fun S hS => ?_, fun heq => ?_⟩)⟩
  · rcases io_pred_total (io_rev hr) x y with hsub | hsub
    · exact absurd hlt (not_lt.2 (Finset.card_le_card fun S hS => by
        simp only [Finset.mem_filter] at hS ⊢
        exact ⟨hS.1, ssubset_of_subset_of_ssubset hsub hS.2⟩))
    · exact Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq => by simp [ioUIdx, heq] at hlt⟩
  · simp only [Finset.mem_filter] at hS ⊢
    exact ⟨hS.1, hssub.trans hS.2⟩
  · have hmem : ioSuccs r x ∈ (Finset.univ.image (ioSuccs r)).filter fun S => ioSuccs r y ⊂ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ x), hssub⟩
    rw [← heq, Finset.mem_filter] at hmem
    exact ssubset_irrefl _ hmem.2

private lemma ioDIdx_eq_iff {n : ℕ} {r : Fin n → Fin n → Prop} (hr : IsIntervalOrder r) (x y : Fin n) :
    ioDIdx r x = ioDIdx r y ↔ ioPreds r x = ioPreds r y := by
  refine ⟨fun heq => ?_, fun h => by unfold ioDIdx; rw [h]⟩
  by_contra hne
  rcases io_pred_total hr x y with hsub | hsub
  · exact ((ioDIdx_lt_iff hr x y).mpr (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩)).ne heq
  · exact ((ioDIdx_lt_iff hr y x).mpr (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, Ne.symm hne⟩)).ne' heq

private lemma ioUIdx_eq_iff {n : ℕ} {r : Fin n → Fin n → Prop} (hr : IsIntervalOrder r) (x y : Fin n) :
    ioUIdx r x = ioUIdx r y ↔ ioSuccs r x = ioSuccs r y := by
  refine ⟨fun heq => ?_, fun h => by unfold ioUIdx; rw [h]⟩
  by_contra hne
  rcases io_pred_total (io_rev hr) x y with hsub | hsub
  · exact ((ioUIdx_lt_iff hr y x).mpr (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩)).ne' heq
  · exact ((ioUIdx_lt_iff hr x y).mpr (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, Ne.symm hne⟩)).ne heq

private lemma idx_surj {n : ℕ} {β : Type*} [DecidableEq β] (f : Fin n → β) (g : Fin n → ℕ)
    (hg : ∀ x y, g x = g y ↔ f x = f y) (hlt : ∀ x, g x < (Finset.univ.image f).card)
    (i : ℕ) (hi : i < (Finset.univ.image f).card) : ∃ x : Fin n, g x = i := by
  let φ : β → ℕ := fun S => if h : ∃ x, f x = S then g h.choose else 0
  have hφ : ∀ x, φ (f x) = g x := fun x => by
    have h : ∃ y, f y = f x := ⟨x, rfl⟩
    simp only [φ, dif_pos h]; exact (hg _ _).2 h.choose_spec
  have h2 : (Finset.univ.image g).card = (Finset.univ.image f).card := by
    rw [show Finset.univ.image g = (Finset.univ.image f).image φ by
      rw [Finset.image_image]; exact Finset.image_congr fun x _ => (hφ x).symm,
      Finset.card_image_of_injOn]
    intro a ha b hb h
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hb
    exact (hg x y).1 (by simpa [hφ] using h)
  have h3 : Finset.univ.image g = Finset.range (Finset.univ.image f).card :=
    Finset.eq_of_subset_of_card_le (fun d hd => by
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hd; exact Finset.mem_range.2 (hlt x))
      (by rw [h2, Finset.card_range])
  obtain ⟨x, -, hx⟩ := Finset.mem_image.1 (h3 ▸ Finset.mem_range.2 hi)
  exact ⟨x, hx⟩

private lemma ioUIdx_surj {n : ℕ} {r : Fin n → Fin n → Prop} (hr : IsIntervalOrder r)
    (j : ℕ) (hj : j < (Finset.univ.image (ioSuccs r)).card) : ∃ x : Fin n, ioUIdx r x = j :=
  idx_surj _ _ (ioUIdx_eq_iff hr) (ioUIdx_lt r) j hj

private noncomputable def ioCut {n : ℕ} (r : Fin n → Fin n → Prop) (a : Fin n) : ℕ :=
  if h : (ioSuccs r a).Nonempty then ((ioSuccs r a).image (ioDIdx r)).min' (h.image _) else ioK r

private lemma ioCut_spec {n : ℕ} (hn : 1 ≤ n) {r : Fin n → Fin n → Prop} (hr : IsIntervalOrder r) :
    (∀ a, ioCut r a ≤ ioK r) ∧ (∀ a₁ a₂, ioUIdx r a₁ < ioUIdx r a₂ → ioCut r a₁ < ioCut r a₂) ∧
    ∀ a, ioUIdx r a + 1 ≤ ioCut r a := by
  have hle : ∀ a, ioCut r a ≤ ioK r := fun a => by
    unfold ioCut; split_ifs with hne
    · obtain ⟨b, -, hdb⟩ := Finset.mem_image.mp (Finset.min'_mem _ (hne.image (ioDIdx r)))
      exact hdb ▸ (ioDIdx_lt_ioK r b).le
    · rfl
  have hmono : ∀ a₁ a₂, ioUIdx r a₁ < ioUIdx r a₂ → ioCut r a₁ < ioCut r a₂ := by
    intro a₁ a₂ hlt
    obtain ⟨b, hb1, hb2⟩ := Finset.exists_of_ssubset ((ioUIdx_lt_iff hr a₁ a₂).mp hlt)
    have hle1 : ioCut r a₁ ≤ ioDIdx r b := by
      unfold ioCut; rw [dif_pos ⟨b, hb1⟩]; exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hb1)
    by_cases hne2 : (ioSuccs r a₂).Nonempty
    · obtain ⟨b₂, hb₂, hdb₂⟩ := Finset.mem_image.mp (Finset.min'_mem _ (hne2.image (ioDIdx r)))
      have hcut2 : ioCut r a₂ = ioDIdx r b₂ := by unfold ioCut; rw [dif_pos hne2, hdb₂]
      have ha2 : a₂ ∈ ioPreds r b₂ := by simpa [ioPreds, ioSuccs] using hb₂
      have hna2 : a₂ ∉ ioPreds r b := by simpa [ioPreds, ioSuccs] using hb2
      have := (ioDIdx_lt_iff hr b b₂).mpr ((Finset.ssubset_iff_of_subset
        ((io_pred_total hr b b₂).resolve_right fun h => hna2 (h ha2))).2 ⟨a₂, ha2, hna2⟩)
      omega
    · have : ioCut r a₂ = ioK r := by unfold ioCut; rw [dif_neg hne2]
      have := ioDIdx_lt_ioK r b
      omega
  have hpos : ∀ a, 1 ≤ ioCut r a := fun a => by
    unfold ioCut; split_ifs with hne
    · obtain ⟨b, hb, hdb⟩ := Finset.mem_image.mp (Finset.min'_mem _ (hne.image (ioDIdx r)))
      obtain ⟨x0, hx0⟩ := io_has_minimal hn hr
      have h0 : ioPreds r x0 = ∅ := by simpa [ioPreds, Finset.filter_eq_empty_iff] using hx0
      have := (ioDIdx_lt_iff hr x0 b).mpr (by
        rw [h0, Finset.empty_ssubset]; exact ⟨a, by simpa [ioPreds, ioSuccs] using hb⟩)
      omega
    · exact Finset.card_pos.2 ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ ⟨0, hn⟩)⟩
  refine ⟨hle, hmono, fun a => ?_⟩
  suffices ∀ j a, ioUIdx r a = j → j + 1 ≤ ioCut r a from this _ a rfl
  intro j
  induction j with
  | zero => exact fun a _ => hpos a
  | succ j ih =>
    intro a ha
    obtain ⟨y, hy⟩ := ioUIdx_surj hr j (by have := ioUIdx_lt r a; omega)
    have := hmono y a (by omega); have := ih y hy; omega

private lemma io_kU_eq_kD {n : ℕ} (hn : 1 ≤ n) {r : Fin n → Fin n → Prop} (hr : IsIntervalOrder r) :
    (Finset.univ.image (ioSuccs r)).card = ioK r := by
  have key : ∀ {r : Fin n → Fin n → Prop}, IsIntervalOrder r →
      (Finset.univ.image (ioSuccs r)).card ≤ ioK r := fun {r} hr => by
    obtain ⟨x, hx⟩ := ioUIdx_surj hr _ (Nat.sub_one_lt_of_lt (ioUIdx_lt r ⟨0, hn⟩))
    have := (ioCut_spec hn hr).1 x; have := (ioCut_spec hn hr).2.2 x; omega
  exact le_antisymm (key hr) (key (io_rev hr))

private lemma io_rel_iff_idx {n : ℕ} (hn : 1 ≤ n) {r : Fin n → Fin n → Prop} (hr : IsIntervalOrder r)
    (a b : Fin n) : r a b ↔ ioUIdx r a < ioDIdx r b := by
  obtain ⟨hle, hmono, hlo⟩ := ioCut_spec hn hr
  have hk := io_kU_eq_kD hn hr
  have hcut : ∀ x, ioCut r x = ioUIdx r x + 1 := by
    suffices ∀ d x, ioK r - 1 - ioUIdx r x = d → ioCut r x ≤ ioUIdx r x + 1 from
      fun x => le_antisymm (this _ x rfl) (hlo x)
    intro d
    induction d with
    | zero => intro x hd; have := hle x; have := ioUIdx_lt r x; omega
    | succ d ih =>
      intro x hd
      obtain ⟨y, hy⟩ := ioUIdx_surj hr (ioUIdx r x + 1) (by have := ioUIdx_lt r x; omega)
      have := ih y (by omega); have := hmono x y (by omega); omega
  rw [← Nat.add_one_le_iff, ← hcut a]
  unfold ioCut
  constructor
  · intro hab
    have hb : b ∈ ioSuccs r a := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩
    rw [dif_pos ⟨b, hb⟩]
    exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hb)
  · split_ifs with hne
    · intro hle'
      obtain ⟨y, hy, hdy⟩ := Finset.mem_image.mp (Finset.min'_mem _ (hne.image (ioDIdx r)))
      rw [← hdy] at hle'
      have hsub : ioPreds r y ⊆ ioPreds r b := by
        rcases lt_or_eq_of_le hle' with hlt | heq
        · exact ((ioDIdx_lt_iff hr y b).mp hlt).subset
        · exact ((ioDIdx_eq_iff hr y b).mp heq).subset
      simpa [ioPreds] using hsub (by simpa [ioPreds, ioSuccs] using hy : a ∈ ioPreds r y)
    · intro h; have := ioDIdx_lt_ioK r b; omega

private lemma ioUIdx_lt_ioK {n : ℕ} (hn : 1 ≤ n) {r : Fin n → Fin n → Prop} (hr : IsIntervalOrder r)
    (x : Fin n) : ioUIdx r x < ioK r :=
  io_kU_eq_kD hn hr ▸ ioUIdx_lt r x

private noncomputable def ioToFM {n : ℕ} (hn : 1 ≤ n)
    (r : { r : Fin n → Fin n → Prop // IsIntervalOrder r }) :
    Σ k : Fin n, FM n (k.val + 1) := by
  have hkpos : 1 ≤ ioK r.val := by
    unfold ioK
    exact Finset.card_pos.mpr ⟨ioPreds r.val ⟨0, by omega⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  have hkle : ioK r.val ≤ n := by
    unfold ioK
    exact (Finset.card_image_le).trans (by simp)
  let k0 : Fin n := ⟨ioK r.val - 1, by omega⟩
  have hk0 : k0.val + 1 = ioK r.val := by dsimp [k0]; omega
  have hux_lt : ∀ x : Fin n, ioUIdx r.val x < k0.val + 1 := fun x => hk0 ▸ ioUIdx_lt_ioK hn r.prop x
  let M : Mat n (k0.val + 1) := fun i j =>
    ⟨(Finset.univ.filter fun x : Fin n => ioDIdx r.val x = i.val ∧ ioUIdx r.val x = j.val).card, by
      have : (Finset.univ.filter fun x : Fin n => ioDIdx r.val x = i.val ∧ ioUIdx r.val x = j.val).card ≤ n := by
        calc _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
        _ = n := by simp
      omega⟩
  refine ⟨k0, ⟨M, ?_⟩⟩
  simp only [FM, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j hji
    show (Finset.univ.filter fun x : Fin n => ioDIdx r.val x = i.val ∧ ioUIdx r.val x = j.val).card = 0
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    have hlt : ioUIdx r.val x < ioDIdx r.val x := by rw [hx.1, hx.2]; exact hji
    exact r.prop.1 x ((io_rel_iff_idx hn r.prop x x).mpr hlt)
  · intro i
    obtain ⟨x, hx⟩ := idx_surj _ _ (ioDIdx_eq_iff r.prop) (ioDIdx_lt_ioK r.val) i.val (by unfold ioK at hk0; omega)
    have hle := row_le_sum M i ⟨ioUIdx r.val x, hux_lt x⟩
    have hpos : 0 < (M i ⟨ioUIdx r.val x, hux_lt x⟩).val :=
      Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx, rfl⟩⟩
    omega
  · intro j
    obtain ⟨x, hx⟩ := ioUIdx_surj r.prop j.val (by rw [io_kU_eq_kD hn r.prop]; omega)
    have hdx : ioDIdx r.val x < k0.val + 1 := by rw [hk0]; exact ioDIdx_lt_ioK r.val x
    have hle := col_le_sum M ⟨ioDIdx r.val x, hdx⟩ j
    have hpos : 0 < (M ⟨ioDIdx r.val x, hdx⟩ j).val :=
      Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, hx⟩⟩
    omega
  · -- Total sum = n by fiberwise counting of (ioDIdx, ioUIdx)
    let g : Fin n → Fin (k0.val + 1) × Fin (k0.val + 1) :=
      fun x => (⟨ioDIdx r.val x, by rw [hk0]; exact ioDIdx_lt_ioK r.val x⟩, ⟨ioUIdx r.val x, hux_lt x⟩)
    have hprod : ∑ i : Fin (k0.val + 1), ∑ j : Fin (k0.val + 1), (M i j).val =
        ∑ p : Fin (k0.val + 1) × Fin (k0.val + 1), (M p.1 p.2).val :=
      (Fintype.sum_prod_type (fun p : Fin (k0.val + 1) × Fin (k0.val + 1) => (M p.1 p.2).val)).symm
    rw [hprod]
    have hfib : ∑ p : Fin (k0.val + 1) × Fin (k0.val + 1), (M p.1 p.2).val =
        ∑ p ∈ (Finset.univ : Finset (Fin (k0.val + 1) × Fin (k0.val + 1))),
          ((Finset.univ : Finset (Fin n)).filter fun x => g x = p).card := by
      refine Finset.sum_congr rfl fun p _ => ?_
      change (Finset.univ.filter fun x : Fin n => ioDIdx r.val x = p.1.val ∧ ioUIdx r.val x = p.2.val).card = _
      congr 1; ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, g, Prod.ext_iff, Fin.ext_iff]
    rw [hfib, Finset.sum_card_fiberwise_eq_card_filter]
    simp

private lemma sigma_FM_ext {n : ℕ} {a b : Σ k : Fin n, FM n (k.val + 1)}
    (hk : a.1.val = b.1.val)
    (hmat : ∀ (i j : ℕ) (hi₁ : i < a.1.val + 1) (hj₁ : j < a.1.val + 1)
      (hi₂ : i < b.1.val + 1) (hj₂ : j < b.1.val + 1),
      (a.2.val ⟨i, hi₁⟩ ⟨j, hj₁⟩).val = (b.2.val ⟨i, hi₂⟩ ⟨j, hj₂⟩).val) :
    a = b := by
  rcases a with ⟨k₁, ⟨M₁, hM₁⟩⟩
  rcases b with ⟨k₂, ⟨M₂, hM₂⟩⟩
  dsimp at hk hmat
  have hk' : k₁ = k₂ := Fin.ext hk
  subst hk'
  congr 1
  apply Subtype.ext
  funext i j
  exact Fin.ext (hmat i.val j.val i.isLt j.isLt i.isLt j.isLt)

private lemma ioToFM_eq_of_rel {n : ℕ} (hn : 1 ≤ n)
    {r₁ r₂ : { r : Fin n → Fin n → Prop // IsIntervalOrder r }}
    (heq : (intervalOrderSetoid n).r r₁ r₂) : ioToFM hn r₁ = ioToFM hn r₂ := by
  rcases heq with ⟨e, he⟩
  have hD : ∀ x : Fin n, ioPreds r₂.val (e x) = (ioPreds r₁.val x).image e := by
    intro x; ext y
    simp only [ioPreds, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro h; exact ⟨e.symm y, (he (e.symm y) x).mpr (by simpa using h), by simp⟩
    · rintro ⟨z, hz, rfl⟩; exact (he z x).mp hz
  have hU : ∀ x : Fin n, ioSuccs r₂.val (e x) = (ioSuccs r₁.val x).image e := by
    intro x; ext y
    simp only [ioSuccs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro h; exact ⟨e.symm y, (he x (e.symm y)).mpr (by simpa using h), by simp⟩
    · rintro ⟨z, hz, rfl⟩; exact (he x z).mp hz
  have himgD : Finset.univ.image (ioPreds r₂.val) = (Finset.univ.image (ioPreds r₁.val)).image (fun S => S.image e) := by
    ext S; simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨y, rfl⟩; exact ⟨ioPreds r₁.val (e.symm y), ⟨e.symm y, rfl⟩, by rw [← hD, Equiv.apply_symm_apply]⟩
    · rintro ⟨T, ⟨x, rfl⟩, rfl⟩; exact ⟨e x, hD x⟩
  have himgU : Finset.univ.image (ioSuccs r₂.val) = (Finset.univ.image (ioSuccs r₁.val)).image (fun S => S.image e) := by
    ext S; simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨y, rfl⟩; exact ⟨ioSuccs r₁.val (e.symm y), ⟨e.symm y, rfl⟩, by rw [← hU, Equiv.apply_symm_apply]⟩
    · rintro ⟨T, ⟨x, rfl⟩, rfl⟩; exact ⟨e x, hU x⟩
  have hinjImg : Function.Injective (fun S : Finset (Fin n) => S.image e) := by
    intro S₁ S₂ h
    ext x
    have := Finset.ext_iff.mp h (e x)
    simp only [Finset.mem_image, e.injective.eq_iff, exists_eq_right] at this
    exact this
  have hK : ioK r₂.val = ioK r₁.val := by
    unfold ioK; rw [himgD, Finset.card_image_of_injective _ hinjImg]
  have hDidx : ∀ x, ioDIdx r₂.val (e x) = ioDIdx r₁.val x := by
    intro x
    unfold ioDIdx
    rw [himgD, hD x]
    have hfilt : ((Finset.univ.image (ioPreds r₁.val)).image (fun S => S.image e)).filter (fun S => S ⊂ (ioPreds r₁.val x).image e) =
        ((Finset.univ.image (ioPreds r₁.val)).filter (fun S => S ⊂ ioPreds r₁.val x)).image (fun S => S.image e) := by
      ext S; simp only [Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨⟨T, hT, rfl⟩, hss⟩
        refine ⟨T, ⟨hT, ?_⟩, rfl⟩
        rw [Finset.ssubset_iff_subset_ne] at hss ⊢
        refine ⟨fun z hz => ?_, fun h => hss.2 (by rw [h])⟩
        have := hss.1 (Finset.mem_image_of_mem e hz)
        simpa [e.injective.eq_iff] using this
      · rintro ⟨T, ⟨hT, hss⟩, rfl⟩
        refine ⟨⟨T, hT, rfl⟩, ?_⟩
        rw [Finset.ssubset_iff_subset_ne] at hss ⊢
        exact ⟨Finset.image_subset_image hss.1, fun h => hss.2 (hinjImg h)⟩
    rw [hfilt, Finset.card_image_of_injective _ hinjImg]
  have hUidx : ∀ x, ioUIdx r₂.val (e x) = ioUIdx r₁.val x := by
    intro x
    unfold ioUIdx
    rw [himgU, hU x]
    have hfilt : ((Finset.univ.image (ioSuccs r₁.val)).image (fun S => S.image e)).filter (fun S => (ioSuccs r₁.val x).image e ⊂ S) =
        ((Finset.univ.image (ioSuccs r₁.val)).filter (fun S => ioSuccs r₁.val x ⊂ S)).image (fun S => S.image e) := by
      ext S; simp only [Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨⟨T, hT, rfl⟩, hss⟩
        refine ⟨T, ⟨hT, ?_⟩, rfl⟩
        rw [Finset.ssubset_iff_subset_ne] at hss ⊢
        refine ⟨fun z hz => ?_, fun h => hss.2 (by rw [h])⟩
        have := hss.1 (Finset.mem_image_of_mem e hz)
        simpa [e.injective.eq_iff] using this
      · rintro ⟨T, ⟨hT, hss⟩, rfl⟩
        refine ⟨⟨T, hT, rfl⟩, ?_⟩
        rw [Finset.ssubset_iff_subset_ne] at hss ⊢
        exact ⟨Finset.image_subset_image hss.1, fun h => hss.2 (hinjImg h)⟩
    rw [hfilt, Finset.card_image_of_injective _ hinjImg]
  -- Now compare ioToFM hn r₁ and ioToFM hn r₂
  have hcard_eq : ∀ i j : ℕ,
      (Finset.univ.filter fun x : Fin n => ioDIdx r₁.val x = i ∧ ioUIdx r₁.val x = j).card =
      (Finset.univ.filter fun x : Fin n => ioDIdx r₂.val x = i ∧ ioUIdx r₂.val x = j).card := by
    intro i j
    refine Finset.card_bij (fun x _ => e x) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      rw [hDidx, hUidx]; exact hx
    · intro x₁ _ x₂ _ h; exact e.injective h
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      refine ⟨e.symm y, ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← hDidx, ← hUidx, Equiv.apply_symm_apply]; exact hy
  refine sigma_FM_ext (by dsimp [ioToFM]; omega) (fun i j _ _ _ _ => ?_)
  exact hcard_eq i j

private lemma fishburn_eq_sum_FM (n : ℕ) (hn : 1 ≤ n) :
    fishburn n = ∑ k ∈ Finset.Icc 1 n, (FM n k).card := by
  unfold fishburn
  let f : Quotient (intervalOrderSetoid n) → Σ k : Fin n, FM n (k.val + 1) :=
    Quotient.lift (ioToFM hn) (fun _ _ h => ioToFM_eq_of_rel hn h)
  have hf_bij : Function.Bijective f := by
    constructor
    · -- Injective
      intro q₁ q₂ h
      induction q₁ using Quotient.ind with
      | _ r₁ =>
        induction q₂ using Quotient.ind with
        | _ r₂ =>
          apply Quotient.sound
          change ioToFM hn r₁ = ioToFM hn r₂ at h
          have hk : ioK r₁.val = ioK r₂.val := by
            have h1 := congrArg (fun s => s.1.val) h
            dsimp [ioToFM] at h1
            have hp1 : 1 ≤ ioK r₁.val := Finset.card_pos.mpr ⟨ioPreds r₁.val ⟨0, by omega⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
            have hp2 : 1 ≤ ioK r₂.val := Finset.card_pos.mpr ⟨ioPreds r₂.val ⟨0, by omega⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
            omega
          have hfib_card : ∀ i j : ℕ,
              (Finset.univ.filter fun x : Fin n => ioDIdx r₁.val x = i ∧ ioUIdx r₁.val x = j).card =
              (Finset.univ.filter fun x : Fin n => ioDIdx r₂.val x = i ∧ ioUIdx r₂.val x = j).card := by
            intro i j
            by_cases hij : i < ioK r₁.val ∧ j < ioK r₁.val
            · have hp1 : 1 ≤ ioK r₁.val := by omega
              have hle1 : ioK r₁.val ≤ n := (Finset.card_image_le).trans (by simp)
              -- Extract entry (i, j) from h
              unfold ioToFM at h
              generalize_proofs p1 p2 p3 p4 at h
              have hval : ∀ (k₁ k₂ : Fin n) (M₁ : FM n (k₁.val + 1)) (M₂ : FM n (k₂.val + 1)),
                  (⟨k₁, M₁⟩ : Σ k : Fin n, FM n (k.val + 1)) = ⟨k₂, M₂⟩ →
                  ∀ (hi₁ : i < k₁.val + 1) (hj₁ : j < k₁.val + 1)
                    (hi₂ : i < k₂.val + 1) (hj₂ : j < k₂.val + 1),
                    (M₁.val ⟨i, hi₁⟩ ⟨j, hj₁⟩).val = (M₂.val ⟨i, hi₂⟩ ⟨j, hj₂⟩).val := by
                intro k₁ k₂ M₁ M₂ heq
                have hk' : k₁ = k₂ := congrArg Sigma.fst heq
                subst hk'
                have hM' : M₁ = M₂ := eq_of_heq (Sigma.ext_iff.mp heq).2
                subst hM'
                intro hi₁ hj₁ hi₂ hj₂
                rfl
              exact hval _ _ _ _ h (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
            · have h0 : ∀ r' : {r : Fin n → Fin n → Prop // IsIntervalOrder r}, ioK r'.val = ioK r₁.val →
                  (Finset.univ.filter fun x : Fin n => ioDIdx r'.val x = i ∧ ioUIdx r'.val x = j).card = 0 :=
                fun r' hr' => Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun x _ hx => hij (by
                  have := ioDIdx_lt_ioK r'.val x; have := ioUIdx_lt_ioK hn r'.prop x; omega))
              rw [h0 r₁ rfl, h0 r₂ hk.symm]
          -- Glue fiber bijections into a permutation e : Equiv.Perm (Fin n)
          let fib1 (p : ℕ × ℕ) := {x : Fin n // ioDIdx r₁.val x = p.1 ∧ ioUIdx r₁.val x = p.2}
          let fib2 (p : ℕ × ℕ) := {x : Fin n // ioDIdx r₂.val x = p.1 ∧ ioUIdx r₂.val x = p.2}
          have heq_fib : ∀ p : ℕ × ℕ, Nonempty (fib1 p ≃ fib2 p) := fun p =>
            Fintype.card_eq.mp (by
              rw [Fintype.card_subtype, Fintype.card_subtype]
              exact hfib_card p.1 p.2)
          let e_fib : ∀ p : ℕ × ℕ, fib1 p ≃ fib2 p := fun p => Classical.choice (heq_fib p)
          let e1 : Fin n ≃ Σ p : ℕ × ℕ, fib1 p :=
            { toFun := fun x => ⟨(ioDIdx r₁.val x, ioUIdx r₁.val x), ⟨x, rfl, rfl⟩⟩
              invFun := fun s => s.2.val
              left_inv := fun _ => rfl
              right_inv := fun ⟨p, ⟨x, hp⟩⟩ => by rcases p with ⟨i, j⟩; dsimp at hp; rcases hp with ⟨rfl, rfl⟩; rfl }
          let e2 : Fin n ≃ Σ p : ℕ × ℕ, fib2 p :=
            { toFun := fun x => ⟨(ioDIdx r₂.val x, ioUIdx r₂.val x), ⟨x, rfl, rfl⟩⟩
              invFun := fun s => s.2.val
              left_inv := fun _ => rfl
              right_inv := fun ⟨p, ⟨x, hp⟩⟩ => by rcases p with ⟨i, j⟩; dsimp at hp; rcases hp with ⟨rfl, rfl⟩; rfl }
          let e : Equiv.Perm (Fin n) := (e1.trans (Equiv.sigmaCongrRight e_fib)).trans e2.symm
          refine ⟨e, fun x y => ?_⟩
          have hDx : ioDIdx r₂.val (e x) = ioDIdx r₁.val x := (e_fib (ioDIdx r₁.val x, ioUIdx r₁.val x) ⟨x, rfl, rfl⟩).prop.1
          have hUx : ioUIdx r₂.val (e x) = ioUIdx r₁.val x := (e_fib (ioDIdx r₁.val x, ioUIdx r₁.val x) ⟨x, rfl, rfl⟩).prop.2
          have hDy : ioDIdx r₂.val (e y) = ioDIdx r₁.val y := (e_fib (ioDIdx r₁.val y, ioUIdx r₁.val y) ⟨y, rfl, rfl⟩).prop.1
          have hUy : ioUIdx r₂.val (e y) = ioUIdx r₁.val y := (e_fib (ioDIdx r₁.val y, ioUIdx r₁.val y) ⟨y, rfl, rfl⟩).prop.2
          rw [io_rel_iff_idx hn r₁.prop, io_rel_iff_idx hn r₂.prop, hUx, hDy]
    · -- Surjective
      rintro ⟨k0, ⟨M, hM⟩⟩
      simp only [FM, Finset.mem_filter, Finset.mem_univ, true_and] at hM
      let k := k0.val + 1
      -- Build an equivalence Fin n ≃ Σ p : Fin k × Fin k, Fin (M p.1 p.2).val
      have hcard_sig : Fintype.card (Fin n) = Fintype.card (Σ p : Fin k × Fin k, Fin (M p.1 p.2).val) := by
        rw [Fintype.card_fin, Fintype.card_sigma]
        simp only [Fintype.card_fin]
        rw [Fintype.sum_prod_type, hM.2.2.2]
      let eqv : Fin n ≃ Σ p : Fin k × Fin k, Fin (M p.1 p.2).val := (Fintype.equivOfCardEq hcard_sig)
      let rowOf : Fin n → Fin k := fun x => (eqv x).1.1
      let colOf : Fin n → Fin k := fun x => (eqv x).1.2
      have hrc_le : ∀ x : Fin n, rowOf x ≤ colOf x := by
        intro x
        by_contra hlt
        have h0 := hM.1 (rowOf x) (colOf x) (not_le.mp hlt)
        dsimp [rowOf, colOf] at h0
        have := (eqv x).2.isLt
        omega
      let r : Fin n → Fin n → Prop := fun a b => colOf a < rowOf b
      have hr : IsIntervalOrder r := by
        refine ⟨fun x h => not_lt_of_ge (hrc_le x) h,
          fun a b c h1 h2 => lt_trans h1 (lt_of_le_of_lt (hrc_le b) h2),
          fun a b c d h1 h2 => ?_⟩
        dsimp [r] at h1 h2 ⊢
        rcases le_or_gt (colOf a) (colOf c) with hle | hgt
        · exact Or.inl (lt_of_le_of_lt hle h2)
        · exact Or.inr (lt_trans hgt h1)
      have hcol_surj : ∀ j : Fin k, ∃ x : Fin n, colOf x = j := by
        intro j
        obtain ⟨i, -, hi⟩ := Finset.sum_pos_iff.1 (hM.2.2.1 j)
        refine ⟨eqv.symm ⟨(i, j), ⟨0, hi⟩⟩, ?_⟩
        simp [colOf]
      have hrow_surj : ∀ i : Fin k, ∃ x : Fin n, rowOf x = i := by
        intro i
        obtain ⟨j, -, hj⟩ := Finset.sum_pos_iff.1 (hM.2.1 i)
        refine ⟨eqv.symm ⟨(i, j), ⟨0, hj⟩⟩, ?_⟩
        simp [rowOf]
      have hD_lt : ∀ x y : Fin n, ioPreds r x ⊂ ioPreds r y ↔ rowOf x < rowOf y := by
        intro x y
        constructor
        · intro hss
          obtain ⟨z, hz1, hz2⟩ := Finset.exists_of_ssubset hss
          simp only [ioPreds, Finset.mem_filter, Finset.mem_univ, true_and, r] at hz1 hz2
          exact lt_of_le_of_lt (not_lt.mp hz2) hz1
        · intro hlt
          refine Finset.ssubset_iff_subset_ne.mpr ⟨fun z hz => ?_, fun heq => ?_⟩
          · simp only [ioPreds, Finset.mem_filter, Finset.mem_univ, true_and, r] at hz ⊢
            exact lt_trans hz hlt
          · obtain ⟨z, hz⟩ := hcol_surj (rowOf x)
            have hzy : z ∈ ioPreds r y := by
              simp only [ioPreds, Finset.mem_filter, Finset.mem_univ, true_and, r]
              rw [hz]; exact hlt
            rw [← heq] at hzy
            simp only [ioPreds, Finset.mem_filter, Finset.mem_univ, true_and, r] at hzy
            rw [hz] at hzy
            exact lt_irrefl _ hzy
      have hU_lt : ∀ x y : Fin n, ioSuccs r y ⊂ ioSuccs r x ↔ colOf x < colOf y := by
        intro x y
        constructor
        · intro hss
          obtain ⟨z, hz1, hz2⟩ := Finset.exists_of_ssubset hss
          simp only [ioSuccs, Finset.mem_filter, Finset.mem_univ, true_and, r] at hz1 hz2
          exact lt_of_lt_of_le hz1 (not_lt.mp hz2)
        · intro hlt
          refine Finset.ssubset_iff_subset_ne.mpr ⟨fun z hz => ?_, fun heq => ?_⟩
          · simp only [ioSuccs, Finset.mem_filter, Finset.mem_univ, true_and, r] at hz ⊢
            exact lt_trans hlt hz
          · obtain ⟨z, hz⟩ := hrow_surj (colOf y)
            have hzx : z ∈ ioSuccs r x := by
              simp only [ioSuccs, Finset.mem_filter, Finset.mem_univ, true_and, r]
              rw [hz]; exact hlt
            rw [← heq] at hzx
            simp only [ioSuccs, Finset.mem_filter, Finset.mem_univ, true_and, r] at hzx
            rw [hz] at hzx
            exact lt_irrefl _ hzx
      have hD_eq : ∀ x y : Fin n, ioPreds r x = ioPreds r y ↔ rowOf x = rowOf y := by
        intro x y
        constructor
        · intro h
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have := (hD_lt x y).mpr hlt; rw [h] at this; exact ssubset_irrefl _ this
          · have := (hD_lt y x).mpr hgt; rw [h] at this; exact ssubset_irrefl _ this
        · intro h
          ext z; simp only [ioPreds, Finset.mem_filter, Finset.mem_univ, true_and, r, h]
      have hU_eq : ∀ x y : Fin n, ioSuccs r x = ioSuccs r y ↔ colOf x = colOf y := by
        intro x y
        constructor
        · intro h
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have := (hU_lt x y).mpr hlt; rw [h] at this; exact ssubset_irrefl _ this
          · have := (hU_lt y x).mpr hgt; rw [h] at this; exact ssubset_irrefl _ this
        · intro h
          ext z; simp only [ioSuccs, Finset.mem_filter, Finset.mem_univ, true_and, r, h]
      have hK_eq : ioK r = k := by
        unfold ioK
        rw [← Fintype.card_fin k]
        refine Finset.card_bij (fun S hS => rowOf (Classical.choose (Finset.mem_image.mp hS))) ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro S₁ hS₁ S₂ hS₂ h
          have h1 := (Classical.choose_spec (Finset.mem_image.mp hS₁)).2
          have h2 := (Classical.choose_spec (Finset.mem_image.mp hS₂)).2
          rw [← h1, ← h2]
          exact (hD_eq _ _).mpr h
        · intro i _
          obtain ⟨x, hx⟩ := hrow_surj i
          refine ⟨ioPreds r x, Finset.mem_image_of_mem _ (Finset.mem_univ x), ?_⟩
          have hspec := (Classical.choose_spec (Finset.mem_image.mp (Finset.mem_image_of_mem (ioPreds r) (Finset.mem_univ x)))).2
          rw [← hx]
          exact (hD_eq _ _).mp hspec
      have hDidx_eq : ∀ x, ioDIdx r x = (rowOf x).val := by
        intro x
        unfold ioDIdx
        rw [← Finset.card_range (rowOf x).val]
        refine Finset.card_bij (fun S hS => (rowOf (Classical.choose (Finset.mem_image.mp (Finset.mem_filter.mp hS).1))).val) ?_ ?_ ?_
        · intro S hS
          rw [Finset.mem_range]
          have h1 := (Classical.choose_spec (Finset.mem_image.mp (Finset.mem_filter.mp hS).1)).2
          have hss := (Finset.mem_filter.mp hS).2
          rw [← h1] at hss
          exact (hD_lt _ x).mp hss
        · intro S₁ hS₁ S₂ hS₂ h
          have h1 := (Classical.choose_spec (Finset.mem_image.mp (Finset.mem_filter.mp hS₁).1)).2
          have h2 := (Classical.choose_spec (Finset.mem_image.mp (Finset.mem_filter.mp hS₂).1)).2
          rw [← h1, ← h2]
          exact (hD_eq _ _).mpr (Fin.ext h)
        · intro i hi
          rw [Finset.mem_range] at hi
          obtain ⟨y, hy⟩ := hrow_surj ⟨i, by omega⟩
          have hmem : ioPreds r y ∈ (Finset.univ.image (ioPreds r)).filter fun S => S ⊂ ioPreds r x :=
            Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ y),
              (hD_lt y x).mpr (by rw [hy]; exact hi)⟩
          refine ⟨ioPreds r y, hmem, ?_⟩
          have hspec := (Classical.choose_spec (Finset.mem_image.mp (Finset.mem_filter.mp hmem).1)).2
          have := (hD_eq _ _).mp hspec
          rw [this, hy]
      have hUidx_eq : ∀ x, ioUIdx r x = (colOf x).val := by
        intro x
        unfold ioUIdx
        rw [← Finset.card_range (colOf x).val]
        refine Finset.card_bij (fun S hS => (colOf (Classical.choose (Finset.mem_image.mp (Finset.mem_filter.mp hS).1))).val) ?_ ?_ ?_
        · intro S hS
          rw [Finset.mem_range]
          have h1 := (Classical.choose_spec (Finset.mem_image.mp (Finset.mem_filter.mp hS).1)).2
          have hss := (Finset.mem_filter.mp hS).2
          rw [← h1] at hss
          exact (hU_lt _ x).mp hss
        · intro S₁ hS₁ S₂ hS₂ h
          have h1 := (Classical.choose_spec (Finset.mem_image.mp (Finset.mem_filter.mp hS₁).1)).2
          have h2 := (Classical.choose_spec (Finset.mem_image.mp (Finset.mem_filter.mp hS₂).1)).2
          rw [← h1, ← h2]
          exact (hU_eq _ _).mpr (Fin.ext h)
        · intro j hj
          rw [Finset.mem_range] at hj
          obtain ⟨y, hy⟩ := hcol_surj ⟨j, by omega⟩
          have hmem : ioSuccs r y ∈ (Finset.univ.image (ioSuccs r)).filter fun S => ioSuccs r x ⊂ S :=
            Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ y),
              (hU_lt y x).mpr (by rw [hy]; exact hj)⟩
          refine ⟨ioSuccs r y, hmem, ?_⟩
          have hspec := (Classical.choose_spec (Finset.mem_image.mp (Finset.mem_filter.mp hmem).1)).2
          have := (hU_eq _ _).mp hspec
          rw [this, hy]
      refine ⟨Quotient.mk _ ⟨r, hr⟩, ?_⟩
      change ioToFM hn ⟨r, hr⟩ = ⟨k0, ⟨M, _⟩⟩
      refine sigma_FM_ext (by dsimp [ioToFM]; rw [hK_eq]; exact Nat.add_sub_cancel k0.val 1) (fun i j hi₁ hj₁ hi₂ hj₂ => ?_)
      dsimp [ioToFM]
      rw [← Fintype.card_fin (M ⟨i, hi₂⟩ ⟨j, hj₂⟩).val]
      refine Finset.card_bij (fun x hx => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hDidx_eq, hUidx_eq] at hx
        have h1 : (eqv x).1.1 = ⟨i, hi₂⟩ := Fin.ext hx.1
        have h2 : (eqv x).1.2 = ⟨j, hj₂⟩ := Fin.ext hx.2
        exact ⟨(eqv x).2.val, by rw [← h1, ← h2]; exact (eqv x).2.isLt⟩) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro x₁ hx₁ x₂ hx₂ h
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hDidx_eq, hUidx_eq] at hx₁ hx₂
        apply eqv.injective
        have hp1 : (eqv x₁).1 = (⟨i, hi₂⟩, ⟨j, hj₂⟩) := Prod.ext (Fin.ext hx₁.1) (Fin.ext hx₁.2)
        have hp2 : (eqv x₂).1 = (⟨i, hi₂⟩, ⟨j, hj₂⟩) := Prod.ext (Fin.ext hx₂.1) (Fin.ext hx₂.2)
        have hv := congrArg Fin.val h
        dsimp at hv
        refine Sigma.ext (hp1.trans hp2.symm) ?_
        have h' : ∀ (a b : Fin k × Fin k) (u : Fin (M a.1 a.2).val) (v : Fin (M b.1 b.2).val),
            a = b → u.val = v.val → HEq u v := by
          intro a b u v hab huv
          subst hab
          rw [heq_eq_eq]
          exact Fin.ext huv
        exact h' _ _ _ _ (hp1.trans hp2.symm) hv
      · intro t _
        refine ⟨eqv.symm ⟨(⟨i, hi₂⟩, ⟨j, hj₂⟩), t⟩, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, hDidx_eq, hUidx_eq, rowOf, colOf]
          simp
        · apply Fin.ext; dsimp; rw [Equiv.apply_symm_apply]
  rw [Nat.card_eq_of_bijective f hf_bij, Nat.card_eq_fintype_card, Fintype.card_sigma]
  simp only [Fintype.card_coe]
  rw [Fin.sum_univ_eq_sum_range (fun k => (FM n (k + 1)).card)]
  refine Finset.sum_bij (fun k _ => k + 1) ?_ ?_ ?_ ?_
  · intro k hk; rw [Finset.mem_range] at hk; rw [Finset.mem_Icc]; omega
  · intro k₁ _ k₂ _ h; omega
  · intro k hk; rw [Finset.mem_Icc] at hk; exact ⟨k - 1, by rw [Finset.mem_range]; omega, by omega⟩
  · intro k _; rfl

private lemma fishburn_zero : fishburn 0 = 1 := by
  unfold fishburn
  have huniq : Unique (Quotient (intervalOrderSetoid 0)) := by
    let r0 : { r : Fin 0 → Fin 0 → Prop // IsIntervalOrder r } :=
      ⟨fun x _ => x.elim0, ⟨fun x => x.elim0, fun x => x.elim0, fun x => x.elim0⟩⟩
    refine ⟨⟨Quotient.mk _ r0⟩, fun q => ?_⟩
    induction q using Quotient.ind with
    | _ r =>
      apply Quotient.sound
      exact ⟨Equiv.refl _, fun x _ => x.elim0⟩
  exact Nat.card_unique

end OMA.Proof_oeis_a022493

theorem OMA.solution : type_of% @OMA.S_oeis_a022493.main := by
  intro n
  refine ⟨n, fun m hm => ?_⟩
  rw [OMA.Proof_oeis_a022493.coeff_cfQ_eq_zagier (by omega)]
  cases n with
  | zero =>
    rw [OMA.Proof_oeis_a022493.fishburn_zero]
    simp [OMA.Proof_oeis_a022493.zagierTerm_zero]
  | succ k =>
    rw [← OMA.Proof_oeis_a022493.sum_numFM_eq_zagier (k + 1) (by omega),
      OMA.Proof_oeis_a022493.fishburn_eq_sum_FM (k + 1) (by omega)]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    rw [OMA.Proof_oeis_a022493.card_FM_eq_sum_FM_r (k + 1) j hj1]
    refine Finset.sum_congr rfl fun r hr => ?_
    exact (OMA.Proof_oeis_a022493.card_FM_r_eq_numFM (k + 1) j r (by omega) hj1 (Finset.mem_range.mp hr)).symm
