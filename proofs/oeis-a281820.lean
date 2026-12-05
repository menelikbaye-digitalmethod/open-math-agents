import OMAStatements.S_oeis_a281820

namespace OMA.A281820

private noncomputable def T (k i : ℕ) : ℝ :=
  1 / (((i + k + 1 : ℕ) : ℝ) * (((i + k + 1).choose k : ℕ) : ℝ) ^ 2 *
    (((i + 2 * k + 1).choose k : ℕ) : ℝ) ^ 2 * ((i + 1 : ℕ) : ℝ) ^ 2)

private noncomputable def G (k i : ℕ) : ℝ :=
  ((2 * ((i + k : ℤ) * (i + k + 1 : ℤ)) - (k : ℤ) * (4 * (k : ℤ) - 3) : ℤ) : ℝ) /
    (4 * (2 * (k : ℝ) - 1) * (k : ℝ) ^ 4 *
      (((i + k).choose k : ℕ) : ℝ) ^ 2 * (((i + 2 * k).choose k : ℕ) : ℝ) ^ 2)

private noncomputable def Sterm (k : ℕ) : ℝ :=
  ((30 * (k : ℝ) - 11) / (4 * (2 * (k : ℝ) - 1) * (k : ℝ) ^ 3 * (((2 * k).choose k : ℕ) : ℝ) ^ 2))

private lemma T_nonneg (k i : ℕ) : 0 ≤ T k i := by
  unfold T
  positivity

private lemma one_add_le_choose {k : ℕ} (hk : 1 ≤ k) : ∀ i : ℕ, i + 1 ≤ (i + k).choose k := by
  induction k with
  | zero => omega
  | succ k ih =>
    intro i
    rcases eq_or_lt_of_le hk with h1 | hk'
    · have : k = 0 := by omega
      subst this
      simp
    · rw [← Nat.add_assoc i k 1, Nat.choose_succ_succ']
      exact le_trans (ih (by omega) i) (Nat.le_add_right _ _)

private lemma choose_step_left (k i : ℕ) :
    (((i + k + 1).choose k : ℕ) : ℝ) =
      ((i + k + 1 : ℝ) / (i + 1 : ℝ)) * (((i + k).choose k : ℕ) : ℝ) := by
  have hnat := Nat.choose_mul_succ_eq (i + k) k
  rw [show i + k + 1 - k = i + 1 by omega] at hnat
  have hcast : (((i + k).choose k : ℕ) : ℝ) * ((i : ℝ) + (k : ℝ) + 1) =
      (((i + k + 1).choose k : ℕ) : ℝ) * ((i : ℝ) + 1) := by
    exact_mod_cast hnat
  have hi1 : (i : ℝ) + 1 ≠ 0 := by positivity
  field_simp
  linarith

private lemma choose_step_right (k i : ℕ) :
    (((i + 2 * k + 1).choose k : ℕ) : ℝ) =
      ((i + 2 * k + 1 : ℝ) / (i + k + 1 : ℝ)) * (((i + 2 * k).choose k : ℕ) : ℝ) := by
  have hnat := Nat.choose_mul_succ_eq (i + 2 * k) k
  rw [show i + 2 * k + 1 - k = i + k + 1 by omega] at hnat
  have hcast : (((i + 2 * k).choose k : ℕ) : ℝ) * ((i : ℝ) + 2 * (k : ℝ) + 1) =
      (((i + 2 * k + 1).choose k : ℕ) : ℝ) * ((i : ℝ) + (k : ℝ) + 1) := by
    exact_mod_cast hnat
  have hik1 : (i : ℝ) + (k : ℝ) + 1 ≠ 0 := by positivity
  field_simp
  linarith

private lemma choose_pred_left {k : ℕ} (hk : 1 ≤ k) (i : ℕ) :
    (((i + k + 1).choose (k - 1) : ℕ) : ℝ) =
      ((k : ℝ) * ((i : ℝ) + (k : ℝ) + 1) / (((i : ℝ) + 2) * ((i : ℝ) + 1))) *
        (((i + k).choose k : ℕ) : ℝ) := by
  have hnat := Nat.choose_succ_right_eq (i + k + 1) (k - 1)
  rw [show k - 1 + 1 = k by omega, show i + k + 1 - (k - 1) = i + 2 by omega] at hnat
  have hcast : (((i + k + 1).choose k : ℕ) : ℝ) * (k : ℝ) =
      (((i + k + 1).choose (k - 1) : ℕ) : ℝ) * ((i : ℝ) + 2) := by
    exact_mod_cast hnat
  rw [choose_step_left] at hcast
  have hi1 : (i : ℝ) + 1 ≠ 0 := by positivity
  have hi2 : (i : ℝ) + 2 ≠ 0 := by positivity
  field_simp at hcast ⊢
  linarith

private lemma choose_pred_right {k : ℕ} (hk : 1 ≤ k) (i : ℕ) :
    (((i + 2 * k).choose (k - 1) : ℕ) : ℝ) =
      ((k : ℝ) / ((i : ℝ) + (k : ℝ) + 1)) * (((i + 2 * k).choose k : ℕ) : ℝ) := by
  have hnat := Nat.choose_succ_right_eq (i + 2 * k) (k - 1)
  rw [show k - 1 + 1 = k by omega, show i + 2 * k - (k - 1) = i + k + 1 by omega] at hnat
  have hcast : (((i + 2 * k).choose k : ℕ) : ℝ) * (k : ℝ) =
      (((i + 2 * k).choose (k - 1) : ℕ) : ℝ) * ((i : ℝ) + (k : ℝ) + 1) := by
    exact_mod_cast hnat
  have hik1 : (i : ℝ) + (k : ℝ) + 1 ≠ 0 := by positivity
  field_simp
  linarith

private lemma boundary_eq {k : ℕ} (hk : 1 ≤ k) :
    T (k - 1) 0 + G k 0 = Sterm k := by
  have hck : k.choose (k - 1) = k := by
    have := Nat.choose_succ_self_right (k - 1)
    rwa [show k - 1 + 1 = k by omega] at this
  have h2k : 2 * ((2 * k - 1).choose (k - 1)) = (2 * k).choose k := by
    have h := Nat.add_one_mul_choose_eq (2 * k - 1) (k - 1)
    rw [show 2 * k - 1 + 1 = 2 * k by omega, show k - 1 + 1 = k by omega] at h
    have hmul : k * (2 * ((2 * k - 1).choose (k - 1))) = k * ((2 * k).choose k) := by
      linarith
    exact Nat.eq_of_mul_eq_mul_left (by omega) hmul
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have h2k1_pos : (0 : ℝ) < 2 * (k : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hc2k_pos : (0 : ℝ) < (((2 * k).choose k : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : k ≤ 2 * k)
  have hck1 : (((0 + (k - 1) + 1).choose (k - 1) : ℕ) : ℝ) = (k : ℝ) := by
    rw [show 0 + (k - 1) + 1 = k by omega, hck]
  have hck2 : (((0 + 2 * (k - 1) + 1).choose (k - 1) : ℕ) : ℝ) =
      (((2 * k).choose k : ℕ) : ℝ) / 2 := by
    rw [show 0 + 2 * (k - 1) + 1 = 2 * k - 1 by omega]
    have : (2 : ℝ) * (((2 * k - 1).choose (k - 1) : ℕ) : ℝ) = (((2 * k).choose k : ℕ) : ℝ) := by
      exact_mod_cast h2k
    linarith
  unfold T G Sterm
  rw [hck1, hck2]
  have hidx1 : ((0 + (k - 1) + 1 : ℕ) : ℝ) = (k : ℝ) := by
    rw [show 0 + (k - 1) + 1 = k by omega]
  have hidx2 : ((0 + k : ℕ).choose k : ℝ) = 1 := by simp
  have hidx3 : ((0 + 2 * k : ℕ).choose k : ℝ) = (((2 * k).choose k : ℕ) : ℝ) := by simp
  rw [hidx1, hidx2, hidx3]
  push_cast
  have hk_ne : (k : ℝ) ≠ 0 := ne_of_gt hk_pos
  have hc2k_ne : (((2 * k).choose k : ℕ) : ℝ) ≠ 0 := ne_of_gt hc2k_pos
  set t : ℝ := 2 * (k : ℝ) - 1
  have ht_ne : t ≠ 0 := ne_of_gt h2k1_pos
  field_simp
  dsimp [t]
  ring

private lemma telescope_eq {k : ℕ} (hk : 1 ≤ k) (i : ℕ) :
    T (k - 1) (i + 1) - T k i = G k i - G k (i + 1) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have h2k1_pos : (0 : ℝ) < 2 * (k : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hC1_pos : (0 : ℝ) < (((i + k).choose k : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : k ≤ i + k)
  have hC2_pos : (0 : ℝ) < (((i + 2 * k).choose k : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : k ≤ i + 2 * k)
  have hhi1 : (((i + 1 + (k - 1) + 1 : ℕ) : ℝ)) = (i : ℝ) + (k : ℝ) + 1 := by
    rw [show i + 1 + (k - 1) + 1 = i + k + 1 by omega]
    push_cast
    ring
  have hhc1 : (((i + 1 + (k - 1) + 1).choose (k - 1) : ℕ) : ℝ) =
      (((i + k + 1).choose (k - 1) : ℕ) : ℝ) := by
    rw [show i + 1 + (k - 1) + 1 = i + k + 1 by omega]
  have hhc2 : (((i + 1 + 2 * (k - 1) + 1).choose (k - 1) : ℕ) : ℝ) =
      (((i + 2 * k).choose (k - 1) : ℕ) : ℝ) := by
    rw [show i + 1 + 2 * (k - 1) + 1 = i + 2 * k by omega]
  have hhg1 : (((i + 1 + k).choose k : ℕ) : ℝ) = (((i + k + 1).choose k : ℕ) : ℝ) := by
    rw [show i + 1 + k = i + k + 1 by omega]
  have hhg2 : (((i + 1 + 2 * k).choose k : ℕ) : ℝ) = (((i + 2 * k + 1).choose k : ℕ) : ℝ) := by
    rw [show i + 1 + 2 * k = i + 2 * k + 1 by omega]
  unfold T G
  rw [hhi1, hhc1, hhc2, hhg1, hhg2]
  rw [choose_pred_left hk i, choose_pred_right hk i,
    choose_step_left k i, choose_step_right k i]
  push_cast
  have hi1 : (i : ℝ) + 1 ≠ 0 := by positivity
  have hi2 : (i : ℝ) + 2 ≠ 0 := by positivity
  have hik1 : (i : ℝ) + (k : ℝ) + 1 ≠ 0 := by positivity
  have hi2k1 : (i : ℝ) + 2 * (k : ℝ) + 1 ≠ 0 := by positivity
  have hk_ne : (k : ℝ) ≠ 0 := ne_of_gt hk_pos
  have hC1_ne : (((i + k).choose k : ℕ) : ℝ) ≠ 0 := ne_of_gt hC1_pos
  have hC2_ne : (((i + 2 * k).choose k : ℕ) : ℝ) ≠ 0 := ne_of_gt hC2_pos
  set t : ℝ := 2 * (k : ℝ) - 1
  have ht_ne : t ≠ 0 := ne_of_gt h2k1_pos
  field_simp
  dsimp [t]
  ring

private lemma partial_sum_rel {k : ℕ} (hk : 1 ≤ k) : ∀ N : ℕ,
    (∑ i ∈ Finset.range (N + 1), T (k - 1) i) - (∑ i ∈ Finset.range N, T k i) =
      Sterm k - G k N := by
  intro N
  induction N with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, sub_zero]
    rw [Finset.sum_range_one, ← boundary_eq hk]
    ring
  | succ N ih =>
    rw [Finset.sum_range_succ (T (k - 1)) (N + 1), Finset.sum_range_succ (T k) N]
    have htel := telescope_eq hk N
    linarith

private lemma G_tendsto_zero {k : ℕ} (hk : 1 ≤ k) :
    Filter.Tendsto (G k) Filter.atTop (nhds 0) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have h2k1_pos : (0 : ℝ) < 2 * (k : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  let D : ℝ := 4 * (2 * (k : ℝ) - 1) * (k : ℝ) ^ 4
  have hD_pos : 0 < D := by positivity
  let C : ℝ := (2 * ((k : ℝ) + 1) ^ 2 + 4 * (k : ℝ) ^ 2) / D
  have hbound : ∀ i : ℕ, ‖G k i‖ ≤ C * (1 / ((i : ℝ) + 1)) := by
    intro i
    rw [Real.norm_eq_abs]
    have hC1_ge : ((i : ℝ) + 1) ≤ (((i + k).choose k : ℕ) : ℝ) := by
      exact_mod_cast one_add_le_choose hk i
    have hC2_ge : ((i : ℝ) + 1) ≤ (((i + 2 * k).choose k : ℕ) : ℝ) := by
      have h1 : i + k + 1 ≤ ((i + k) + k).choose k := one_add_le_choose hk (i + k)
      rw [show (i + k) + k = i + 2 * k by omega] at h1
      have h2 : i + 1 ≤ (i + 2 * k).choose k := by omega
      exact_mod_cast h2
    have hi1_pos : (0 : ℝ) < (i : ℝ) + 1 := by positivity
    have hden_ge : D * ((i : ℝ) + 1) ^ 4 ≤
        D * (((i + k).choose k : ℕ) : ℝ) ^ 2 * (((i + 2 * k).choose k : ℕ) : ℝ) ^ 2 := by
      have hsq1 : ((i : ℝ) + 1) ^ 2 ≤ (((i + k).choose k : ℕ) : ℝ) ^ 2 := by nlinarith
      have hsq2 : ((i : ℝ) + 1) ^ 2 ≤ (((i + 2 * k).choose k : ℕ) : ℝ) ^ 2 := by nlinarith
      have hprod : ((i : ℝ) + 1) ^ 4 ≤
          (((i + k).choose k : ℕ) : ℝ) ^ 2 * (((i + 2 * k).choose k : ℕ) : ℝ) ^ 2 := by
        nlinarith [sq_nonneg ((i : ℝ) + 1)]
      nlinarith
    have hdenom_pos : 0 < 4 * (2 * (k : ℝ) - 1) * (k : ℝ) ^ 4 *
        (((i + k).choose k : ℕ) : ℝ) ^ 2 * (((i + 2 * k).choose k : ℕ) : ℝ) ^ 2 := by
      have hC1_pos : (0 : ℝ) < (((i + k).choose k : ℕ) : ℝ) := by
        exact_mod_cast Nat.choose_pos (by omega : k ≤ i + k)
      have hC2_pos : (0 : ℝ) < (((i + 2 * k).choose k : ℕ) : ℝ) := by
        exact_mod_cast Nat.choose_pos (by omega : k ≤ i + 2 * k)
      positivity
    have hnum_le :
        |((2 * ((i + k : ℤ) * (i + k + 1 : ℤ)) - (k : ℤ) * (4 * (k : ℤ) - 3) : ℤ) : ℝ)| ≤
          (2 * ((k : ℝ) + 1) ^ 2 + 4 * (k : ℝ) ^ 2) * ((i : ℝ) + 1) ^ 2 := by
      push_cast
      have hik_le : (i : ℝ) + (k : ℝ) ≤ ((k : ℝ) + 1) * ((i : ℝ) + 1) := by nlinarith
      have hik1_le : (i : ℝ) + (k : ℝ) + 1 ≤ ((k : ℝ) + 1) * ((i : ℝ) + 1) := by nlinarith
      have hterm1 : |2 * (((i : ℝ) + (k : ℝ)) * ((i : ℝ) + (k : ℝ) + 1))| ≤
          2 * ((k : ℝ) + 1) ^ 2 * ((i : ℝ) + 1) ^ 2 := by
        rw [abs_of_nonneg (by positivity)]
        nlinarith
      have hterm2 : |(k : ℝ) * (4 * (k : ℝ) - 3)| ≤ 4 * (k : ℝ) ^ 2 * ((i : ℝ) + 1) ^ 2 := by
        have h1 : 0 ≤ (k : ℝ) * (4 * (k : ℝ) - 3) := by
          have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
          nlinarith
        rw [abs_of_nonneg h1]
        have hsq_ge : (1 : ℝ) ≤ ((i : ℝ) + 1) ^ 2 := by nlinarith
        nlinarith
      exact (abs_sub _ _).trans (by linarith)
    unfold G
    rw [abs_div, abs_of_pos hdenom_pos]
    have hinv : 1 / (4 * (2 * (k : ℝ) - 1) * (k : ℝ) ^ 4 *
          (((i + k).choose k : ℕ) : ℝ) ^ 2 * (((i + 2 * k).choose k : ℕ) : ℝ) ^ 2) ≤
        1 / (D * ((i : ℝ) + 1) ^ 4) := by
      refine one_div_le_one_div_of_le (mul_pos hD_pos (pow_pos hi1_pos 4)) ?_
      simpa [D, mul_assoc] using hden_ge
    have hD_ne : D ≠ 0 := ne_of_gt hD_pos
    have hi1_ne : (i : ℝ) + 1 ≠ 0 := ne_of_gt hi1_pos
    calc
      |((2 * ((i + k : ℤ) * (i + k + 1 : ℤ)) - (k : ℤ) * (4 * (k : ℤ) - 3) : ℤ) : ℝ)| /
          (4 * (2 * (k : ℝ) - 1) * (k : ℝ) ^ 4 *
            (((i + k).choose k : ℕ) : ℝ) ^ 2 * (((i + 2 * k).choose k : ℕ) : ℝ) ^ 2)
        = |((2 * ((i + k : ℤ) * (i + k + 1 : ℤ)) - (k : ℤ) * (4 * (k : ℤ) - 3) : ℤ) : ℝ)| *
            (1 / (4 * (2 * (k : ℝ) - 1) * (k : ℝ) ^ 4 *
              (((i + k).choose k : ℕ) : ℝ) ^ 2 * (((i + 2 * k).choose k : ℕ) : ℝ) ^ 2)) := by
          ring
      _ ≤ ((2 * ((k : ℝ) + 1) ^ 2 + 4 * (k : ℝ) ^ 2) * ((i : ℝ) + 1) ^ 2) *
            (1 / (D * ((i : ℝ) + 1) ^ 4)) :=
          mul_le_mul hnum_le hinv (by positivity) (by positivity)
      _ ≤ C * (1 / ((i : ℝ) + 1)) := by
          have hsq1 : (1 : ℝ) ≤ (i : ℝ) + 1 := by linarith
          dsimp [C]
          field_simp
          nlinarith [mul_pos hD_pos (pow_pos hi1_pos 3)]
  have hlim0 : Filter.Tendsto (fun i : ℕ => C * (1 / ((i : ℝ) + 1))) Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun i : ℕ => (1 : ℝ) / (((i + 1 : ℕ) : ℝ))) Filter.atTop (nhds 0) :=
      tendsto_one_div_atTop_nhds_zero_nat.comp (Filter.tendsto_add_atTop_nat 1)
    have h2 : Filter.Tendsto (fun i : ℕ => C * (1 / (((i + 1 : ℕ) : ℝ)))) Filter.atTop (nhds (C * 0)) :=
      tendsto_const_nhds.mul h1
    simpa [Nat.cast_add, Nat.cast_one] using h2
  exact squeeze_zero_norm hbound hlim0

private lemma hasSum_T_zero :
    HasSum (T 0) ((riemannZeta 3).re - (OMA.S_oeis_a281820.S 0 : ℝ)) := by
  have hS0 : (OMA.S_oeis_a281820.S 0 : ℝ) = 0 := by
    simp [OMA.S_oeis_a281820.S]
  rw [hS0, sub_zero]
  have hz : LSeriesHasSum 1 3 (riemannZeta 3) := LSeriesHasSum_one (by norm_num : (1 : ℝ) < (3 : ℂ).re)
  have hre : HasSum (fun n : ℕ => (LSeries.term 1 3 n).re) (riemannZeta 3).re :=
    hz.map Complex.reCLM Complex.continuous_re
  rw [← hasSum_nat_add_iff' 1] at hre
  have h0 : ∑ i ∈ Finset.range 1, (LSeries.term 1 3 i).re = 0 := by
    simp [LSeries.term]
  rw [h0, sub_zero] at hre
  refine hre.congr_fun ?_
  intro i
  unfold T
  simp only [LSeries.term, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
    Pi.one_apply, Nat.add_zero, Nat.choose_zero_right, Nat.cast_one, one_pow, mul_one]
  have hc : ((i + 1 : ℕ) : ℂ) ^ (3 : ℂ) = (((i + 1 : ℕ) : ℝ) ^ 3 : ℝ) := by
    rw [show (3 : ℂ) = ((3 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]
    push_cast
    rfl
  rw [hc, ← Complex.ofReal_one, ← Complex.ofReal_div, Complex.ofReal_re]
  ring

private lemma S_succ (k : ℕ) :
    (OMA.S_oeis_a281820.S (k + 1) : ℝ) = (OMA.S_oeis_a281820.S k : ℝ) + Sterm (k + 1) := by
  unfold OMA.S_oeis_a281820.S
  rw [Finset.sum_Icc_succ_top (by omega)]
  unfold Sterm
  push_cast
  ring

private lemma hasSum_T_all : ∀ k : ℕ,
    HasSum (T k) ((riemannZeta 3).re - (OMA.S_oeis_a281820.S k : ℝ)) := by
  intro k
  induction k with
  | zero => exact hasSum_T_zero
  | succ k ih =>
    have htend0 : Filter.Tendsto (fun N : ℕ => ∑ i ∈ Finset.range N, T k i)
        Filter.atTop (nhds ((riemannZeta 3).re - (OMA.S_oeis_a281820.S k : ℝ))) :=
      ih.tendsto_sum_nat
    have htend1 : Filter.Tendsto (fun N : ℕ => ∑ i ∈ Finset.range (N + 1), T k i)
        Filter.atTop (nhds ((riemannZeta 3).re - (OMA.S_oeis_a281820.S k : ℝ))) :=
      htend0.comp (Filter.tendsto_add_atTop_nat 1)
    have hlim : Filter.Tendsto (fun N : ℕ => ∑ i ∈ Finset.range (N + 1), T k i - Sterm (k + 1) + G (k + 1) N)
        Filter.atTop (nhds (((riemannZeta 3).re - (OMA.S_oeis_a281820.S k : ℝ)) - Sterm (k + 1) + 0)) :=
      (htend1.sub tendsto_const_nhds).add (G_tendsto_zero (by omega))
    have heq_lim : ((riemannZeta 3).re - (OMA.S_oeis_a281820.S k : ℝ)) - Sterm (k + 1) + 0 =
        (riemannZeta 3).re - (OMA.S_oeis_a281820.S (k + 1) : ℝ) := by
      rw [S_succ]
      ring
    rw [heq_lim] at hlim
    have htend : Filter.Tendsto (fun N : ℕ => ∑ i ∈ Finset.range N, T (k + 1) i)
        Filter.atTop (nhds ((riemannZeta 3).re - (OMA.S_oeis_a281820.S (k + 1) : ℝ))) := by
      refine hlim.congr ?_
      intro N
      have hrel := partial_sum_rel (k := k + 1) (by omega) N
      rw [Nat.add_sub_cancel] at hrel
      linarith
    exact (hasSum_iff_tendsto_nat_of_nonneg (T_nonneg (k + 1)) _).2 htend

end OMA.A281820

theorem OMA.solution : type_of% @OMA.S_oeis_a281820.main := by
  intro k _hk
  exact OMA.A281820.hasSum_T_all k
