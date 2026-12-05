import OMAStatements.S_oeis_a264120

namespace A264120Proof

open Finset BigOperators Real
open OMA.S_oeis_a264120

-- 1. Zeta / Bernoulli formulas and bounds

noncomputable def zetaVal (k : ℕ) : ℝ := ∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ (2 * k)

lemma zetaVal_hasSum {k : ℕ} (hk : k ≠ 0) :
    HasSum (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ (2 * k)) (zetaVal k) := by
  have h := hasSum_zeta_nat hk
  dsimp only [zetaVal]
  rw [h.tsum_eq]
  exact h

lemma zetaVal_eq {k : ℕ} (hk : k ≠ 0) :
    zetaVal k = (-1 : ℝ) ^ (k + 1) * (2 : ℝ) ^ (2 * k - 1) * π ^ (2 * k) *
      (bernoulli (2 * k) : ℝ) / ((Nat.factorial (2 * k) : ℕ) : ℝ) := by
  have h := hasSum_zeta_nat hk
  rw [zetaVal, h.tsum_eq]

lemma zetaVal_gt_one {k : ℕ} (hk : k ≠ 0) : 1 < zetaVal k := by
  have hsum := zetaVal_hasSum hk
  have hnn : ∀ n : ℕ, 0 ≤ (1 : ℝ) / (n : ℝ) ^ (2 * k) := fun n => by positivity
  have hle : (∑ n ∈ ({1, 2} : Finset ℕ), (1 : ℝ) / (n : ℝ) ^ (2 * k)) ≤ zetaVal k :=
    hsum.summable.sum_le_tsum ({1, 2} : Finset ℕ) (fun n _ => hnn n)
  have h12 : (∑ n ∈ ({1, 2} : Finset ℕ), (1 : ℝ) / (n : ℝ) ^ (2 * k)) =
      1 + (1 : ℝ) / (2 : ℝ) ^ (2 * k) := by
    rw [sum_pair (by decide)]
    simp
  have hpos : (0 : ℝ) < (1 : ℝ) / (2 : ℝ) ^ (2 * k) := by positivity
  linarith

lemma zetaVal_le_zetaTwo {k : ℕ} (hk : 1 ≤ k) : zetaVal k ≤ π ^ 2 / 6 := by
  have hk0 : k ≠ 0 := by omega
  have hsum_k := zetaVal_hasSum hk0
  have hsum_2 := hasSum_zeta_two
  rw [← hsum_2.tsum_eq]
  refine hsum_k.summable.tsum_le_tsum (fun n => ?_) hsum_2.summable
  rcases eq_or_ne n 0 with rfl | hn
  · simp [Nat.mul_pos (by omega : 0 < 2) hk |>.ne']
  · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.pos_of_ne_zero hn
    have hpow : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ (2 * k) :=
      pow_le_pow_right₀ hn1 (by omega)
    exact one_div_le_one_div_of_le (by positivity) hpow

lemma zetaVal_lt_five_thirds {k : ℕ} (hk : 1 ≤ k) : zetaVal k < 5 / 3 := by
  have hle := zetaVal_le_zetaTwo hk
  have hpi : π < 3.15 := pi_lt_d2
  have hpi0 : 0 < π := pi_pos
  nlinarith

lemma thirtyNine_lt_two_pi_sq : (39 : ℝ) < (2 * π) ^ 2 := by
  have hpi : (3.14 : ℝ) < π := pi_gt_d2
  nlinarith

lemma g_odd_eq {k : ℕ} (hk : 1 ≤ k) :
    ((g (2 * k - 1) : ℚ) : ℝ) =
      (-1 : ℝ) ^ (k + 1) *
        (2 * ((Nat.factorial (2 * k - 2) : ℕ) : ℝ) / (2 * π) ^ (2 * k) * zetaVal k) := by
  have hk0 : k ≠ 0 := by omega
  have hg : g (2 * k - 1) = bernoulli (2 * k) / (((2 * k : ℕ) : ℚ) * ((2 * k - 1 : ℕ) : ℚ)) := by
    have hmod : (2 * k - 1) % 2 = 1 := by omega
    simp only [g, hmod, ↓reduceIte]
    have h2k : (2 * k - 1) + 1 = 2 * k := by omega
    rw [h2k]
    push_cast [show 1 ≤ 2 * k by omega]
    ring
  rw [hg]
  push_cast
  have hz := zetaVal_eq hk0
  have hpi0 : π ≠ 0 := pi_ne_zero
  have hfac_ne : ((Nat.factorial (2 * k) : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h2k_eq : 2 * k = (2 * k - 2) + 2 := by omega
  have hfac_split : ((Nat.factorial (2 * k) : ℕ) : ℝ) =
      (2 * k : ℝ) * (2 * k - 1 : ℝ) * ((Nat.factorial (2 * k - 2) : ℕ) : ℝ) := by
    conv_lhs => rw [h2k_eq, Nat.factorial_succ, Nat.factorial_succ]
    push_cast [show 2 ≤ 2 * k by omega]
    ring
  have hB : (bernoulli (2 * k) : ℝ) =
      (-1 : ℝ) ^ (k + 1) * ((Nat.factorial (2 * k) : ℕ) : ℝ) * zetaVal k /
        ((2 : ℝ) ^ (2 * k - 1) * π ^ (2 * k)) := by
    have hsign_sq : (-1 : ℝ) ^ (k + 1) * (-1 : ℝ) ^ (k + 1) = 1 := by
      rw [← mul_pow, show (-1 : ℝ) * (-1 : ℝ) = 1 by norm_num, one_pow]
    have hden_ne : (2 : ℝ) ^ (2 * k - 1) * π ^ (2 * k) ≠ 0 := by positivity
    field_simp [hden_ne]
    rw [hz]
    field_simp [hfac_ne]
    have hsq : ((-1 : ℝ) ^ (k + 1)) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul]
      norm_num
    rw [hsq, mul_one]
  rw [hB, hfac_split]
  have h2k1_ne : (2 * k : ℝ) ≠ 0 := by positivity
  have h2k2_ne : (2 * k : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (2 * k : ℝ) := by exact_mod_cast (by omega : 2 ≤ 2 * k)
    linarith
  have h2pow : (2 : ℝ) ^ (2 * k) = 2 * (2 : ℝ) ^ (2 * k - 1) := by
    rw [← pow_succ', show (2 * k - 1) + 1 = 2 * k by omega]
  rw [mul_pow, h2pow]
  field_simp [h2k1_ne, h2k2_ne, hpi0]
  push_cast [show 1 ≤ 2 * k by omega]
  ring

lemma g_odd_sign {k : ℕ} (hk : 1 ≤ k) :
    0 < (-1 : ℝ) ^ (k + 1) * ((g (2 * k - 1) : ℚ) : ℝ) := by
  rw [g_odd_eq hk, ← mul_assoc, ← mul_pow, show (-1 : ℝ) * (-1 : ℝ) = 1 by norm_num, one_pow, one_mul]
  have hz := zetaVal_gt_one (by omega : k ≠ 0)
  have hpi : 0 < π := pi_pos
  have hfac : (0 : ℝ) < ((Nat.factorial (2 * k - 2) : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos _)
  positivity

lemma g_odd_abs {k : ℕ} (hk : 1 ≤ k) :
    |((g (2 * k - 1) : ℚ) : ℝ)| =
      2 * ((Nat.factorial (2 * k - 2) : ℕ) : ℝ) / (2 * π) ^ (2 * k) * zetaVal k := by
  rw [g_odd_eq hk, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos]
  have hz := zetaVal_gt_one (by omega : k ≠ 0)
  have hpi : 0 < π := pi_pos
  have hfac : (0 : ℝ) < ((Nat.factorial (2 * k - 2) : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos _)
  positivity

lemma g_odd_abs_pos {k : ℕ} (hk : 1 ≤ k) : 0 < |((g (2 * k - 1) : ℚ) : ℝ)| := by
  rw [g_odd_abs hk]
  have hz := zetaVal_gt_one (by omega : k ≠ 0)
  have hpi : 0 < π := pi_pos
  have hfac : (0 : ℝ) < ((Nat.factorial (2 * k - 2) : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos _)
  positivity

lemma g_prod_ratio_even_gap {j a m : ℕ} (hj : 1 ≤ j) (ha : 1 ≤ a) (hja : j + a = m) :
    |((g (2 * j - 1) : ℚ) : ℝ)| * |((g (2 * a - 1) : ℚ) : ℝ)| / |((g (2 * m - 1) : ℚ) : ℝ)| ≤
      (50 / 9 : ℝ) / ((Nat.choose (2 * m - 2) (2 * j - 2)) : ℝ) := by
  have hm : 1 ≤ m := by omega
  rw [g_odd_abs hj, g_odd_abs ha, g_odd_abs hm]
  have hzj := zetaVal_lt_five_thirds hj
  have hza := zetaVal_lt_five_thirds ha
  have hzm := zetaVal_gt_one (by omega : m ≠ 0)
  have hzj0 : 0 < zetaVal j := lt_trans zero_lt_one (zetaVal_gt_one (by omega))
  have hza0 : 0 < zetaVal a := lt_trans zero_lt_one (zetaVal_gt_one (by omega))
  have hpi : 0 < π := pi_pos
  have hpow : (2 * π) ^ (2 * m) = (2 * π) ^ (2 * j) * (2 * π) ^ (2 * a) := by
    rw [← pow_add, show 2 * j + 2 * a = 2 * m by omega]
  have hcho : (Nat.choose (2 * m - 2) (2 * j - 2) : ℝ) *
      ((Nat.factorial (2 * j - 2) : ℕ) : ℝ) * ((Nat.factorial (2 * a - 2) : ℕ) : ℝ) ≤
      ((Nat.factorial (2 * m - 2) : ℕ) : ℝ) := by
    have hsub : (2 * m - 2) - (2 * j - 2) = 2 * a := by omega
    have hnat := Nat.choose_mul_factorial_mul_factorial (show 2 * j - 2 ≤ 2 * m - 2 by omega)
    rw [hsub] at hnat
    have hfac_le : Nat.factorial (2 * a - 2) ≤ Nat.factorial (2 * a) :=
      Nat.factorial_le (by omega)
    have hle : Nat.choose (2 * m - 2) (2 * j - 2) * Nat.factorial (2 * j - 2) *
        Nat.factorial (2 * a - 2) ≤ Nat.factorial (2 * m - 2) := by
      calc Nat.choose (2 * m - 2) (2 * j - 2) * Nat.factorial (2 * j - 2) *
            Nat.factorial (2 * a - 2)
          ≤ Nat.choose (2 * m - 2) (2 * j - 2) * Nat.factorial (2 * j - 2) *
            Nat.factorial (2 * a) := Nat.mul_le_mul_left _ hfac_le
        _ = Nat.factorial (2 * m - 2) := hnat
    exact_mod_cast hle
  have hcho_pos : (0 : ℝ) < (Nat.choose (2 * m - 2) (2 * j - 2) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hfj : (0 : ℝ) < ((Nat.factorial (2 * j - 2) : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hfa : (0 : ℝ) < ((Nat.factorial (2 * a - 2) : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hfm : (0 : ℝ) < ((Nat.factorial (2 * m - 2) : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hratio_le :
      (2 * ((Nat.factorial (2 * j - 2) : ℕ) : ℝ) / (2 * π) ^ (2 * j) * zetaVal j) *
        (2 * ((Nat.factorial (2 * a - 2) : ℕ) : ℝ) / (2 * π) ^ (2 * a) * zetaVal a) /
        (2 * ((Nat.factorial (2 * m - 2) : ℕ) : ℝ) / (2 * π) ^ (2 * m) * zetaVal m) ≤
      2 * (zetaVal j * zetaVal a / zetaVal m) / (Nat.choose (2 * m - 2) (2 * j - 2) : ℝ) := by
    have heq_main :
        (2 * ((Nat.factorial (2 * j - 2) : ℕ) : ℝ) / (2 * π) ^ (2 * j) * zetaVal j) *
          (2 * ((Nat.factorial (2 * a - 2) : ℕ) : ℝ) / (2 * π) ^ (2 * a) * zetaVal a) /
          (2 * ((Nat.factorial (2 * m - 2) : ℕ) : ℝ) / (2 * π) ^ (2 * m) * zetaVal m) =
        2 * (zetaVal j * zetaVal a / zetaVal m) *
          (((Nat.factorial (2 * j - 2) : ℕ) : ℝ) * ((Nat.factorial (2 * a - 2) : ℕ) : ℝ) /
            ((Nat.factorial (2 * m - 2) : ℕ) : ℝ)) := by
      rw [hpow]
      field_simp [hpi.ne', hfj.ne', hfa.ne', hfm.ne', hzm.ne']
    have hfac_div : ((Nat.factorial (2 * j - 2) : ℕ) : ℝ) * ((Nat.factorial (2 * a - 2) : ℕ) : ℝ) /
          ((Nat.factorial (2 * m - 2) : ℕ) : ℝ) ≤
        1 / (Nat.choose (2 * m - 2) (2 * j - 2) : ℝ) := by
      rw [div_le_div_iff₀ hfm hcho_pos, one_mul]
      linarith
    rw [heq_main, div_eq_mul_one_div (2 * (zetaVal j * zetaVal a / zetaVal m))]
    exact mul_le_mul_of_nonneg_left hfac_div (by positivity)
  refine hratio_le.trans ?_
  have hzeta_bd : zetaVal j * zetaVal a / zetaVal m ≤ (5 / 3 : ℝ) * (5 / 3 : ℝ) / 1 := by
    have h1 : zetaVal j * zetaVal a ≤ (5 / 3 : ℝ) * (5 / 3 : ℝ) :=
      mul_le_mul hzj.le hza.le hza0.le (by norm_num)
    exact div_le_div₀ (by positivity) h1 zero_lt_one hzm.le
  have h2 : 2 * (zetaVal j * zetaVal a / zetaVal m) ≤ 50 / 9 := by linarith
  exact div_le_div_of_nonneg_right h2 hcho_pos.le

lemma g_prod_ratio_odd_gap {j m : ℕ} (hj : 1 ≤ j) (hjm : j < m) :
    |((g (2 * j - 1) : ℚ) : ℝ)| * |((g (2 * (m - j) + 1) : ℚ) : ℝ)| /
        |((g (2 * m - 1) : ℚ) : ℝ)| ≤
      (50 / 351 : ℝ) / ((Nat.choose (2 * m - 2) (2 * j - 2)) : ℝ) := by
  let a := m - j + 1
  have ha : 1 ≤ a := by omega
  have hm : 1 ≤ m := by omega
  have ha_eq : 2 * (m - j) + 1 = 2 * a - 1 := by omega
  rw [ha_eq, g_odd_abs hj, g_odd_abs ha, g_odd_abs hm]
  have hzj := zetaVal_lt_five_thirds hj
  have hza := zetaVal_lt_five_thirds ha
  have hzm := zetaVal_gt_one (by omega : m ≠ 0)
  have hzj0 : 0 < zetaVal j := lt_trans zero_lt_one (zetaVal_gt_one (by omega))
  have hza0 : 0 < zetaVal a := lt_trans zero_lt_one (zetaVal_gt_one (by omega))
  have hpi : 0 < π := pi_pos
  have hpow : (2 * π) ^ (2 * j) * (2 * π) ^ (2 * a) = (2 * π) ^ (2 * m) * (2 * π) ^ 2 := by
    rw [← pow_add, ← pow_add, show 2 * j + 2 * a = 2 * m + 2 by omega]
  have ha2 : 2 * a - 2 = (2 * m - 2) - (2 * j - 2) := by omega
  have hcho : (Nat.choose (2 * m - 2) (2 * j - 2) : ℝ) *
      ((Nat.factorial (2 * j - 2) : ℕ) : ℝ) * ((Nat.factorial (2 * a - 2) : ℕ) : ℝ) =
      ((Nat.factorial (2 * m - 2) : ℕ) : ℝ) := by
    have hnat := Nat.choose_mul_factorial_mul_factorial (show 2 * j - 2 ≤ 2 * m - 2 by omega)
    rw [← ha2] at hnat
    exact_mod_cast hnat
  have hcho_pos : (0 : ℝ) < (Nat.choose (2 * m - 2) (2 * j - 2) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hfj : (0 : ℝ) < ((Nat.factorial (2 * j - 2) : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hfa : (0 : ℝ) < ((Nat.factorial (2 * a - 2) : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hratio_eq :
      (2 * ((Nat.factorial (2 * j - 2) : ℕ) : ℝ) / (2 * π) ^ (2 * j) * zetaVal j) *
        (2 * ((Nat.factorial (2 * a - 2) : ℕ) : ℝ) / (2 * π) ^ (2 * a) * zetaVal a) /
        (2 * ((Nat.factorial (2 * m - 2) : ℕ) : ℝ) / (2 * π) ^ (2 * m) * zetaVal m) =
      (2 * (zetaVal j * zetaVal a / zetaVal m) / (2 * π) ^ 2) /
        (Nat.choose (2 * m - 2) (2 * j - 2) : ℝ) := by
    rw [← hcho]
    field_simp [hpi.ne', hfj.ne', hfa.ne', hcho_pos.ne', hzm.ne']
    rw [hpow]
    ring
  rw [hratio_eq]
  have hzeta_bd : zetaVal j * zetaVal a / zetaVal m ≤ (5 / 3 : ℝ) * (5 / 3 : ℝ) / 1 := by
    have h1 : zetaVal j * zetaVal a ≤ (5 / 3 : ℝ) * (5 / 3 : ℝ) :=
      mul_le_mul hzj.le hza.le hza0.le (by norm_num)
    exact div_le_div₀ (by positivity) h1 zero_lt_one hzm.le
  have hpi_bd : (39 : ℝ) < (2 * π) ^ 2 := thirtyNine_lt_two_pi_sq
  have hnum_bd : 2 * (zetaVal j * zetaVal a / zetaVal m) / (2 * π) ^ 2 ≤ 50 / 351 := by
    have h1 : 2 * (zetaVal j * zetaVal a / zetaVal m) ≤ 50 / 9 := by linarith
    have h2 : 2 * (zetaVal j * zetaVal a / zetaVal m) / (2 * π) ^ 2 ≤ (50 / 9 : ℝ) / 39 :=
      div_le_div₀ (by positivity) h1 (by norm_num) hpi_bd.le
    linarith
  exact div_le_div_of_nonneg_right hnum_bd hcho_pos.le

-- 2. Binomial sum bound S(m) <= 1/3

lemma choose_ge_four {N r : ℕ} (hr4 : 4 ≤ r) (hrN : r + 4 ≤ N) :
    Nat.choose N 4 ≤ Nat.choose N r := by
  have hrec : ∀ k, k < N → (k + 1) * Nat.choose N (k + 1) = (N - k) * Nat.choose N k := by
    intro k hkN
    have h1 := Nat.choose_mul_factorial_mul_factorial (show k + 1 ≤ N by omega)
    have h2 := Nat.choose_mul_factorial_mul_factorial (show k ≤ N by omega)
    have hnk : N - k = (N - (k + 1)) + 1 := by omega
    have hk1 : Nat.factorial (k + 1) = (k + 1) * Nat.factorial k := Nat.factorial_succ k
    have hnk1 : Nat.factorial (N - k) = (N - k) * Nat.factorial (N - (k + 1)) := by
      conv_lhs => rw [hnk, Nat.factorial_succ]
      rw [← hnk]
    have hpos : 0 < Nat.factorial k * Nat.factorial (N - (k + 1)) :=
      Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
    have hmul : (Nat.factorial k * Nat.factorial (N - (k + 1))) *
        ((k + 1) * Nat.choose N (k + 1)) =
        (Nat.factorial k * Nat.factorial (N - (k + 1))) *
        ((N - k) * Nat.choose N k) := by
      calc (Nat.factorial k * Nat.factorial (N - (k + 1))) * ((k + 1) * Nat.choose N (k + 1))
          = Nat.choose N (k + 1) * ((k + 1) * Nat.factorial k) * Nat.factorial (N - (k + 1)) := by ring
        _ = Nat.choose N (k + 1) * Nat.factorial (k + 1) * Nat.factorial (N - (k + 1)) := by rw [hk1]
        _ = Nat.factorial N := h1
        _ = Nat.choose N k * Nat.factorial k * Nat.factorial (N - k) := h2.symm
        _ = Nat.choose N k * Nat.factorial k * ((N - k) * Nat.factorial (N - (k + 1))) := by rw [hnk1]
        _ = (Nat.factorial k * Nat.factorial (N - (k + 1))) * ((N - k) * Nat.choose N k) := by ring
    exact Nat.mul_left_cancel hpos hmul
  have hstep : ∀ k, 4 ≤ k → 2 * k + 1 ≤ N → Nat.choose N k ≤ Nat.choose N (k + 1) := by
    intro k _ hkN
    have hr := hrec k (by omega)
    have hle : k + 1 ≤ N - k := by omega
    nlinarith
  have hmono : ∀ a b, 4 ≤ a → a ≤ b → 2 * b ≤ N → Nat.choose N a ≤ Nat.choose N b := by
    intro a b ha hab hbN
    induction b with
    | zero => omega
    | succ b ih =>
      rcases eq_or_lt_of_le hab with rfl | hlt
      · exact le_rfl
      · exact (ih (by omega) (by omega)).trans (hstep b (by omega) (by omega))
  by_cases hr_half : 2 * r ≤ N
  · exact hmono 4 r le_rfl hr4 hr_half
  · rw [← Nat.choose_symm (show r ≤ N by omega)]
    exact hmono 4 (N - r) le_rfl (by omega) (by omega)

lemma choose_four_eq {N : ℕ} (_hN : 4 ≤ N) :
    24 * Nat.choose N 4 = N * (N - 1) * (N - 2) * (N - 3) := by
  have h := Nat.descFactorial_eq_factorial_mul_choose N 4
  rw [show Nat.factorial 4 = 24 by decide] at h
  rw [← h, Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_succ,
    Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.sub_zero]
  ring

lemma binom_sum_le_third {m : ℕ} (hm : 2 ≤ m) :
    ∑ j ∈ Ico 1 m, (((2 * j - 1 : ℕ) : ℝ) / ((2 * m - 1 : ℕ) : ℝ)) /
        ((Nat.choose (2 * m - 2) (2 * j - 2)) : ℝ) ≤ 1 / 3 := by
  rcases eq_or_lt_of_le hm with rfl | hm3
  · rw [show Ico 1 2 = {1} by decide, sum_singleton]
    norm_num
  rcases eq_or_lt_of_le (show 3 ≤ m by omega) with rfl | hm4
  · rw [show Ico 1 3 = {1, 2} by decide, sum_pair (by decide)]
    norm_num [Nat.choose]
  have hsplit1 : ∑ j ∈ Ico 1 m, (((2 * j - 1 : ℕ) : ℝ) / ((2 * m - 1 : ℕ) : ℝ)) /
        ((Nat.choose (2 * m - 2) (2 * j - 2)) : ℝ) =
      (((2 * 1 - 1 : ℕ) : ℝ) / ((2 * m - 1 : ℕ) : ℝ)) / ((Nat.choose (2 * m - 2) (2 * 1 - 2)) : ℝ) +
      (((2 * 2 - 1 : ℕ) : ℝ) / ((2 * m - 1 : ℕ) : ℝ)) / ((Nat.choose (2 * m - 2) (2 * 2 - 2)) : ℝ) +
      (((2 * (m - 1) - 1 : ℕ) : ℝ) / ((2 * m - 1 : ℕ) : ℝ)) /
        ((Nat.choose (2 * m - 2) (2 * (m - 1) - 2)) : ℝ) +
      ∑ j ∈ Ico 3 (m - 1), (((2 * j - 1 : ℕ) : ℝ) / ((2 * m - 1 : ℕ) : ℝ)) /
        ((Nat.choose (2 * m - 2) (2 * j - 2)) : ℝ) := by
    rw [Finset.sum_eq_sum_Ico_succ_bot (show 1 < m by omega)]
    rw [Finset.sum_eq_sum_Ico_succ_bot (show 2 < m by omega)]
    rw [show (2 + 1 : ℕ) = 3 by rfl]
    conv_lhs =>
      rhs; rhs
      rw [show m = (m - 1) + 1 by omega, Finset.sum_Ico_succ_top (show 3 ≤ m - 1 by omega),
        ← show m = (m - 1) + 1 by omega]
    ring
  rw [hsplit1]
  have hm_real : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm4
  have ht1 : (((2 * 1 - 1 : ℕ) : ℝ) / ((2 * m - 1 : ℕ) : ℝ)) /
      ((Nat.choose (2 * m - 2) (2 * 1 - 2)) : ℝ) ≤ 1 / 7 := by
    simp only [Nat.mul_one, Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, div_one]
    have h7 : (7 : ℝ) ≤ ((2 * m - 1 : ℕ) : ℝ) := by
      have : 7 ≤ 2 * m - 1 := by omega
      exact_mod_cast this
    rw [show (2 - 1 : ℕ) = 1 by decide, Nat.cast_one]
    exact div_le_div₀ (by norm_num) (le_refl (1 : ℝ)) (by norm_num) h7
  have hch2_eq : 2 * Nat.choose (2 * m - 2) 2 = (2 * m - 2) * (2 * m - 3) := by
    have h := Nat.descFactorial_eq_factorial_mul_choose (2 * m - 2) 2
    rw [show Nat.factorial 2 = 2 by decide, Nat.descFactorial_succ, Nat.descFactorial_succ,
      Nat.descFactorial_zero, Nat.sub_zero, show 2 * m - 2 - 1 = 2 * m - 3 by omega] at h
    nlinarith
  have ht2 : (((2 * 2 - 1 : ℕ) : ℝ) / ((2 * m - 1 : ℕ) : ℝ)) /
      ((Nat.choose (2 * m - 2) (2 * 2 - 2)) : ℝ) ≤ 1 / 35 := by
    rw [show 2 * 2 - 1 = 3 by decide, show 2 * 2 - 2 = 2 by decide]
    have hch_ge : (15 : ℝ) ≤ (Nat.choose (2 * m - 2) 2 : ℝ) := by
      have h1 : 30 ≤ (2 * m - 2) * (2 * m - 3) := by
        have h_a : 6 ≤ 2 * m - 2 := by omega
        have h_b : 5 ≤ 2 * m - 3 := by omega
        nlinarith
      rw [← hch2_eq] at h1
      have h2 : 15 ≤ Nat.choose (2 * m - 2) 2 := by omega
      exact_mod_cast h2
    have h7 : (7 : ℝ) ≤ ((2 * m - 1 : ℕ) : ℝ) := by
      have : 7 ≤ 2 * m - 1 := by omega
      exact_mod_cast this
    have hnum : (3 : ℝ) / ((2 * m - 1 : ℕ) : ℝ) ≤ 3 / 7 :=
      div_le_div₀ (by norm_num) (le_refl (3 : ℝ)) (by norm_num) h7
    have hdiv : (3 : ℝ) / ((2 * m - 1 : ℕ) : ℝ) / (Nat.choose (2 * m - 2) 2 : ℝ) ≤
        (3 / 7 : ℝ) / 15 :=
      div_le_div₀ (by positivity) hnum (by norm_num) hch_ge
    linarith
  have ht3 : (((2 * (m - 1) - 1 : ℕ) : ℝ) / ((2 * m - 1 : ℕ) : ℝ)) /
      ((Nat.choose (2 * m - 2) (2 * (m - 1) - 2)) : ℝ) ≤ 1 / 15 := by
    have hsymm : Nat.choose (2 * m - 2) (2 * (m - 1) - 2) = Nat.choose (2 * m - 2) 2 := by
      have h1 : (2 * m - 2) - 2 = 2 * (m - 1) - 2 := by omega
      rw [← h1, Nat.choose_symm (by omega)]
    rw [hsymm]
    have hnum : ((2 * (m - 1) - 1 : ℕ) : ℝ) / ((2 * m - 1 : ℕ) : ℝ) ≤ 1 := by
      have hle : 2 * (m - 1) - 1 ≤ 2 * m - 1 := by omega
      have hpos : (0 : ℝ) < ((2 * m - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      exact (div_le_one hpos).mpr (by exact_mod_cast hle)
    have hch_ge : (15 : ℝ) ≤ (Nat.choose (2 * m - 2) 2 : ℝ) := by
      have h1 : 30 ≤ (2 * m - 2) * (2 * m - 3) := by
        have h_a : 6 ≤ 2 * m - 2 := by omega
        have h_b : 5 ≤ 2 * m - 3 := by omega
        nlinarith
      rw [← hch2_eq] at h1
      have h2 : 15 ≤ Nat.choose (2 * m - 2) 2 := by omega
      exact_mod_cast h2
    have hdiv := div_le_div₀ (by positivity) hnum (by norm_num) hch_ge
    linarith
  have ht4 : ∑ j ∈ Ico 3 (m - 1), (((2 * j - 1 : ℕ) : ℝ) / ((2 * m - 1 : ℕ) : ℝ)) /
      ((Nat.choose (2 * m - 2) (2 * j - 2)) : ℝ) ≤ 3 / 35 := by
    by_cases hm5 : m = 4
    · subst hm5
      simp
      norm_num
    · have hm5' : 5 ≤ m := by omega
      have hterm : ∀ j ∈ Ico 3 (m - 1),
          (((2 * j - 1 : ℕ) : ℝ) / ((2 * m - 1 : ℕ) : ℝ)) /
            ((Nat.choose (2 * m - 2) (2 * j - 2)) : ℝ) ≤
          1 / ((Nat.choose (2 * m - 2) 4) : ℝ) := by
        intro j hj
        rw [mem_Ico] at hj
        have hnum : ((2 * j - 1 : ℕ) : ℝ) / ((2 * m - 1 : ℕ) : ℝ) ≤ 1 := by
          have hpos : (0 : ℝ) < ((2 * m - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
          exact (div_le_one hpos).mpr (by exact_mod_cast (by omega : 2 * j - 1 ≤ 2 * m - 1))
        have hch : Nat.choose (2 * m - 2) 4 ≤ Nat.choose (2 * m - 2) (2 * j - 2) :=
          choose_ge_four (by omega) (by omega)
        have hch4_pos : (0 : ℝ) < (Nat.choose (2 * m - 2) 4 : ℝ) :=
          Nat.cast_pos.mpr (Nat.choose_pos (by omega))
        exact div_le_div₀ (by positivity) hnum hch4_pos (by exact_mod_cast hch)
      have hsum_le : ∑ j ∈ Ico 3 (m - 1), (((2 * j - 1 : ℕ) : ℝ) / ((2 * m - 1 : ℕ) : ℝ)) /
            ((Nat.choose (2 * m - 2) (2 * j - 2)) : ℝ) ≤
          ((m - 4 : ℕ) : ℝ) / ((Nat.choose (2 * m - 2) 4) : ℝ) := by
        calc ∑ j ∈ Ico 3 (m - 1), (((2 * j - 1 : ℕ) : ℝ) / ((2 * m - 1 : ℕ) : ℝ)) /
              ((Nat.choose (2 * m - 2) (2 * j - 2)) : ℝ)
            ≤ ∑ _j ∈ Ico 3 (m - 1), (1 / ((Nat.choose (2 * m - 2) 4) : ℝ)) := sum_le_sum hterm
          _ = ((m - 4 : ℕ) : ℝ) / ((Nat.choose (2 * m - 2) 4) : ℝ) := by
              rw [sum_const, Nat.card_Ico, show m - 1 - 3 = m - 4 by omega, nsmul_eq_mul,
                mul_one_div]
      refine hsum_le.trans ?_
      have hch4 := choose_four_eq (show 4 ≤ 2 * m - 2 by omega)
      have hbound_nat : 35 * (m - 4) ≤ 3 * Nat.choose (2 * m - 2) 4 := by
        have h1 : 4 ≤ m - 1 := by omega
        have h2 : 7 ≤ 2 * m - 3 := by omega
        have h3 : 5 ≤ 2 * m - 5 := by omega
        have h12 : 28 ≤ (m - 1) * (2 * m - 3) := by nlinarith
        have h123 : 140 ≤ (m - 1) * (2 * m - 3) * (2 * m - 5) := by nlinarith
        have ha : m - 4 ≤ m - 2 := by omega
        have h70 : 70 * (m - 4) ≤ (m - 1) * (2 * m - 3) * (2 * m - 5) * (m - 2) :=
          Nat.mul_le_mul (by omega) ha
        have heq1 : (2 * m - 2) = 2 * (m - 1) := by omega
        have heq2 : (2 * m - 4) = 2 * (m - 2) := by omega
        have hprod : 3 * (2 * m - 2) * (2 * m - 3) * (2 * m - 4) * (2 * m - 5) =
            12 * ((m - 1) * (2 * m - 3) * (2 * m - 5) * (m - 2)) := by
          rw [heq1, heq2]; ring
        have hlin : 35 * 24 * (m - 4) ≤ 3 * (24 * Nat.choose (2 * m - 2) 4) := by
          rw [show 2 * m - 2 - 1 = 2 * m - 3 by omega,
            show 2 * m - 2 - 2 = 2 * m - 4 by omega,
            show 2 * m - 2 - 3 = 2 * m - 5 by omega] at hch4
          rw [hch4, show 3 * ((2 * m - 2) * (2 * m - 3) * (2 * m - 4) * (2 * m - 5)) =
            3 * (2 * m - 2) * (2 * m - 3) * (2 * m - 4) * (2 * m - 5) by ring, hprod]
          omega
        omega
      have hch4_pos : (0 : ℝ) < (Nat.choose (2 * m - 2) 4 : ℝ) :=
        Nat.cast_pos.mpr (Nat.choose_pos (by omega))
      have hbound_real : (35 : ℝ) * ((m - 4 : ℕ) : ℝ) ≤ 3 * (Nat.choose (2 * m - 2) 4 : ℝ) := by
        exact_mod_cast hbound_nat
      rw [div_le_div_iff₀ hch4_pos (by norm_num)]
      linarith
  linarith

-- 3. Recurrence rewrites and strong induction for c n

lemma c_zero_eq : c 0 = 1 := by simp [c]

lemma c_one_eq : c 1 = 1 / 12 := by
  rw [show (1 : ℕ) = 0 + 1 by rfl, c]
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => (((i : ℕ) : ℚ) + 1) * g (i + 1) * c (0 - i))]
  rw [sum_range_one, Nat.cast_zero, zero_add, Nat.sub_zero, c_zero_eq]
  norm_num [g, bernoulli_eq_bernoulli'_of_ne_one, bernoulli'_two]

lemma g_even_eq_zero {k : ℕ} (hk : k % 2 = 0) : g k = 0 := by
  simp [g, hk]

lemma c_odd_eq {m : ℕ} (hm : 2 ≤ m) :
    c (2 * m - 1) = g (2 * m - 1) +
      (∑ j ∈ Ico 1 m, ((2 * j - 1 : ℕ) : ℚ) * g (2 * j - 1) * c (2 * (m - j))) /
        ((2 * m - 1 : ℕ) : ℚ) := by
  have hm2 : 2 * m - 1 = (2 * m - 2) + 1 := by omega
  conv_lhs => rw [hm2, c]
  have hden : ((2 * m - 2 : ℕ) : ℚ) + 1 = ((2 * m - 1 : ℕ) : ℚ) := by
    norm_cast; omega
  rw [hden]
  have hsum_split :
      ∑ i : Fin ((2 * m - 2) + 1), (((i : ℕ) : ℚ) + 1) * g ((i : ℕ) + 1) * c (2 * m - 2 - (i : ℕ)) =
      ((2 * m - 1 : ℕ) : ℚ) * g (2 * m - 1) * c 0 +
      ∑ j ∈ Ico 1 m, ((2 * j - 1 : ℕ) : ℚ) * g (2 * j - 1) * c (2 * (m - j)) := by
    rw [Fin.sum_univ_eq_sum_range (fun i : ℕ =>
      (((i : ℕ) : ℚ) + 1) * g (i + 1) * c (2 * m - 2 - i))]
    have hrange : (∑ i ∈ range ((2 * m - 2) + 1),
        (((i : ℕ) : ℚ) + 1) * g (i + 1) * c (2 * m - 2 - i)) =
        ((2 * m - 1 : ℕ) : ℚ) * g (2 * m - 1) * c 0 +
        ∑ i ∈ range (2 * m - 2), (((i : ℕ) : ℚ) + 1) * g (i + 1) * c (2 * m - 2 - i) := by
      rw [sum_range_succ, add_comm]
      have h2 : ((2 * m - 2 : ℕ) : ℚ) + 1 = ((2 * m - 1 : ℕ) : ℚ) := by norm_cast; omega
      have h3 : (2 * m - 2) + 1 = 2 * m - 1 := by omega
      have h4 : 2 * m - 2 - (2 * m - 2) = 0 := by omega
      rw [h2, h3, h4]
    rw [hrange]
    congr 1
    have heven_filt : ∑ i ∈ range (2 * m - 2),
          (((i : ℕ) : ℚ) + 1) * g (i + 1) * c (2 * m - 2 - i) =
        ∑ i ∈ (range (2 * m - 2)).filter (fun i => i % 2 = 0),
          (((i : ℕ) : ℚ) + 1) * g (i + 1) * c (2 * m - 2 - i) := by
      rw [← sum_filter_add_sum_filter_not (range (2 * m - 2)) (fun i => i % 2 = 0)]
      have hzero : ∑ i ∈ (range (2 * m - 2)).filter (fun i => ¬ i % 2 = 0),
          (((i : ℕ) : ℚ) + 1) * g (i + 1) * c (2 * m - 2 - i) = 0 := by
        refine sum_eq_zero fun i hi => ?_
        rw [mem_filter] at hi
        have hmod : (i + 1) % 2 = 0 := by omega
        rw [g_even_eq_zero hmod, mul_zero, zero_mul]
      rw [hzero, add_zero]
    rw [heven_filt]
    refine sum_bij (fun i _ => i / 2 + 1) ?_ ?_ ?_ ?_
    · intro i hi
      rw [mem_filter, mem_range] at hi
      rw [mem_Ico]
      omega
    · intro i₁ hi₁ i₂ hi₂ heq
      rw [mem_filter] at hi₁ hi₂
      omega
    · intro j hj
      rw [mem_Ico] at hj
      refine ⟨2 * j - 2, mem_filter.mpr ⟨mem_range.mpr (by omega), by omega⟩, by omega⟩
    · intro i hi
      rw [mem_filter, mem_range] at hi
      have h1 : 2 * (i / 2 + 1) - 1 = i + 1 := by omega
      have h2 : 2 * (m - (i / 2 + 1)) = 2 * m - 2 - i := by omega
      rw [h1, h2]
      push_cast [show 1 ≤ 2 * (i / 2 + 1) by omega]
      have h3 : (((i : ℕ) : ℚ) + 1) = ((2 * (i / 2 + 1) - 1 : ℕ) : ℚ) := by
        norm_cast; omega
      rw [h3]
  rw [hsum_split, c_zero_eq, mul_one, add_div]
  have hne : ((2 * m - 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [mul_div_cancel_left₀ _ hne]

lemma c_even_eq {m : ℕ} (hm : 2 ≤ m) :
    c (2 * m) = (((2 * m - 1 : ℕ) : ℚ) / ((2 * m : ℕ) : ℚ)) * (1 / 12) * g (2 * m - 1) +
      (∑ j ∈ Ico 1 m, ((2 * j - 1 : ℕ) : ℚ) * g (2 * j - 1) * c (2 * (m - j) + 1)) /
        ((2 * m : ℕ) : ℚ) := by
  have hm2 : 2 * m = (2 * m - 1) + 1 := by omega
  conv_lhs => rw [hm2, c]
  have hden : ((2 * m - 1 : ℕ) : ℚ) + 1 = ((2 * m : ℕ) : ℚ) := by
    norm_cast; omega
  rw [hden]
  have hsum_split :
      ∑ i : Fin ((2 * m - 1) + 1), (((i : ℕ) : ℚ) + 1) * g ((i : ℕ) + 1) * c (2 * m - 1 - (i : ℕ)) =
      ((2 * m - 1 : ℕ) : ℚ) * g (2 * m - 1) * c 1 +
      ∑ j ∈ Ico 1 m, ((2 * j - 1 : ℕ) : ℚ) * g (2 * j - 1) * c (2 * (m - j) + 1) := by
    rw [Fin.sum_univ_eq_sum_range (fun i : ℕ =>
      (((i : ℕ) : ℚ) + 1) * g (i + 1) * c (2 * m - 1 - i))]
    have hrange1 : ∑ i ∈ range ((2 * m - 1) + 1),
          (((i : ℕ) : ℚ) + 1) * g (i + 1) * c (2 * m - 1 - i) =
        ∑ i ∈ range (2 * m - 1), (((i : ℕ) : ℚ) + 1) * g (i + 1) * c (2 * m - 1 - i) := by
      rw [sum_range_succ]
      have hmod : ((2 * m - 1) + 1) % 2 = 0 := by omega
      rw [g_even_eq_zero hmod, mul_zero, zero_mul, add_zero]
    rw [hrange1]
    have h2 : 2 * m - 1 = (2 * m - 2) + 1 := by omega
    have hrange2 : ∑ i ∈ range (2 * m - 1),
          (((i : ℕ) : ℚ) + 1) * g (i + 1) * c (2 * m - 1 - i) =
        ((2 * m - 1 : ℕ) : ℚ) * g (2 * m - 1) * c 1 +
        ∑ i ∈ range (2 * m - 2), (((i : ℕ) : ℚ) + 1) * g (i + 1) * c (2 * m - 1 - i) := by
      rw [h2, sum_range_succ, add_comm]
      have h3 : ((2 * m - 2 : ℕ) : ℚ) + 1 = ((2 * m - 1 : ℕ) : ℚ) := by norm_cast; omega
      have h4 : (2 * m - 2) + 1 = 2 * m - 1 := by omega
      have h5 : 2 * m - 1 - (2 * m - 2) = 1 := by omega
      rw [h3, h4, h5]
    rw [hrange2]
    congr 1
    have heven_filt : ∑ i ∈ range (2 * m - 2),
          (((i : ℕ) : ℚ) + 1) * g (i + 1) * c (2 * m - 1 - i) =
        ∑ i ∈ (range (2 * m - 2)).filter (fun i => i % 2 = 0),
          (((i : ℕ) : ℚ) + 1) * g (i + 1) * c (2 * m - 1 - i) := by
      rw [← sum_filter_add_sum_filter_not (range (2 * m - 2)) (fun i => i % 2 = 0)]
      have hzero : ∑ i ∈ (range (2 * m - 2)).filter (fun i => ¬ i % 2 = 0),
          (((i : ℕ) : ℚ) + 1) * g (i + 1) * c (2 * m - 1 - i) = 0 := by
        refine sum_eq_zero fun i hi => ?_
        rw [mem_filter] at hi
        have hmod : (i + 1) % 2 = 0 := by omega
        rw [g_even_eq_zero hmod, mul_zero, zero_mul]
      rw [hzero, add_zero]
    rw [heven_filt]
    refine sum_bij (fun i _ => i / 2 + 1) ?_ ?_ ?_ ?_
    · intro i hi
      rw [mem_filter, mem_range] at hi
      rw [mem_Ico]
      omega
    · intro i₁ hi₁ i₂ hi₂ heq
      rw [mem_filter] at hi₁ hi₂
      omega
    · intro j hj
      rw [mem_Ico] at hj
      refine ⟨2 * j - 2, mem_filter.mpr ⟨mem_range.mpr (by omega), by omega⟩, by omega⟩
    · intro i hi
      rw [mem_filter, mem_range] at hi
      have h1 : 2 * (i / 2 + 1) - 1 = i + 1 := by omega
      have h2 : 2 * (m - (i / 2 + 1)) + 1 = 2 * m - 1 - i := by omega
      rw [h1, h2]
      push_cast
      rfl
  rw [hsum_split, c_one_eq, add_div]
  ring

theorem c_sign_and_bound : ∀ n : ℕ, 1 ≤ n →
    (Odd n → 0 < (-1 : ℝ) ^ ((n + 1) / 2 + 1) * (c n : ℝ) ∧
      |(c n : ℝ)| ≤ (3 / 2 : ℝ) * |((g n : ℚ) : ℝ)|) ∧
    (Even n → 0 < (-1 : ℝ) ^ (n / 2 + 1) * (c n : ℝ) ∧
      |(c n : ℝ)| ≤ (1 / 6 : ℝ) * |((g (n - 1) : ℚ) : ℝ)|) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn1
    rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨k, rfl⟩
    · -- Even case: n = m + m = 2 * m
      have hm_eq : m + m = 2 * m := by omega
      rw [hm_eq]
      refine ⟨fun hodd => absurd hodd (by simp), fun _ => ?_⟩
      rcases eq_or_lt_of_le (by omega : 1 ≤ m) with rfl | hm2
      · -- m = 1, n = 2
        have hc2 : c 2 = 1 / 288 := by
          rw [show (2 : ℕ) = 1 + 1 by rfl, c]
          rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => (((i : ℕ) : ℚ) + 1) * g (i + 1) * c (1 - i))]
          rw [sum_range_succ, sum_range_one]
          norm_num [c_one_eq, c_zero_eq, g, bernoulli_eq_bernoulli'_of_ne_one, bernoulli'_two]
        have hg1 : g 1 = 1 / 12 := by
          norm_num [g, bernoulli_eq_bernoulli'_of_ne_one, bernoulli'_two]
        rw [show 2 * 1 / 2 + 1 = 2 by decide, show 2 * 1 - 1 = 1 by decide, hc2, hg1]
        norm_num
      · -- m >= 2, n = 2 * m
        have hce := c_even_eq hm2
        have hce_real : (c (2 * m) : ℝ) =
            (((2 * m - 1 : ℕ) : ℝ) / ((2 * m : ℕ) : ℝ)) * (1 / 12 : ℝ) * ((g (2 * m - 1) : ℚ) : ℝ) +
            (∑ j ∈ Ico 1 m, ((2 * j - 1 : ℕ) : ℝ) * ((g (2 * j - 1) : ℚ) : ℝ) *
              (c (2 * (m - j) + 1) : ℝ)) / ((2 * m : ℕ) : ℝ) := by
          have h := congr_arg (Rat.cast (K := ℝ)) hce
          push_cast at h
          rw [show (2 : ℝ) * (m : ℝ) = ((2 * m : ℕ) : ℝ) by push_cast; rfl] at h
          exact h
        let lead : ℝ := (((2 * m - 1 : ℕ) : ℝ) / ((2 * m : ℕ) : ℝ)) * (1 / 12 : ℝ) *
          ((g (2 * m - 1) : ℚ) : ℝ)
        have hlead_sign : 0 < (-1 : ℝ) ^ (m + 1) * lead := by
          dsimp [lead]
          have h1 : (0 : ℝ) < ((2 * m - 1 : ℕ) : ℝ) / ((2 * m : ℕ) : ℝ) * (1 / 12 : ℝ) := by
            have ha : (0 : ℝ) < ((2 * m - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
            have hb : (0 : ℝ) < ((2 * m : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
            positivity
          have hgs := g_odd_sign (show 1 ≤ m by omega)
          have heq : (-1 : ℝ) ^ (m + 1) *
              ((((2 * m - 1 : ℕ) : ℝ) / ((2 * m : ℕ) : ℝ)) * (1 / 12 : ℝ) *
                ((g (2 * m - 1) : ℚ) : ℝ)) =
              (((2 * m - 1 : ℕ) : ℝ) / ((2 * m : ℕ) : ℝ) * (1 / 12 : ℝ)) *
                ((-1 : ℝ) ^ (m + 1) * ((g (2 * m - 1) : ℚ) : ℝ)) := by ring
          rw [heq]
          exact mul_pos h1 hgs
        have hlead_abs : |lead| =
            (((2 * m - 1 : ℕ) : ℝ) / ((2 * m : ℕ) : ℝ)) * (1 / 12 : ℝ) *
              |((g (2 * m - 1) : ℚ) : ℝ)| := by
          dsimp [lead]
          rw [abs_mul, abs_of_pos]
          have ha : (0 : ℝ) < ((2 * m - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
          have hb : (0 : ℝ) < ((2 * m : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
          positivity
        have hlead_pos : 0 < |lead| := by
          rw [hlead_abs]
          have ha : (0 : ℝ) < ((2 * m - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
          have hb : (0 : ℝ) < ((2 * m : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
          have hgp := g_odd_abs_pos (show 1 ≤ m by omega)
          positivity
        have herr_bd : |(c (2 * m) : ℝ) - lead| ≤ (100 / 117 : ℝ) * |lead| := by
          have hsub : (c (2 * m) : ℝ) - lead =
              (∑ j ∈ Ico 1 m, ((2 * j - 1 : ℕ) : ℝ) * ((g (2 * j - 1) : ℚ) : ℝ) *
                (c (2 * (m - j) + 1) : ℝ)) / ((2 * m : ℕ) : ℝ) := by
            rw [hce_real]; dsimp [lead]; ring
          rw [hsub, abs_div, abs_of_pos (Nat.cast_pos.mpr (by omega) : (0 : ℝ) < ((2 * m : ℕ) : ℝ))]
          have hsum_abs : |∑ j ∈ Ico 1 m, ((2 * j - 1 : ℕ) : ℝ) * ((g (2 * j - 1) : ℚ) : ℝ) *
                (c (2 * (m - j) + 1) : ℝ)| ≤
              ∑ j ∈ Ico 1 m, ((2 * j - 1 : ℕ) : ℝ) * |((g (2 * j - 1) : ℚ) : ℝ)| *
                ((3 / 2 : ℝ) * |((g (2 * (m - j) + 1) : ℚ) : ℝ)|) := by
            refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj => ?_)
            rw [mem_Ico] at hj
            rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
            have hih_j := (ih (2 * (m - j) + 1) (by omega) (by omega)).1 ⟨m - j, by omega⟩ |>.2
            exact mul_le_mul_of_nonneg_left hih_j (by positivity)
          have hterm_bd : ∀ j ∈ Ico 1 m,
              ((2 * j - 1 : ℕ) : ℝ) * |((g (2 * j - 1) : ℚ) : ℝ)| *
                ((3 / 2 : ℝ) * |((g (2 * (m - j) + 1) : ℚ) : ℝ)|) / ((2 * m : ℕ) : ℝ) ≤
              |lead| * (12 * (3 / 2 : ℝ) * (50 / 351 : ℝ)) *
                ((((2 * j - 1 : ℕ) : ℝ) / ((2 * m - 1 : ℕ) : ℝ)) /
                  ((Nat.choose (2 * m - 2) (2 * j - 2)) : ℝ)) := by
            intro j hj
            rw [mem_Ico] at hj
            have hratio := g_prod_ratio_odd_gap hj.1 hj.2
            have hgp := g_odd_abs_pos (show 1 ≤ m by omega)
            have hprod : |((g (2 * j - 1) : ℚ) : ℝ)| * |((g (2 * (m - j) + 1) : ℚ) : ℝ)| ≤
                |((g (2 * m - 1) : ℚ) : ℝ)| * ((50 / 351 : ℝ) /
                  ((Nat.choose (2 * m - 2) (2 * j - 2)) : ℝ)) := by
              rw [div_le_iff₀ hgp] at hratio
              exact hratio.trans_eq (mul_comm _ _)
            have hm1_pos : (0 : ℝ) < ((2 * m - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
            have hm0_pos : (0 : ℝ) < ((2 * m : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
            have hj_nn : (0 : ℝ) ≤ ((2 * j - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
            calc ((2 * j - 1 : ℕ) : ℝ) * |((g (2 * j - 1) : ℚ) : ℝ)| *
                  ((3 / 2 : ℝ) * |((g (2 * (m - j) + 1) : ℚ) : ℝ)|) / ((2 * m : ℕ) : ℝ)
                = ((2 * j - 1 : ℕ) : ℝ) * (3 / 2 : ℝ) *
                    (|((g (2 * j - 1) : ℚ) : ℝ)| * |((g (2 * (m - j) + 1) : ℚ) : ℝ)|) /
                    ((2 * m : ℕ) : ℝ) := by ring
              _ ≤ ((2 * j - 1 : ℕ) : ℝ) * (3 / 2 : ℝ) *
                    (|((g (2 * m - 1) : ℚ) : ℝ)| * ((50 / 351 : ℝ) /
                      ((Nat.choose (2 * m - 2) (2 * j - 2)) : ℝ))) /
                    ((2 * m : ℕ) : ℝ) := by
                  gcongr
              _ = (((2 * m - 1 : ℕ) : ℝ) / ((2 * m : ℕ) : ℝ) * (1 / 12 : ℝ) *
                    |((g (2 * m - 1) : ℚ) : ℝ)|) *
                    (12 * (3 / 2 : ℝ) * (50 / 351 : ℝ)) *
                    ((((2 * j - 1 : ℕ) : ℝ) / ((2 * m - 1 : ℕ) : ℝ)) /
                      ((Nat.choose (2 * m - 2) (2 * j - 2)) : ℝ)) := by
                  field_simp [hm1_pos.ne', hm0_pos.ne']
              _ = |lead| * (12 * (3 / 2 : ℝ) * (50 / 351 : ℝ)) *
                    ((((2 * j - 1 : ℕ) : ℝ) / ((2 * m - 1 : ℕ) : ℝ)) /
                      ((Nat.choose (2 * m - 2) (2 * j - 2)) : ℝ)) := by
                  rw [hlead_abs]
          have h2m_pos : (0 : ℝ) < ((2 * m : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
          calc |∑ j ∈ Ico 1 m, ((2 * j - 1 : ℕ) : ℝ) * ((g (2 * j - 1) : ℚ) : ℝ) *
                  (c (2 * (m - j) + 1) : ℝ)| / ((2 * m : ℕ) : ℝ)
              ≤ (∑ j ∈ Ico 1 m, ((2 * j - 1 : ℕ) : ℝ) * |((g (2 * j - 1) : ℚ) : ℝ)| *
                  ((3 / 2 : ℝ) * |((g (2 * (m - j) + 1) : ℚ) : ℝ)|)) / ((2 * m : ℕ) : ℝ) :=
                div_le_div_of_nonneg_right hsum_abs h2m_pos.le
            _ = ∑ j ∈ Ico 1 m, ((2 * j - 1 : ℕ) : ℝ) * |((g (2 * j - 1) : ℚ) : ℝ)| *
                  ((3 / 2 : ℝ) * |((g (2 * (m - j) + 1) : ℚ) : ℝ)|) / ((2 * m : ℕ) : ℝ) := by
                rw [sum_div]
            _ ≤ ∑ j ∈ Ico 1 m, |lead| * (12 * (3 / 2 : ℝ) * (50 / 351 : ℝ)) *
                  ((((2 * j - 1 : ℕ) : ℝ) / ((2 * m - 1 : ℕ) : ℝ)) /
                    ((Nat.choose (2 * m - 2) (2 * j - 2)) : ℝ)) := sum_le_sum hterm_bd
            _ = |lead| * (12 * (3 / 2 : ℝ) * (50 / 351 : ℝ)) *
                  ∑ j ∈ Ico 1 m, (((2 * j - 1 : ℕ) : ℝ) / ((2 * m - 1 : ℕ) : ℝ)) /
                    ((Nat.choose (2 * m - 2) (2 * j - 2)) : ℝ) := by
                rw [← mul_sum]
            _ ≤ |lead| * (12 * (3 / 2 : ℝ) * (50 / 351 : ℝ)) * (1 / 3 : ℝ) := by
                gcongr
                exact binom_sum_le_third hm2
            _ = (100 / 117 : ℝ) * |lead| := by ring
        have hlt_lead : |(c (2 * m) : ℝ) - lead| < |lead| := by linarith
        refine ⟨?_, ?_⟩
        · rw [show 2 * m / 2 + 1 = m + 1 by omega]
          have hdist : (-1 : ℝ) ^ (m + 1) * lead - |lead| < (-1 : ℝ) ^ (m + 1) * (c (2 * m) : ℝ) := by
            have hdiff : |(-1 : ℝ) ^ (m + 1) * (c (2 * m) : ℝ) - (-1 : ℝ) ^ (m + 1) * lead| < |lead| := by
              rw [← mul_sub, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
              exact hlt_lead
            linarith [neg_abs_le ((-1 : ℝ) ^ (m + 1) * (c (2 * m) : ℝ) - (-1 : ℝ) ^ (m + 1) * lead)]
          have habs_lead : |lead| = (-1 : ℝ) ^ (m + 1) * lead := by
            calc |lead| = 1 * |lead| := (one_mul _).symm
              _ = |(-1 : ℝ) ^ (m + 1)| * |lead| := by simp
              _ = |(-1 : ℝ) ^ (m + 1) * lead| := (abs_mul _ _).symm
              _ = (-1 : ℝ) ^ (m + 1) * lead := abs_of_pos hlead_sign
          linarith
        · have hle_2lead : |(c (2 * m) : ℝ)| ≤ 2 * |lead| := by
            have h1 := abs_add_le ((c (2 * m) : ℝ) - lead) lead
            rw [sub_add_cancel] at h1
            linarith
          have h2lead_bd : 2 * |lead| ≤ (1 / 6 : ℝ) * |((g (2 * m - 1) : ℚ) : ℝ)| := by
            rw [hlead_abs]
            have hfrac : ((2 * m - 1 : ℕ) : ℝ) / ((2 * m : ℕ) : ℝ) ≤ 1 := by
              have hpos : (0 : ℝ) < ((2 * m : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
              exact (div_le_one hpos).mpr (by exact_mod_cast (by omega : 2 * m - 1 ≤ 2 * m))
            have hgp := g_odd_abs_pos (show 1 ≤ m by omega)
            nlinarith
          exact hle_2lead.trans h2lead_bd
    · -- Odd case: n = 2 * k + 1
      refine ⟨fun _ => ?_, fun heven => absurd heven (by simp)⟩
      rcases eq_or_lt_of_le (by omega : 0 ≤ k) with rfl | hk1
      · -- k = 0, n = 1
        rw [show 2 * 0 + 1 = 1 by decide, show (1 + 1) / 2 + 1 = 2 by decide, c_one_eq]
        have hg1 : g 1 = 1 / 12 := by
          norm_num [g, bernoulli_eq_bernoulli'_of_ne_one, bernoulli'_two]
        rw [hg1]
        norm_num
      · -- k >= 1, let m = k + 1 >= 2 so 2 * k + 1 = 2 * m - 1
        let m := k + 1
        have hm2 : 2 ≤ m := by omega
        have hn_eq : 2 * k + 1 = 2 * m - 1 := by omega
        rw [hn_eq]
        rw [hn_eq] at ih
        have hco := c_odd_eq hm2
        have hco_real : (c (2 * m - 1) : ℝ) = ((g (2 * m - 1) : ℚ) : ℝ) +
            (∑ j ∈ Ico 1 m, ((2 * j - 1 : ℕ) : ℝ) * ((g (2 * j - 1) : ℚ) : ℝ) *
              (c (2 * (m - j)) : ℝ)) / ((2 * m - 1 : ℕ) : ℝ) := by
          have h := congr_arg (Rat.cast (K := ℝ)) hco
          push_cast at h
          exact h
        have hlead_sign := g_odd_sign (show 1 ≤ m by omega)
        have hlead_pos := g_odd_abs_pos (show 1 ≤ m by omega)
        have herr_bd : |(c (2 * m - 1) : ℝ) - ((g (2 * m - 1) : ℚ) : ℝ)| ≤
            (25 / 81 : ℝ) * |((g (2 * m - 1) : ℚ) : ℝ)| := by
          have hsub : (c (2 * m - 1) : ℝ) - ((g (2 * m - 1) : ℚ) : ℝ) =
              (∑ j ∈ Ico 1 m, ((2 * j - 1 : ℕ) : ℝ) * ((g (2 * j - 1) : ℚ) : ℝ) *
                (c (2 * (m - j)) : ℝ)) / ((2 * m - 1 : ℕ) : ℝ) := by
            rw [hco_real]; ring
          have hm1_pos : (0 : ℝ) < ((2 * m - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
          rw [hsub, abs_div, abs_of_pos hm1_pos]
          have hsum_abs : |∑ j ∈ Ico 1 m, ((2 * j - 1 : ℕ) : ℝ) * ((g (2 * j - 1) : ℚ) : ℝ) *
                (c (2 * (m - j)) : ℝ)| ≤
              ∑ j ∈ Ico 1 m, ((2 * j - 1 : ℕ) : ℝ) * |((g (2 * j - 1) : ℚ) : ℝ)| *
                ((1 / 6 : ℝ) * |((g (2 * (m - j) - 1) : ℚ) : ℝ)|) := by
            refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj => ?_)
            rw [mem_Ico] at hj
            rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
            have hih_j := (ih (2 * (m - j)) (by omega) (by omega)).2 ⟨m - j, by omega⟩ |>.2
            exact mul_le_mul_of_nonneg_left hih_j (by positivity)
          have hterm_bd : ∀ j ∈ Ico 1 m,
              ((2 * j - 1 : ℕ) : ℝ) * |((g (2 * j - 1) : ℚ) : ℝ)| *
                ((1 / 6 : ℝ) * |((g (2 * (m - j) - 1) : ℚ) : ℝ)|) / ((2 * m - 1 : ℕ) : ℝ) ≤
              |((g (2 * m - 1) : ℚ) : ℝ)| * ((1 / 6 : ℝ) * (50 / 9 : ℝ)) *
                ((((2 * j - 1 : ℕ) : ℝ) / ((2 * m - 1 : ℕ) : ℝ)) /
                  ((Nat.choose (2 * m - 2) (2 * j - 2)) : ℝ)) := by
            intro j hj
            rw [mem_Ico] at hj
            have hratio := g_prod_ratio_even_gap hj.1 (show 1 ≤ m - j by omega) (m := m) (by omega)
            have hprod : |((g (2 * j - 1) : ℚ) : ℝ)| * |((g (2 * (m - j) - 1) : ℚ) : ℝ)| ≤
                |((g (2 * m - 1) : ℚ) : ℝ)| * ((50 / 9 : ℝ) /
                  ((Nat.choose (2 * m - 2) (2 * j - 2)) : ℝ)) := by
              rw [div_le_iff₀ hlead_pos] at hratio
              exact hratio.trans_eq (mul_comm _ _)
            calc ((2 * j - 1 : ℕ) : ℝ) * |((g (2 * j - 1) : ℚ) : ℝ)| *
                  ((1 / 6 : ℝ) * |((g (2 * (m - j) - 1) : ℚ) : ℝ)|) / ((2 * m - 1 : ℕ) : ℝ)
                = ((2 * j - 1 : ℕ) : ℝ) * (1 / 6 : ℝ) *
                    (|((g (2 * j - 1) : ℚ) : ℝ)| * |((g (2 * (m - j) - 1) : ℚ) : ℝ)|) /
                    ((2 * m - 1 : ℕ) : ℝ) := by ring
              _ ≤ ((2 * j - 1 : ℕ) : ℝ) * (1 / 6 : ℝ) *
                    (|((g (2 * m - 1) : ℚ) : ℝ)| * ((50 / 9 : ℝ) /
                      ((Nat.choose (2 * m - 2) (2 * j - 2)) : ℝ))) /
                    ((2 * m - 1 : ℕ) : ℝ) := by
                  gcongr
              _ = |((g (2 * m - 1) : ℚ) : ℝ)| * ((1 / 6 : ℝ) * (50 / 9 : ℝ)) *
                    ((((2 * j - 1 : ℕ) : ℝ) / ((2 * m - 1 : ℕ) : ℝ)) /
                      ((Nat.choose (2 * m - 2) (2 * j - 2)) : ℝ)) := by
                  ring
          calc |∑ j ∈ Ico 1 m, ((2 * j - 1 : ℕ) : ℝ) * ((g (2 * j - 1) : ℚ) : ℝ) *
                  (c (2 * (m - j)) : ℝ)| / ((2 * m - 1 : ℕ) : ℝ)
              ≤ (∑ j ∈ Ico 1 m, ((2 * j - 1 : ℕ) : ℝ) * |((g (2 * j - 1) : ℚ) : ℝ)| *
                  ((1 / 6 : ℝ) * |((g (2 * (m - j) - 1) : ℚ) : ℝ)|)) / ((2 * m - 1 : ℕ) : ℝ) :=
                div_le_div_of_nonneg_right hsum_abs hm1_pos.le
            _ = ∑ j ∈ Ico 1 m, ((2 * j - 1 : ℕ) : ℝ) * |((g (2 * j - 1) : ℚ) : ℝ)| *
                  ((1 / 6 : ℝ) * |((g (2 * (m - j) - 1) : ℚ) : ℝ)|) / ((2 * m - 1 : ℕ) : ℝ) := by
                rw [sum_div]
            _ ≤ ∑ j ∈ Ico 1 m, |((g (2 * m - 1) : ℚ) : ℝ)| * ((1 / 6 : ℝ) * (50 / 9 : ℝ)) *
                  ((((2 * j - 1 : ℕ) : ℝ) / ((2 * m - 1 : ℕ) : ℝ)) /
                    ((Nat.choose (2 * m - 2) (2 * j - 2)) : ℝ)) := sum_le_sum hterm_bd
            _ = |((g (2 * m - 1) : ℚ) : ℝ)| * ((1 / 6 : ℝ) * (50 / 9 : ℝ)) *
                  ∑ j ∈ Ico 1 m, (((2 * j - 1 : ℕ) : ℝ) / ((2 * m - 1 : ℕ) : ℝ)) /
                    ((Nat.choose (2 * m - 2) (2 * j - 2)) : ℝ) := by
                rw [← mul_sum]
            _ ≤ |((g (2 * m - 1) : ℚ) : ℝ)| * ((1 / 6 : ℝ) * (50 / 9 : ℝ)) * (1 / 3 : ℝ) := by
                gcongr
                exact binom_sum_le_third hm2
            _ = (25 / 81 : ℝ) * |((g (2 * m - 1) : ℚ) : ℝ)| := by ring
        have hlt_half : |(c (2 * m - 1) : ℝ) - ((g (2 * m - 1) : ℚ) : ℝ)| <
            (1 / 2 : ℝ) * |((g (2 * m - 1) : ℚ) : ℝ)| := by linarith
        refine ⟨?_, ?_⟩
        · rw [show (2 * m - 1 + 1) / 2 + 1 = m + 1 by omega]
          have hdist : (-1 : ℝ) ^ (m + 1) * ((g (2 * m - 1) : ℚ) : ℝ) -
                |((g (2 * m - 1) : ℚ) : ℝ)| <
              (-1 : ℝ) ^ (m + 1) * (c (2 * m - 1) : ℝ) := by
            have hdiff : |(-1 : ℝ) ^ (m + 1) * (c (2 * m - 1) : ℝ) -
                  (-1 : ℝ) ^ (m + 1) * ((g (2 * m - 1) : ℚ) : ℝ)| <
                |((g (2 * m - 1) : ℚ) : ℝ)| := by
              rw [← mul_sub, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
              linarith
            linarith [neg_abs_le ((-1 : ℝ) ^ (m + 1) * (c (2 * m - 1) : ℝ) -
              (-1 : ℝ) ^ (m + 1) * ((g (2 * m - 1) : ℚ) : ℝ))]
          have habs_g : |((g (2 * m - 1) : ℚ) : ℝ)| =
              (-1 : ℝ) ^ (m + 1) * ((g (2 * m - 1) : ℚ) : ℝ) := by
            calc |((g (2 * m - 1) : ℚ) : ℝ)|
                = 1 * |((g (2 * m - 1) : ℚ) : ℝ)| := (one_mul _).symm
              _ = |(-1 : ℝ) ^ (m + 1)| * |((g (2 * m - 1) : ℚ) : ℝ)| := by simp
              _ = |(-1 : ℝ) ^ (m + 1) * ((g (2 * m - 1) : ℚ) : ℝ)| := (abs_mul _ _).symm
              _ = (-1 : ℝ) ^ (m + 1) * ((g (2 * m - 1) : ℚ) : ℝ) := abs_of_pos hlead_sign
          linarith
        · have h1 := abs_add_le ((c (2 * m - 1) : ℝ) - ((g (2 * m - 1) : ℚ) : ℝ))
            ((g (2 * m - 1) : ℚ) : ℝ)
          rw [sub_add_cancel] at h1
          linarith

-- 4. Exact characterization of P and Nat.nth P

lemma P_iff (k : ℕ) : P k ↔ (k = 0 ∨ k % 4 = 1 ∨ k % 4 = 2) := by
  have hpos_iff : ∀ q : ℚ, 0 < q.num ↔ (0 : ℝ) < (q : ℝ) := by
    intro q
    rw [Rat.num_pos, ← Rat.cast_pos (K := ℝ)]
  rw [P, hpos_iff]
  rcases eq_or_ne k 0 with rfl | hk0
  · simp [c_zero_eq]
  have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
  have hsb := c_sign_and_bound k hk1
  have hmod : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
  rcases hmod with h0 | h1 | h2 | h3
  · have h4 : ¬(k = 0 ∨ k % 4 = 1 ∨ k % 4 = 2) := by omega
    simp only [h4, iff_false, not_lt]
    have hev : Even k := ⟨k / 2, by omega⟩
    have hsign := (hsb.2 hev).1
    have hpow : (-1 : ℝ) ^ (k / 2 + 1) = -1 := by
      have hodd : Odd (k / 2 + 1) := ⟨k / 4, by omega⟩
      exact hodd.neg_one_pow
    rw [hpow] at hsign
    linarith
  · have h4 : k = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 := Or.inr (Or.inl h1)
    simp only [h4, iff_true]
    have hodd : Odd k := ⟨k / 2, by omega⟩
    have hsign := (hsb.1 hodd).1
    have hpow : (-1 : ℝ) ^ ((k + 1) / 2 + 1) = 1 := by
      have hev : Even ((k + 1) / 2 + 1) := ⟨(k + 3) / 4, by omega⟩
      exact hev.neg_one_pow
    rw [hpow, one_mul] at hsign
    exact hsign
  · have h4 : k = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 := Or.inr (Or.inr h2)
    simp only [h4, iff_true]
    have hev : Even k := ⟨k / 2, by omega⟩
    have hsign := (hsb.2 hev).1
    have hpow : (-1 : ℝ) ^ (k / 2 + 1) = 1 := by
      have hev2 : Even (k / 2 + 1) := ⟨(k / 2 + 1) / 2, by omega⟩
      exact hev2.neg_one_pow
    rw [hpow, one_mul] at hsign
    exact hsign
  · have h4 : ¬(k = 0 ∨ k % 4 = 1 ∨ k % 4 = 2) := by omega
    simp only [h4, iff_false, not_lt]
    have hodd : Odd k := ⟨k / 2, by omega⟩
    have hsign := (hsb.1 hodd).1
    have hpow : (-1 : ℝ) ^ ((k + 1) / 2 + 1) = -1 := by
      have hodd2 : Odd ((k + 1) / 2 + 1) := ⟨(k / 4) + 1, by omega⟩
      exact hodd2.neg_one_pow
    rw [hpow] at hsign
    linarith

def seqPos (t : ℕ) : ℕ :=
  if t = 0 then 0 else if t % 2 = 1 then 2 * t - 1 else 2 * t - 2

lemma seqPos_strictMono : StrictMono seqPos := by
  intro a b hab
  dsimp [seqPos]
  split_ifs <;> omega

lemma seqPos_mem (t : ℕ) : P (seqPos t) := by
  rw [P_iff]
  dsimp [seqPos]
  split_ifs <;> omega

lemma exists_seqPos_of_P {k : ℕ} (hk : P k) : ∃ t : ℕ, seqPos t = k := by
  rw [P_iff] at hk
  rcases hk with rfl | h1 | h2
  · exact ⟨0, by simp [seqPos]⟩
  · refine ⟨(k + 1) / 2, ?_⟩
    dsimp [seqPos]
    split_ifs <;> omega
  · refine ⟨(k + 2) / 2, ?_⟩
    dsimp [seqPos]
    split_ifs <;> omega

open Classical in
lemma nth_P_eq (t : ℕ) : Nat.nth P t = seqPos t := by
  have hinf : Set.Infinite {k | P k} :=
    Set.infinite_of_injective_forall_mem seqPos_strictMono.injective seqPos_mem
  have hmem : ∀ u, P (Nat.nth P u) := fun u => Nat.nth_mem_of_infinite hinf u
  have hlt_all : ∀ k, P k → ∀ u, (∀ j < u, Nat.nth P j < k) → Nat.nth P u ≤ k := by
    intro k hk u hprev
    by_contra hlt
    rw [not_le] at hlt
    have hcount_k : Nat.nth P (Nat.count P k) = k := Nat.nth_count hk
    have hle_c : u ≤ Nat.count P k := by
      by_contra hcu
      rw [not_le] at hcu
      have := hprev (Nat.count P k) hcu
      change Nat.nth P (Nat.count P k) < k at this
      rw [hcount_k] at this
      omega
    have := Nat.nth_monotone hinf hle_c
    change Nat.nth P u ≤ Nat.nth P (Nat.count P k) at this
    rw [hcount_k] at this
    omega
  induction t with
  | zero =>
    have hle : Nat.nth P 0 ≤ seqPos 0 := hlt_all (seqPos 0) (seqPos_mem 0) 0 (fun j hj => by omega)
    dsimp [seqPos] at hle ⊢
    omega
  | succ t ih =>
    have hle : Nat.nth P (t + 1) ≤ seqPos (t + 1) := by
      refine hlt_all (seqPos (t + 1)) (seqPos_mem (t + 1)) (t + 1) fun j hj => ?_
      have hle_t : Nat.nth P j ≤ Nat.nth P t := Nat.nth_monotone hinf (by omega)
      rw [ih] at hle_t
      exact hle_t.trans_lt (seqPos_strictMono (by omega))
    have hgt : Nat.nth P t < Nat.nth P (t + 1) := Nat.nth_strictMono hinf (by omega)
    rw [ih] at hgt
    rcases exists_seqPos_of_P (hmem (t + 1)) with ⟨u, hu⟩
    rw [← hu] at hle hgt
    have hu_gt : t < u := by
      by_contra hnot
      rw [not_lt] at hnot
      have := seqPos_strictMono.monotone hnot
      omega
    have hu_le : u ≤ t + 1 := by
      by_contra hnot
      rw [not_le] at hnot
      have := seqPos_strictMono hnot
      omega
    have hu_eq : u = t + 1 := by omega
    rw [← hu, hu_eq]

end A264120Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a264120.main := by
  refine ⟨by rw [A264120Proof.nth_P_eq 0]; rfl, fun n hn => ?_⟩
  rw [A264120Proof.nth_P_eq (n - 1)]
  dsimp [A264120Proof.seqPos]
  rw [if_neg (by omega)]
  by_cases hmod : (n - 1) % 2 = 1
  · rw [if_pos hmod]
    have hev : Even n := ⟨n / 2, by omega⟩
    rw [hev.neg_one_pow]
    omega
  · rw [if_neg hmod]
    have hodd : Odd n := ⟨n / 2, by omega⟩
    rw [hodd.neg_one_pow]
    omega

