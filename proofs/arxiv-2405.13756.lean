import OMAStatements.S_arxiv_2405_13756
import Mathlib

namespace OMA.S_arxiv_2405_13756

open Polynomial Filter
open scoped BigOperators Topology

private noncomputable def A_ce : Polynomial ℝ := C (1 / 4 : ℝ) * (1 + X)

private noncomputable def G_ce : Numerator := [(1, 0, 1), (0, 0, -1)]

private lemma A_ce_eval_one : A_ce.eval 1 = 1 / 2 := by
  simp [A_ce]; norm_num

private lemma A_ce_deriv_eval_one : A_ce.derivative.eval 1 = 1 / 4 := by
  simp [A_ce]

private lemma unique_ce : uniquePolydiscZero A_ce A_ce := by
  intro x y z hx hy hz heq
  have hA : (A_ce.map Complex.ofRealHom).eval x = (1 / 4 : ℂ) * (1 + x) := by
    simp [A_ce]
  rw [hA] at heq
  have h1 : (1 : ℝ) ≤ ‖(1 / 4 : ℂ) * (1 + x) * y + (1 / 4 : ℂ) * (1 + x) * z‖ := by
    rw [heq]; simp
  have htri : ‖(1 / 4 : ℂ) * (1 + x) * y + (1 / 4 : ℂ) * (1 + x) * z‖ ≤
      (1 / 4 : ℝ) * (‖(1 : ℂ) + x‖ * ‖y‖ + ‖(1 : ℂ) + x‖ * ‖z‖) := by
    have hnorm : ‖(1 / 4 : ℂ)‖ = (1 / 4 : ℝ) := by norm_num
    calc ‖(1 / 4 : ℂ) * (1 + x) * y + (1 / 4 : ℂ) * (1 + x) * z‖
        ≤ ‖(1 / 4 : ℂ) * (1 + x) * y‖ + ‖(1 / 4 : ℂ) * (1 + x) * z‖ := norm_add_le _ _
      _ = (1 / 4 : ℝ) * (‖(1 : ℂ) + x‖ * ‖y‖ + ‖(1 : ℂ) + x‖ * ‖z‖) := by
          simp only [norm_mul, hnorm]; ring
  have h1x_le : ‖(1 : ℂ) + x‖ ≤ 2 := by
    calc ‖(1 : ℂ) + x‖ ≤ ‖(1 : ℂ)‖ + ‖x‖ := norm_add_le _ _
      _ ≤ 1 + 1 := by simp [hx]
      _ = 2 := by norm_num
  have h1x_eq : ‖(1 : ℂ) + x‖ = 2 := by
    have hnn : 0 ≤ ‖(1 : ℂ) + x‖ := norm_nonneg _
    nlinarith
  have hx_re : x.re = 1 := by
    have hsq1 : (1 + x.re) ^ 2 + x.im ^ 2 = 4 := by
      have hns : Complex.normSq (1 + x) = 4 := by
        rw [Complex.normSq_eq_norm_sq, h1x_eq]; norm_num
      simpa [Complex.normSq_apply, sq] using hns
    have hsq2 : x.re ^ 2 + x.im ^ 2 ≤ 1 := by
      have hns : Complex.normSq x ≤ 1 := by
        rw [Complex.normSq_eq_norm_sq]
        nlinarith [norm_nonneg x]
      simpa [Complex.normSq_apply, sq] using hns
    nlinarith
  have hx_im : x.im = 0 := by
    have hsq2 : x.re ^ 2 + x.im ^ 2 ≤ 1 := by
      have hns : Complex.normSq x ≤ 1 := by
        rw [Complex.normSq_eq_norm_sq]
        nlinarith [norm_nonneg x]
      simpa [Complex.normSq_apply, sq] using hns
    rw [hx_re] at hsq2
    nlinarith
  have hx1 : x = 1 := Complex.ext hx_re hx_im
  subst hx1
  have hyz : y + z = 2 := by
    linear_combination 2 * heq
  have hyre : y.re ≤ 1 := le_trans (Complex.re_le_norm y) hy
  have hzre : z.re ≤ 1 := le_trans (Complex.re_le_norm z) hz
  have hsum_re : y.re + z.re = 2 := by
    have := congrArg Complex.re hyz
    simpa using this
  have hyre1 : y.re = 1 := by linarith
  have hzre1 : z.re = 1 := by linarith
  have hyim : y.im = 0 := by
    have hns : y.re ^ 2 + y.im ^ 2 ≤ 1 := by
      have : Complex.normSq y ≤ 1 := by rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg y]
      simpa [Complex.normSq_apply, sq] using this
    rw [hyre1] at hns; nlinarith
  have hzim : z.im = 0 := by
    have hns : z.re ^ 2 + z.im ^ 2 ≤ 1 := by
      have : Complex.normSq z ≤ 1 := by rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg z]
      simpa [Complex.normSq_apply, sq] using this
    rw [hzre1] at hns; nlinarith
  exact ⟨rfl, Complex.ext hyre1 hyim, Complex.ext hzre1 hzim⟩

private lemma coeff_A_ce_pow (M a : ℕ) :
    (A_ce ^ M).coeff a = (1 / 4 : ℝ) ^ M * (M.choose a : ℝ) := by
  have h1 : A_ce ^ M = C ((1 / 4 : ℝ) ^ M) * (X + 1) ^ M := by
    simp only [A_ce, mul_pow, map_pow, add_comm (1 : Polynomial ℝ) X]
  rw [h1, coeff_C_mul, add_pow]
  simp only [one_pow, mul_one, finsetSum_coeff, coeff_X_pow_mul']
  rw [Finset.sum_eq_single a]
  · simp [mul_comm]
  · intro b _ hba
    split_ifs with hle
    · rw [Polynomial.coeff_natCast_ite, if_neg (by omega)]; simp
    · rfl
  · intro ha
    have hlt : M < a := by
      simp only [Finset.mem_range] at ha; omega
    simp [Nat.choose_eq_zero_of_lt hlt]

private lemma sum_coeff_A_ce_full (M N : ℕ) (hMN : M ≤ N) :
    ∑ a ∈ Finset.range (N + 1), (A_ce ^ M).coeff a = (1 / 2 : ℝ) ^ M := by
  simp_rw [coeff_A_ce_pow, ← Finset.mul_sum]
  have hsplit : ∑ a ∈ Finset.range (N + 1), (M.choose a : ℝ) =
      ∑ a ∈ Finset.range (M + 1), (M.choose a : ℝ) := by
    refine (Finset.sum_subset (Finset.range_mono (by omega)) ?_).symm
    intro a _ ha
    simp only [Finset.mem_range] at ha
    have hlt : M < a := by omega
    simp [Nat.choose_eq_zero_of_lt hlt]
  rw [hsplit]
  have hbin : ∑ a ∈ Finset.range (M + 1), (M.choose a : ℝ) = 2 ^ M := by
    exact_mod_cast Nat.sum_range_choose M
  rw [hbin, ← mul_pow]
  norm_num

private lemma choose_two_mul_eq (n : ℕ) (hn : 1 ≤ n) :
    (2 * n).choose n = 2 * (2 * n - 1).choose (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have h1 : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
  have h2 : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
  rw [h2, h1, Nat.choose_succ_succ]
  have hsym : (2 * m + 1).choose (m + 1) = (2 * m + 1).choose m := by
    have := Nat.choose_symm (show m ≤ 2 * m + 1 by omega)
    simpa [show 2 * m + 1 - m = m + 1 by omega] using this
  have hsub : m + 1 - 1 = m := Nat.add_sub_cancel m 1
  rw [hsym, hsub]
  omega

private lemma seriesCoeff_ce_2n (n : ℕ) (hn : 1 ≤ n) :
    seriesCoeff A_ce A_ce G_ce (2 * n) n n = 0 := by
  simp only [seriesCoeff, G_ce, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    add_zero, hn, Nat.zero_le, and_self, ↓reduceIte, Nat.sub_zero, one_mul, neg_mul,
    Polynomial.coeff_neg, Finset.sum_neg_distrib, ← pow_add]
  have hdeg1 : n - 1 + n = 2 * n - 1 := by omega
  have hdeg2 : n + n = 2 * n := by omega
  rw [hdeg1, hdeg2, sum_coeff_A_ce_full (2 * n - 1) (2 * n) (by omega),
    sum_coeff_A_ce_full (2 * n) (2 * n) le_rfl]
  have hch : ((2 * n).choose n : ℝ) = 2 * ((2 * n - 1).choose (n - 1) : ℝ) := by
    exact_mod_cast choose_two_mul_eq n hn
  have hpow : (1 / 2 : ℝ) ^ (2 * n - 1) = 2 * (1 / 2 : ℝ) ^ (2 * n) := by
    have h2n : 2 * n = (2 * n - 1) + 1 := by omega
    conv_rhs => rw [h2n, pow_succ]
    ring
  rw [hch, hpow]
  ring

private lemma pascal_sum_diff (n : ℕ) (hn : 1 ≤ n) :
    2 * ∑ a ∈ Finset.range (n + 1), (2 * n - 1).choose a =
      (∑ a ∈ Finset.range (n + 1), (2 * n).choose a) + (2 * n - 1).choose n := by
  have h2n : 2 * n = (2 * n - 1) + 1 := by omega
  have hsplit : ∑ a ∈ Finset.range (n + 1), (2 * n).choose a =
      (2 * n).choose 0 + ∑ a ∈ Finset.range n, (2 * n).choose (a + 1) := by
    rw [Finset.sum_range_succ']
    omega
  rw [hsplit]
  have hterm : ∀ a ∈ Finset.range n,
      (2 * n).choose (a + 1) = (2 * n - 1).choose a + (2 * n - 1).choose (a + 1) := by
    intro a _
    conv_lhs => rw [h2n]
    exact Nat.choose_succ_succ (2 * n - 1) a
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
  have hs1 : ∑ a ∈ Finset.range (n + 1), (2 * n - 1).choose a =
      (∑ a ∈ Finset.range n, (2 * n - 1).choose a) + (2 * n - 1).choose n :=
    Finset.sum_range_succ _ n
  have hs2 : ∑ a ∈ Finset.range (n + 1), (2 * n - 1).choose a =
      (2 * n - 1).choose 0 + ∑ a ∈ Finset.range n, (2 * n - 1).choose (a + 1) := by
    rw [Finset.sum_range_succ']
    omega
  simp only [Nat.choose_zero_right] at hs2 ⊢
  omega

private lemma seriesCoeff_ce_n_pos (n : ℕ) (hn : 1 ≤ n) :
    0 < seriesCoeff A_ce A_ce G_ce n n n := by
  simp only [seriesCoeff, G_ce, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    add_zero, hn, Nat.zero_le, and_self, ↓reduceIte, Nat.sub_zero, one_mul, neg_mul,
    Polynomial.coeff_neg, Finset.sum_neg_distrib, ← pow_add]
  have hdeg1 : n - 1 + n = 2 * n - 1 := by omega
  have hdeg2 : n + n = 2 * n := by omega
  rw [hdeg1, hdeg2]
  simp_rw [coeff_A_ce_pow, ← Finset.mul_sum]
  have hch : ((2 * n).choose n : ℝ) = 2 * ((2 * n - 1).choose (n - 1) : ℝ) := by
    exact_mod_cast choose_two_mul_eq n hn
  have hpow : (1 / 4 : ℝ) ^ (2 * n - 1) = 4 * (1 / 4 : ℝ) ^ (2 * n) := by
    have h2n : 2 * n = (2 * n - 1) + 1 := by omega
    conv_rhs => rw [h2n, pow_succ]
    ring
  have hpas : 2 * ∑ a ∈ Finset.range (n + 1), ((2 * n - 1).choose a : ℝ) =
      (∑ a ∈ Finset.range (n + 1), ((2 * n).choose a : ℝ)) + ((2 * n - 1).choose n : ℝ) := by
    exact_mod_cast pascal_sum_diff n hn
  rw [hch, hpow]
  have hrew : ((2 * n - 1).choose (n - 1) : ℝ) *
      (4 * (1 / 4 : ℝ) ^ (2 * n) * ∑ a ∈ Finset.range (n + 1), ((2 * n - 1).choose a : ℝ)) +
      2 * ((2 * n - 1).choose (n - 1) : ℝ) *
      -((1 / 4 : ℝ) ^ (2 * n) * ∑ a ∈ Finset.range (n + 1), ((2 * n).choose a : ℝ)) =
      2 * ((2 * n - 1).choose (n - 1) : ℝ) * (1 / 4 : ℝ) ^ (2 * n) *
      ((2 * ∑ a ∈ Finset.range (n + 1), ((2 * n - 1).choose a : ℝ)) -
        ∑ a ∈ Finset.range (n + 1), ((2 * n).choose a : ℝ)) := by ring
  rw [hrew, hpas, add_sub_cancel_left]
  have hc1 : 0 < ((2 * n - 1).choose (n - 1) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega)
  have hc2 : 0 < ((2 * n - 1).choose n : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega)
  positivity

end OMA.S_arxiv_2405_13756

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2405_13756.main) := by
  open OMA.S_arxiv_2405_13756 in
  intro H
  have heq := H A_ce A_ce G_ce 1 1 1 1 (by omega) (by omega) (by omega) (by omega)
    (by rw [A_ce_eval_one]; norm_num)
    unique_ce
    ⟨2, 0, by rw [A_ce_eval_one]; norm_num, by simp [evalNumerator, G_ce]; norm_num⟩
    ⟨2, by norm_num, by rw [A_ce_deriv_eval_one]; norm_num,
      by rw [A_ce_eval_one]; norm_num, by rw [A_ce_eval_one]; norm_num⟩
  have hzero : (fun n : ℕ => (1 / 2 : ℝ) * seriesCoeff A_ce A_ce G_ce ((1 + 1) * n) (1 * n) (1 * n))
      =ᶠ[Filter.atTop] 0 := by
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    simp only [Pi.zero_apply, one_mul]
    rw [show (1 + 1) * n = 2 * n by ring, seriesCoeff_ce_2n n hn, mul_zero]
  have heq0 := heq.trans hzero.isEquivalent
  have hzev := Asymptotics.isEquivalent_zero_iff_eventually_zero.mp heq0
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hzev
  have hpos := seriesCoeff_ce_n_pos (max N 1) (le_max_right N 1)
  have h0 := hN (max N 1) (le_max_left N 1)
  simp only [one_mul, Pi.zero_apply] at h0
  linarith
