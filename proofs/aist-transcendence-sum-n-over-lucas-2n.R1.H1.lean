import OMAReductions.R_aist_transcendence_sum_n_over_lucas_2n_R1

/-!
# Proof of `aist-transcendence-sum-n-over-lucas-2n.R1.H1`

We prove that the weight-two `q`-beta value at `q = (3 - √5) / 2 = φ⁻²`,
`ξ = ∑' k, (-1)^k * q^(2k+1) / (1 - q^(2k+1))^2 = ∑_{n≥1} n / L_{2n}`,
does not lie in `ℚ(√5)`.

Following the signed Hankel determinant construction of `uplift-universal` (conservative
normalization) combined with the conjugate circle bound and quadratic norm argument of
`twinheterodox` (`hexagon:2611.00639v1`), adapted so that:
- `t = 0` divisibility (`c_K`) is proved directly by rational valuation and midpoint convexity,
- cyclotomic pole orders (`rawE K d`) are proved algebraically via the local Chinese remainder
  collision basis and column-multilinearity for the rank-`(K - u - 1)_+` polynomial-quotient poles,
- arithmetic growth uses the finite period-210 weight `W357` (giving margin `421 / 198450 > 0`),
- conjugate evaluation at `q₀ < 1` is bounded from the circle `|t| = 1 + 1 / K` via discrete
  roots-of-unity orthogonality (no complex analysis),
- infinite nonvanishing of `Δ_K(b₀, ξ)` is proved purely over `ℝ` by Laurent-tail recurrence
  contradiction on `μ_k = k q₀^k / (1 + q₀^(2k))`.
-/

namespace OMA.P_aist_transcendence_sum_n_over_lucas_2n_R1_H1

open Filter Topology BigOperators
open Finset (Icc Ico Ico_subset_Ico_right abs_prod abs_sum_le_sum_abs add_sum_erase card_bij card_erase_of_mem card_image_of_injOn card_le_card card_range card_union_of_disjoint card_univ disjoint_left erase_insert filter_subset fold_max_le mem_Icc mem_Ico mem_erase mem_filter mem_image mem_insert mem_insert_of_mem mem_insert_self mem_product mem_range mem_singleton mem_union mem_univ mul_prod_erase mul_sum prod_congr prod_const prod_div_distrib prod_empty prod_eq_one prod_eq_zero prod_insert prod_inv_distrib prod_le_prod prod_mul_distrib prod_ne_zero_iff prod_nonneg prod_pow_eq_pow_sum range_mono sum_add_distrib sum_bij sum_comm sum_congr sum_const sum_div sum_empty sum_eq_single sum_eq_zero sum_image sum_insert sum_le_sum sum_le_sum_of_subset sum_le_sum_of_subset_of_nonneg sum_mul sum_nonneg sum_range_add sum_range_succ sum_range_succ' sum_sub_distrib sum_subset sum_union sup_lt_iff range)
open Polynomial (C X C_eq_intCast C_eq_natCast X_sub_C_ne_zero coeff_C coeff_C_mul coeff_X coeff_X_pow coeff_add coeff_derivative coeff_eq_zero_of_natDegree_lt coeff_map coeff_mul coeff_one coeff_sub coeff_zero degree_C_le degree_eq_natDegree degree_le_of_dvd degree_map_eq_of_leadingCoeff_ne_zero degree_map_le degree_modByMonic_lt degree_mul_le degree_sub_le degree_sum_le degree_zero derivative_C derivative_X derivative_X_pow derivative_mul derivative_one derivative_sub divByMonic div_modByMonic_unique dvd_iff_isRoot eval_C eval_X eval_add eval_finsetSum eval_map eval_mul eval_neg eval_one eval_pow eval_prod eval_sub eval₂_X eval₂_pow finsetSum_coeff hom_eval₂ isRoot_cyclotomic_iff le_natDegree_of_mem_supp leadingCoeff_mul leadingCoeff_ne_zero map_C map_X map_cyclotomic_int map_injective mem_support_iff modByMonic modByMonic_add_div monic_X_pow monic_X_sub_C monic_prod_of_monic natDegree_C natDegree_X_pow natDegree_X_sub_C natDegree_le_of_dvd natDegree_mul natDegree_mul_le natDegree_prod_le natDegree_prod_of_monic natDegree_sub_le natDegree_sum_le prod_cyclotomic_eq_X_pow_sub_one rootMultiplicity_X_sub_C rootMultiplicity_eq_zero rootMultiplicity_mul rootMultiplicity_pos zero_divByMonic)
open Real (sqrt)

/-! ## Section 1: Base Constants and Exact Combinatorial Identities -/

noncomputable def b0 : ℝ := (3 + sqrt 5) / 2
noncomputable def q0 : ℝ := (3 - sqrt 5) / 2

noncomputable def xi0 : ℝ :=
  ∑' k : ℕ, (-1 : ℝ) ^ k * q0 ^ (2 * k + 1) / (1 - q0 ^ (2 * k + 1)) ^ 2

private lemma sqrt5_gt_two : (2 : ℝ) < sqrt 5 := by
  have h : (2 : ℝ) ^ 2 < 5 := by norm_num
  have := Real.sqrt_lt_sqrt (by norm_num) h
  simpa using this

private lemma sqrt5_lt_five_halves : sqrt 5 < (5 : ℝ) / 2 := by
  have h : (5 : ℝ) < ((5 : ℝ) / 2) ^ 2 := by norm_num
  have := Real.sqrt_lt_sqrt (by norm_num) h
  simpa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5 / 2)] using this

private lemma b0_gt_two : (2 : ℝ) < b0 := by
  unfold b0
  linarith [sqrt5_gt_two]

private lemma b0_gt_one : (1 : ℝ) < b0 := by linarith [b0_gt_two]
private lemma b0_pos : (0 : ℝ) < b0 := by linarith [b0_gt_two]

private lemma q0_pos : (0 : ℝ) < q0 := by
  unfold q0
  linarith [sqrt5_lt_five_halves]

private lemma q0_lt_half : q0 < (1 : ℝ) / 2 := by
  unfold q0
  linarith [sqrt5_gt_two]

private lemma q0_lt_one : q0 < 1 := by linarith [q0_lt_half]

private lemma b0_add_q0 : b0 + q0 = 3 := by
  unfold b0 q0
  ring

private lemma b0_mul_q0 : b0 * q0 = 1 := by
  unfold b0 q0
  have hs : sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  nlinarith

private lemma q0_eq_b0_inv : q0 = b0⁻¹ := by
  field_simp [ne_of_gt b0_pos]
  linarith [b0_mul_q0]

private lemma b0_sq : b0 ^ 2 = 3 * b0 - 1 := by
  have h1 := b0_add_q0
  have h2 := b0_mul_q0
  nlinarith

private lemma q0_sq : q0 ^ 2 = 3 * q0 - 1 := by
  have h1 := b0_add_q0
  have h2 := b0_mul_q0
  nlinarith

private lemma irrational_sqrt5 : Irrational (sqrt 5) := by
  exact Nat.Prime.irrational_sqrt (by norm_num : Nat.Prime 5)

private lemma q0_ne_rat (r : ℚ) : q0 ≠ (r : ℝ) := by
  intro h
  have hsq : sqrt 5 = ((3 - 2 * r : ℚ) : ℝ) := by
    unfold q0 at h
    push_cast
    linarith
  exact irrational_sqrt5 ⟨3 - 2 * r, hsq.symm⟩

/-- The nontrivial Dirichlet character modulo 4: `chi(2j) = 0`, `chi(2j+1) = (-1)^j`. -/
def chi (m : ℕ) : ℤ :=
  if m % 2 = 0 then 0 else (-1 : ℤ) ^ (m / 2)

/-- Collision exponent function `f(0) = 0`, `f(m) = ⌊(m + 2)^2 / 4⌋` for `m ≥ 1`. -/
def fExp (m : ℕ) : ℕ :=
  if m = 0 then 0 else (m + 2) ^ 2 / 4

/-- Odd-multiple collision sum `R(K, h) = ∑_{j < K} (K - (2j + 1) * h)_+`. -/
def R_odd (K h : ℕ) : ℕ :=
  ∑ j ∈ range K, (K - (2 * j + 1) * h)

/-- Conservative cyclotomic exponent `rawE K d` (`1 ≤ d ≤ 4 * K`). -/
def rawE (K d : ℕ) : ℕ :=
  if d = 0 then 0
  else if d % 2 = 1 then
    if d ≤ K then (K % d) * fExp (K / d + 1) + (d - K % d) * fExp (K / d)
    else if d ≤ 2 * K then 2 * (K - (d - 1) / 2)
    else 0
  else if d % 4 = 2 then R_odd K (d / 2)
  else R_odd K (d / 2) + (K - d / 4 - 1)

/-- Content exponent `cK K` at `t = 0`. -/
def cK (K : ℕ) : ℕ :=
  K ^ 2 * (K + 1) - ∑ i ∈ range K, (K - 2 * i) * (K - 2 * i + 1)

/-- Repeated-root exponent sum `aSeq j = ⌈j^2 / 2⌉ = (j^2 + 1) / 2`. -/
def aSeq (j : ℕ) : ℕ := (j ^ 2 + 1) / 2

/-- Analytic decay exponent `bK K = 2 * ∑_{j < K} aSeq j`. -/
def bK (K : ℕ) : ℕ := 2 * ∑ j ∈ range K, aSeq j

private lemma two_mul_aSeq (j : ℕ) : 2 * aSeq j = j ^ 2 + j % 2 := by
  unfold aSeq
  rcases Nat.even_or_odd j with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have h1 : (m + m) % 2 = 0 := by omega
    have h2 : (m + m) ^ 2 = 4 * m ^ 2 := by ring
    omega
  · have h1 : (2 * m + 1) % 2 = 1 := by omega
    have h2 : (2 * m + 1) ^ 2 = 4 * m ^ 2 + 4 * m + 1 := by ring
    omega

private lemma sum_w_even_exact (K : ℕ) :
    12 * (∑ i ∈ range K, (K - 2 * i) * (K - 2 * i + 1)) =
      2 * K ^ 3 + 9 * K ^ 2 + 10 * K + 3 * (K % 2) := by
  induction K using Nat.strong_induction_on with
  | h K ih =>
    match K with
    | 0 => simp
    | 1 => simp
    | K + 2 =>
      have hsplit : ∑ i ∈ range (K + 2), ((K + 2) - 2 * i) * ((K + 2) - 2 * i + 1) =
          (K + 2) * (K + 3) +
            ∑ i ∈ range (K + 1), (K - 2 * i) * (K - 2 * i + 1) := by
        rw [sum_range_succ']
        simp only [mul_zero, Nat.sub_zero]
        rw [add_comm]
        congr 1
        refine sum_congr rfl fun i _ => ?_
        have hsub : K + 2 - 2 * (i + 1) = K - 2 * i := by omega
        rw [hsub]
      have hlast : ∑ i ∈ range (K + 1), (K - 2 * i) * (K - 2 * i + 1) =
          ∑ i ∈ range K, (K - 2 * i) * (K - 2 * i + 1) := by
        rw [sum_range_succ]
        have : K - 2 * K = 0 := by omega
        simp [this]
      rw [hsplit, hlast, mul_add]
      have hih := ih K (by omega)
      rw [hih]
      have hmod : (K + 2) % 2 = K % 2 := by omega
      rw [hmod]
      ring

private lemma sum_w_even_le (K : ℕ) :
    ∑ i ∈ range K, (K - 2 * i) * (K - 2 * i + 1) ≤ K ^ 2 * (K + 1) := by
  cases K with
  | zero => simp
  | succ m =>
    have h := sum_w_even_exact (m + 1)
    have hmod : (m + 1) % 2 ≤ 1 := by omega
    nlinarith

private lemma cK_exact (K : ℕ) :
    12 * cK K + 10 * K + 3 * (K % 2) = 10 * K ^ 3 + 3 * K ^ 2 := by
  have hle := sum_w_even_le K
  have hex := sum_w_even_exact K
  unfold cK
  zify [hle] at *
  linarith

private lemma bK_exact (K : ℕ) :
    6 * bK K + 3 * K ^ 2 = 2 * K ^ 3 + K + 6 * (K / 2) := by
  have h1 : ∀ n, bK n = ∑ j ∈ range n, (j ^ 2 + j % 2) := by
    intro n
    unfold bK
    rw [mul_sum]
    exact sum_congr rfl fun j _ => two_mul_aSeq j
  rw [h1]
  induction K with
  | zero => simp
  | succ K ih =>
    rw [sum_range_succ]
    rcases Nat.even_or_odd K with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have hm1 : (m + m) % 2 = 0 := by omega
      have hm2 : (m + m) / 2 = m := by omega
      have hm3 : (m + m + 1) / 2 = m := by omega
      rw [hm2] at ih
      rw [hm1, hm3]
      zify at ih ⊢
      linarith
    · have hm1 : (2 * m + 1) % 2 = 1 := by omega
      have hm2 : (2 * m + 1) / 2 = m := by omega
      have hm3 : (2 * m + 1 + 1) / 2 = m + 1 := by omega
      rw [hm2] at ih
      rw [hm1, hm3]
      zify at ih ⊢
      linarith

private lemma cK_add_bK_exact (K : ℕ) :
    12 * (cK K + bK K) + 3 * K ^ 2 + 2 * K + 9 * (K % 2) = 14 * K ^ 3 := by
  have hc := cK_exact K
  have hb := bK_exact K
  have hdiv : 2 * (K / 2) + K % 2 = K := by omega
  linarith

/-! ## Section 2: Period-210 Totient Upper Bounds and Cyclotomic Growth -/

/-- Integer period-105 weight `105 * ∏_{ℓ ∈ {3, 5, 7}, ℓ ∣ n} (1 - 1/ℓ)`. -/
def W357 (n : ℕ) : ℕ :=
  (if 3 ∣ n then 2 else 3) * (if 5 ∣ n then 4 else 5) * (if 7 ∣ n then 6 else 7)

/-- Period-210 odd weight `W_o n = W357 n` if `n` is odd, else `0`. -/
def W_o (n : ℕ) : ℕ :=
  if n % 2 = 1 then W357 n else 0

private lemma W357_periodic (n : ℕ) : W357 (n + 105) = W357 n := by
  unfold W357
  have h3 : (3 ∣ n + 105) ↔ (3 ∣ n) := by omega
  have h5 : (5 ∣ n + 105) ↔ (5 ∣ n) := by omega
  have h7 : (7 ∣ n + 105) ↔ (7 ∣ n) := by omega
  simp [h3, h5, h7]

private lemma W357_add_mul (b r : ℕ) : W357 (105 * b + r) = W357 r := by
  induction b with
  | zero => simp
  | succ b ih =>
    have : 105 * (b + 1) + r = (105 * b + r) + 105 := by ring
    rw [this, W357_periodic, ih]

private lemma W_o_periodic (n : ℕ) : W_o (n + 210) = W_o n := by
  unfold W_o
  have h2 : (n + 210) % 2 = n % 2 := by omega
  have h357 : W357 (n + 210) = W357 n := by
    have : n + 210 = (n + 105) + 105 := by ring
    rw [this, W357_periodic, W357_periodic]
  simp [h2, h357]

private lemma W_o_add_mul (b r : ℕ) : W_o (210 * b + r) = W_o r := by
  induction b with
  | zero => simp
  | succ b ih =>
    have : 210 * (b + 1) + r = (210 * b + r) + 210 := by ring
    rw [this, W_o_periodic, ih]

private lemma W357_le (n : ℕ) : W357 n ≤ 105 := by
  unfold W357
  split_ifs <;> norm_num

private lemma W_o_le (n : ℕ) : W_o n ≤ 105 := by
  unfold W_o
  split_ifs
  · exact W357_le n
  · norm_num

private lemma totient_le_W357 (n : ℕ) : 105 * Nat.totient n ≤ n * W357 n := by
  by_cases h0 : n = 0
  · subst h0; simp
  · have hstrip : ∀ (p : ℕ), p.Prime → ∀ m : ℕ, m ≠ 0 →
        ∃ k r : ℕ, m = p ^ k * r ∧ ¬ p ∣ r ∧
          p * Nat.totient m = (if p ∣ m then p - 1 else p) * p ^ k * Nat.totient r := by
      intro p hp m hm
      refine ⟨m.factorization p, m / p ^ (m.factorization p),
        (Nat.mul_div_cancel' (Nat.ordProj_dvd m p)).symm, Nat.not_dvd_ordCompl hp hm, ?_⟩
      set k := m.factorization p
      set r := m / p ^ k
      have hmr : m = p ^ k * r := (Nat.mul_div_cancel' (Nat.ordProj_dvd m p)).symm
      have hnot : ¬ p ∣ r := Nat.not_dvd_ordCompl hp hm
      have hcop : Nat.Coprime (p ^ k) r := (hp.coprime_iff_not_dvd.mpr hnot).pow_left k
      by_cases hd : p ∣ m
      · have hk : 1 ≤ k := by
          by_contra hk0
          have hk0' : k = 0 := by omega
          rw [hk0', pow_zero, one_mul] at hmr
          rw [hmr] at hd
          exact hnot hd
        simp only [hd, ↓reduceIte]
        conv_lhs => rw [hmr]
        rw [Nat.totient_mul hcop, Nat.totient_prime_pow hp hk]
        have hpk : p * p ^ (k - 1) = p ^ k := by rw [← pow_succ', Nat.sub_add_cancel hk]
        calc p * (p ^ (k - 1) * (p - 1) * Nat.totient r)
            = (p - 1) * (p * p ^ (k - 1)) * Nat.totient r := by ring
          _ = (p - 1) * p ^ k * Nat.totient r := by rw [hpk]
      · have hk0 : k = 0 := by
          by_contra hkpos
          have : p ∣ p ^ k := dvd_pow_self p hkpos
          exact hd (hmr ▸ dvd_mul_of_dvd_left this r)
        simp only [hd, ↓reduceIte]
        rw [hk0, pow_zero, one_mul] at hmr
        rw [hk0, pow_zero, mul_one, hmr]
    rcases hstrip 3 (by norm_num) n h0 with ⟨k3, m1, hn1, hnd3, ht3⟩
    have hm1 : m1 ≠ 0 := by intro h; rw [h, mul_zero] at hn1; exact h0 hn1
    rcases hstrip 5 (by norm_num) m1 hm1 with ⟨k5, m2, hn2, hnd5, ht5⟩
    have hm2 : m2 ≠ 0 := by intro h; rw [h, mul_zero] at hn2; exact hm1 hn2
    rcases hstrip 7 (by norm_num) m2 hm2 with ⟨k7, m3, hn3, hnd7, ht7⟩
    have hd5 : (5 ∣ m1) ↔ (5 ∣ n) := by
      have hcop : Nat.Coprime 5 (3 ^ k3) := (by norm_num : Nat.Coprime 5 3).pow_right k3
      simpa [hn1] using hcop.dvd_mul_left.symm
    have hd7 : (7 ∣ m2) ↔ (7 ∣ n) := by
      have hcop3 : Nat.Coprime 7 (3 ^ k3) := (by norm_num : Nat.Coprime 7 3).pow_right k3
      have hcop5 : Nat.Coprime 7 (5 ^ k5) := (by norm_num : Nat.Coprime 7 5).pow_right k5
      have h1 : (7 ∣ m2) ↔ (7 ∣ m1) := by simpa [hn2] using hcop5.dvd_mul_left.symm
      have h2 : (7 ∣ m1) ↔ (7 ∣ n) := by simpa [hn1] using hcop3.dvd_mul_left.symm
      exact h1.trans h2
    have h105 : 105 * Nat.totient n =
        W357 n * (3 ^ k3 * 5 ^ k5 * 7 ^ k7) * Nat.totient m3 := by
      unfold W357
      simp only [← hd5, ← hd7]
      have hstep1 : 105 * Nat.totient n = 35 * (3 * Nat.totient n) := by ring
      rw [hstep1, ht3]
      have hstep2 : 35 * ((if 3 ∣ n then 3 - 1 else 3) * 3 ^ k3 * Nat.totient m1) =
          7 * (if 3 ∣ n then 2 else 3) * 3 ^ k3 * (5 * Nat.totient m1) := by ring
      rw [hstep2, ht5]
      have hstep3 : 7 * (if 3 ∣ n then 2 else 3) * 3 ^ k3 *
          ((if 5 ∣ m1 then 5 - 1 else 5) * 5 ^ k5 * Nat.totient m2) =
          (if 3 ∣ n then 2 else 3) * (if 5 ∣ m1 then 4 else 5) * (3 ^ k3 * 5 ^ k5) *
            (7 * Nat.totient m2) := by ring
      rw [hstep3, ht7]
      ring
    rw [h105]
    have hn_eq : n = 3 ^ k3 * 5 ^ k5 * 7 ^ k7 * m3 := by
      rw [hn1, hn2, hn3]; ring
    calc W357 n * (3 ^ k3 * 5 ^ k5 * 7 ^ k7) * Nat.totient m3
        ≤ W357 n * (3 ^ k3 * 5 ^ k5 * 7 ^ k7) * m3 := Nat.mul_le_mul_left _ (Nat.totient_le m3)
      _ = n * W357 n := by rw [hn_eq]; ring

private lemma totient_odd_le_W_o (n : ℕ) (hodd : n % 2 = 1) :
    105 * Nat.totient n ≤ n * W_o n := by
  unfold W_o
  simp only [hodd, ↓reduceIte]
  exact totient_le_W357 n

private lemma totient_four_mul_le_W357 (u : ℕ) :
    105 * Nat.totient (4 * u) ≤ 2 * u * W357 u := by
  by_cases hu : u = 0
  · subst hu; simp
  · have h2 : ∃ k s : ℕ, u = 2 ^ k * s ∧ s % 2 = 1 := by
      refine ⟨u.factorization 2, u / 2 ^ (u.factorization 2),
        (Nat.mul_div_cancel' (Nat.ordProj_dvd u 2)).symm, ?_⟩
      have hnot := Nat.not_dvd_ordCompl (by norm_num : Nat.Prime 2) hu
      omega
    rcases h2 with ⟨k, s, rfl, hs⟩
    have hcop : Nat.Coprime (2 ^ (k + 2)) s := by
      have : Nat.Coprime 2 s := (by norm_num : Nat.Prime 2).coprime_iff_not_dvd.mpr (by omega)
      exact this.pow_left (k + 2)
    have h4u : 4 * (2 ^ k * s) = 2 ^ (k + 2) * s := by ring
    rw [h4u, Nat.totient_mul hcop, Nat.totient_prime_pow (by norm_num) (by omega : 1 ≤ k + 2)]
    have hW : W357 (2 ^ k * s) = W357 s := by
      unfold W357
      have h3 : (3 ∣ 2 ^ k * s) ↔ (3 ∣ s) :=
        ((by norm_num : Nat.Coprime 3 2).pow_right k).dvd_mul_left
      have h5 : (5 ∣ 2 ^ k * s) ↔ (5 ∣ s) :=
        ((by norm_num : Nat.Coprime 5 2).pow_right k).dvd_mul_left
      have h7 : (7 ∣ 2 ^ k * s) ↔ (7 ∣ s) :=
        ((by norm_num : Nat.Coprime 7 2).pow_right k).dvd_mul_left
      simp [h3, h5, h7]
    rw [hW]
    have hs_le := totient_le_W357 s
    have hpow : 2 ^ (k + 2 - 1) * (2 - 1) = 2 * 2 ^ k := by
      have : k + 2 - 1 = k + 1 := by omega
      rw [this, pow_succ]
      ring
    rw [hpow]
    calc 105 * (2 * 2 ^ k * Nat.totient s)
        = 2 * 2 ^ k * (105 * Nat.totient s) := by ring
      _ ≤ 2 * 2 ^ k * (s * W357 s) := Nat.mul_le_mul_left _ hs_le
      _ = 2 * (2 ^ k * s) * W357 s := by ring

private def sumRange (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => sumRange f n + f n

private lemma sum_range_eq_sumRange (f : ℕ → ℕ) (n : ℕ) :
    ∑ r ∈ range n, f r = sumRange f n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sum_range_succ, ih]; rfl

private lemma sum_W357_105 : ∑ r ∈ range 105, W357 r = 9216 := by
  rw [sum_range_eq_sumRange]; decide
private lemma sum_r_W357_105 : ∑ r ∈ range 105, r * W357 r = 481320 := by
  rw [sum_range_eq_sumRange]; decide
private lemma sum_r2_W357_105 : ∑ r ∈ range 105, r ^ 2 * W357 r = 33604200 := by
  rw [sum_range_eq_sumRange]; decide

private lemma sum_W_o_210 : ∑ r ∈ range 210, W_o r = 9216 := by
  have hsplit : (210 : ℕ) = 105 + 105 := rfl
  rw [hsplit, sum_range_add, sum_range_eq_sumRange, sum_range_eq_sumRange]
  decide

private lemma sum_r_W_o_210 : ∑ r ∈ range 210, r * W_o r = 967680 := by
  have hsplit : (210 : ℕ) = 105 + 105 := rfl
  rw [hsplit, sum_range_add, sum_range_eq_sumRange, sum_range_eq_sumRange]
  decide

private lemma sum_r2_W_o_210 : ∑ r ∈ range 210, r ^ 2 * W_o r = 135475200 := by
  have hsplit : (210 : ℕ) = 105 + 105 := rfl
  rw [hsplit, sum_range_add, sum_range_eq_sumRange, sum_range_eq_sumRange]
  decide

private lemma sum_range_id_real (q : ℕ) :
    (2 : ℝ) * ((∑ b ∈ range q, b : ℕ) : ℝ) = (q : ℝ) * ((q : ℝ) - 1) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [sum_range_succ]
    push_cast at ih ⊢
    linarith

private lemma sum_range_sq_real (q : ℕ) :
    (6 : ℝ) * ((∑ b ∈ range q, b ^ 2 : ℕ) : ℝ) =
      (q : ℝ) * ((q : ℝ) - 1) * (2 * (q : ℝ) - 1) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [sum_range_succ]
    push_cast at ih ⊢
    linarith

private lemma sum_range_mul_split (P q : ℕ) (f : ℕ → ℕ) :
    ∑ n ∈ range (P * q), f n =
      ∑ b ∈ range q, ∑ r ∈ range P, f (P * b + r) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ]

private lemma sum_n_W_o_le (N : ℕ) :
    ((∑ n ∈ range N, n * W_o n : ℕ) : ℝ) ≤
      (768 : ℝ) / 35 * (N : ℝ) ^ 2 + 22050 * (N : ℝ) := by
  set q := N / 210
  set rem := N % 210
  have hN : N = 210 * q + rem := (Nat.div_add_mod N 210).symm
  have hrem : rem < 210 := Nat.mod_lt N (by norm_num)
  have hsplit : ∑ n ∈ range N, n * W_o n =
      (∑ n ∈ range (210 * q), n * W_o n) +
        ∑ r ∈ range rem, (210 * q + r) * W_o (210 * q + r) := by
    conv_lhs => rw [hN]
    exact sum_range_add (fun n => n * W_o n) (210 * q) rem
  have hmain : ∑ n ∈ range (210 * q), n * W_o n =
      210 * 9216 * (∑ b ∈ range q, b) + q * 967680 := by
    rw [sum_range_mul_split]
    have hinner : ∀ b, ∑ r ∈ range 210, (210 * b + r) * W_o (210 * b + r) =
        210 * 9216 * b + 967680 := by
      intro b
      calc ∑ r ∈ range 210, (210 * b + r) * W_o (210 * b + r)
          = ∑ r ∈ range 210, ((210 * b) * W_o r + r * W_o r) := by
            refine sum_congr rfl fun r _ => ?_
            rw [W_o_add_mul]; ring
        _ = (∑ r ∈ range 210, (210 * b) * W_o r) +
              ∑ r ∈ range 210, r * W_o r := sum_add_distrib
        _ = (210 * b) * (∑ r ∈ range 210, W_o r) + 967680 := by
            rw [← mul_sum, sum_r_W_o_210]
        _ = 210 * 9216 * b + 967680 := by rw [sum_W_o_210]; ring
    simp_rw [hinner]
    rw [sum_add_distrib, ← mul_sum, sum_const, card_range, smul_eq_mul]
  have htail : ∑ r ∈ range rem, (210 * q + r) * W_o (210 * q + r) ≤
      210 * N * 105 := by
    calc ∑ r ∈ range rem, (210 * q + r) * W_o (210 * q + r)
        ≤ ∑ _r ∈ range rem, N * 105 := by
          refine sum_le_sum fun r hr => ?_
          have hr' : r < rem := mem_range.mp hr
          exact Nat.mul_le_mul (by omega) (W_o_le _)
      _ = rem * (N * 105) := by simp
      _ ≤ 210 * (N * 105) := Nat.mul_le_mul_right _ (by omega)
      _ = 210 * N * 105 := by ring
  have hmain_exact : ((∑ n ∈ range (210 * q), n * W_o n : ℕ) : ℝ) =
      (768 : ℝ) / 35 * ((210 * q : ℕ) : ℝ) ^ 2 := by
    rw [hmain]
    have hid := sum_range_id_real q
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul]
    push_cast at hid ⊢
    linarith
  have hqNR : ((210 * q : ℕ) : ℝ) ≤ (N : ℝ) := by
    have : 210 * q ≤ N := by omega
    exact_mod_cast this
  have htailR : ((∑ r ∈ range rem, (210 * q + r) * W_o (210 * q + r) : ℕ) : ℝ) ≤
      22050 * (N : ℝ) := by
    have : ((210 * N * 105 : ℕ) : ℝ) = 22050 * (N : ℝ) := by push_cast; ring
    rw [← this]
    exact_mod_cast htail
  rw [hsplit, Nat.cast_add, hmain_exact]
  nlinarith

private lemma sum_n2_W_o_le (N : ℕ) :
    ((∑ n ∈ range N, n ^ 2 * W_o n : ℕ) : ℝ) ≤
      (512 : ℝ) / 35 * (N : ℝ) ^ 3 + 22050 * (N : ℝ) ^ 2 + 10 ^ 6 * (N : ℝ) := by
  set q := N / 210
  set rem := N % 210
  have hN : N = 210 * q + rem := (Nat.div_add_mod N 210).symm
  have hrem : rem < 210 := Nat.mod_lt N (by norm_num)
  have hsplit : ∑ n ∈ range N, n ^ 2 * W_o n =
      (∑ n ∈ range (210 * q), n ^ 2 * W_o n) +
        ∑ r ∈ range rem, (210 * q + r) ^ 2 * W_o (210 * q + r) := by
    conv_lhs => rw [hN]
    exact sum_range_add (fun n => n ^ 2 * W_o n) (210 * q) rem
  have hmain : ∑ n ∈ range (210 * q), n ^ 2 * W_o n =
      44100 * 9216 * (∑ b ∈ range q, b ^ 2) +
        420 * 967680 * (∑ b ∈ range q, b) + q * 135475200 := by
    rw [sum_range_mul_split]
    have hinner : ∀ b, ∑ r ∈ range 210, (210 * b + r) ^ 2 * W_o (210 * b + r) =
        44100 * 9216 * b ^ 2 + 420 * 967680 * b + 135475200 := by
      intro b
      calc ∑ r ∈ range 210, (210 * b + r) ^ 2 * W_o (210 * b + r)
          = ∑ r ∈ range 210,
              (((44100 * b ^ 2) * W_o r + (420 * b) * (r * W_o r)) + r ^ 2 * W_o r) := by
            refine sum_congr rfl fun r _ => ?_
            rw [W_o_add_mul]; ring
        _ = ((∑ r ∈ range 210, (44100 * b ^ 2) * W_o r) +
              ∑ r ∈ range 210, (420 * b) * (r * W_o r)) +
              ∑ r ∈ range 210, r ^ 2 * W_o r := by
            rw [sum_add_distrib, sum_add_distrib]
        _ = (44100 * b ^ 2) * (∑ r ∈ range 210, W_o r) +
              (420 * b) * (∑ r ∈ range 210, r * W_o r) + 135475200 := by
            rw [← mul_sum, ← mul_sum, sum_r2_W_o_210]
        _ = 44100 * 9216 * b ^ 2 + 420 * 967680 * b + 135475200 := by
            rw [sum_W_o_210, sum_r_W_o_210]; ring
    simp_rw [hinner]
    rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum,
      sum_const, card_range, smul_eq_mul]
  have htail : ∑ r ∈ range rem, (210 * q + r) ^ 2 * W_o (210 * q + r) ≤
      210 * N ^ 2 * 105 := by
    calc ∑ r ∈ range rem, (210 * q + r) ^ 2 * W_o (210 * q + r)
        ≤ ∑ _r ∈ range rem, N ^ 2 * 105 := by
          refine sum_le_sum fun r hr => ?_
          have hr' : r < rem := mem_range.mp hr
          exact Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) 2) (W_o_le _)
      _ = rem * (N ^ 2 * 105) := by simp
      _ ≤ 210 * (N ^ 2 * 105) := Nat.mul_le_mul_right _ (by omega)
      _ = 210 * N ^ 2 * 105 := by ring
  have hqNR : ((210 * q : ℕ) : ℝ) ≤ (N : ℝ) := by
    have : 210 * q ≤ N := by omega
    exact_mod_cast this
  have hmainR : ((∑ n ∈ range (210 * q), n ^ 2 * W_o n : ℕ) : ℝ) ≤
      (512 : ℝ) / 35 * ((210 * q : ℕ) : ℝ) ^ 3 + 10 ^ 6 * (N : ℝ) := by
    rw [hmain]
    have hq1R := sum_range_id_real q
    have hq2R := sum_range_sq_real q
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul]
    push_cast at hq1R hq2R hqNR ⊢
    nlinarith
  have hcube : ((210 * q : ℕ) : ℝ) ^ 3 ≤ (N : ℝ) ^ 3 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) hqNR 3
  have htailR : ((∑ r ∈ range rem, (210 * q + r) ^ 2 * W_o (210 * q + r) : ℕ) : ℝ) ≤
      22050 * (N : ℝ) ^ 2 := by
    have : ((210 * N ^ 2 * 105 : ℕ) : ℝ) = 22050 * (N : ℝ) ^ 2 := by push_cast; ring
    rw [← this]
    exact_mod_cast htail
  rw [hsplit, Nat.cast_add]
  nlinarith

private lemma sum_n_W357_le (N : ℕ) :
    ((∑ n ∈ range N, n * W357 n : ℕ) : ℝ) ≤
      (1536 : ℝ) / 35 * (N : ℝ) ^ 2 + 12000 * (N : ℝ) := by
  set q := N / 105
  set rem := N % 105
  have hN : N = 105 * q + rem := (Nat.div_add_mod N 105).symm
  have hrem : rem < 105 := Nat.mod_lt N (by norm_num)
  have hsplit : ∑ n ∈ range N, n * W357 n =
      (∑ n ∈ range (105 * q), n * W357 n) +
        ∑ r ∈ range rem, (105 * q + r) * W357 (105 * q + r) := by
    conv_lhs => rw [hN]
    exact sum_range_add (fun n => n * W357 n) (105 * q) rem
  have hmain : ∑ n ∈ range (105 * q), n * W357 n =
      105 * 9216 * (∑ b ∈ range q, b) + q * 481320 := by
    rw [sum_range_mul_split]
    have hinner : ∀ b, ∑ r ∈ range 105, (105 * b + r) * W357 (105 * b + r) =
        105 * 9216 * b + 481320 := by
      intro b
      calc ∑ r ∈ range 105, (105 * b + r) * W357 (105 * b + r)
          = ∑ r ∈ range 105, ((105 * b) * W357 r + r * W357 r) := by
            refine sum_congr rfl fun r _ => ?_
            rw [W357_add_mul]; ring
        _ = (∑ r ∈ range 105, (105 * b) * W357 r) +
              ∑ r ∈ range 105, r * W357 r := sum_add_distrib
        _ = (105 * b) * (∑ r ∈ range 105, W357 r) + 481320 := by
            rw [← mul_sum, sum_r_W357_105]
        _ = 105 * 9216 * b + 481320 := by rw [sum_W357_105]; ring
    simp_rw [hinner]
    rw [sum_add_distrib, ← mul_sum, sum_const, card_range, smul_eq_mul]
  have htail : ∑ r ∈ range rem, (105 * q + r) * W357 (105 * q + r) ≤
      105 * N * 105 := by
    calc ∑ r ∈ range rem, (105 * q + r) * W357 (105 * q + r)
        ≤ ∑ _r ∈ range rem, N * 105 := by
          refine sum_le_sum fun r hr => ?_
          have hr' : r < rem := mem_range.mp hr
          exact Nat.mul_le_mul (by omega) (W357_le _)
      _ = rem * (N * 105) := by simp
      _ ≤ 105 * (N * 105) := Nat.mul_le_mul_right _ (by omega)
      _ = 105 * N * 105 := by ring
  have hqNR : ((105 * q : ℕ) : ℝ) ≤ (N : ℝ) := by
    have : 105 * q ≤ N := by omega
    exact_mod_cast this
  have hmain_le : ((∑ n ∈ range (105 * q), n * W357 n : ℕ) : ℝ) ≤
      (1536 : ℝ) / 35 * ((105 * q : ℕ) : ℝ) ^ 2 + 100 * (N : ℝ) := by
    rw [hmain]
    have hid := sum_range_id_real q
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul]
    push_cast at hid hqNR ⊢
    nlinarith
  have htailR : ((∑ r ∈ range rem, (105 * q + r) * W357 (105 * q + r) : ℕ) : ℝ) ≤
      11025 * (N : ℝ) := by
    have : ((105 * N * 105 : ℕ) : ℝ) = 11025 * (N : ℝ) := by push_cast; ring
    rw [← this]
    exact_mod_cast htail
  rw [hsplit, Nat.cast_add]
  nlinarith

private lemma sum_n_W_o_ge (N : ℕ) :
    (768 : ℝ) / 35 * (N : ℝ) ^ 2 - 22050 * (N : ℝ) ≤
      ((∑ n ∈ range N, n * W_o n : ℕ) : ℝ) := by
  set q := N / 210
  set rem := N % 210
  have hN : N = 210 * q + rem := (Nat.div_add_mod N 210).symm
  have hrem : rem < 210 := Nat.mod_lt N (by norm_num)
  have hge : ∑ n ∈ range (210 * q), n * W_o n ≤ ∑ n ∈ range N, n * W_o n := by
    refine sum_le_sum_of_subset (range_mono (by omega))
  have hmain : ∑ n ∈ range (210 * q), n * W_o n =
      210 * 9216 * (∑ b ∈ range q, b) + q * 967680 := by
    rw [sum_range_mul_split]
    have hinner : ∀ b, ∑ r ∈ range 210, (210 * b + r) * W_o (210 * b + r) =
        210 * 9216 * b + 967680 := by
      intro b
      calc ∑ r ∈ range 210, (210 * b + r) * W_o (210 * b + r)
          = ∑ r ∈ range 210, ((210 * b) * W_o r + r * W_o r) := by
            refine sum_congr rfl fun r _ => ?_
            rw [W_o_add_mul]; ring
        _ = (∑ r ∈ range 210, (210 * b) * W_o r) +
              ∑ r ∈ range 210, r * W_o r := sum_add_distrib
        _ = (210 * b) * (∑ r ∈ range 210, W_o r) + 967680 := by
            rw [← mul_sum, sum_r_W_o_210]
        _ = 210 * 9216 * b + 967680 := by rw [sum_W_o_210]; ring
    simp_rw [hinner]
    rw [sum_add_distrib, ← mul_sum, sum_const, card_range, smul_eq_mul]
  have hmain_exact : ((∑ n ∈ range (210 * q), n * W_o n : ℕ) : ℝ) =
      (768 : ℝ) / 35 * ((210 * q : ℕ) : ℝ) ^ 2 := by
    rw [hmain]
    have hid := sum_range_id_real q
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul]
    push_cast at hid ⊢
    linarith
  have hgeR : ((∑ n ∈ range (210 * q), n * W_o n : ℕ) : ℝ) ≤
      ((∑ n ∈ range N, n * W_o n : ℕ) : ℝ) := by exact_mod_cast hge
  have hqle : ((210 * q : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 210 * q ≤ N)
  have hNle : (N : ℝ) ≤ ((210 * q : ℕ) : ℝ) + 210 := by
    have : N ≤ 210 * q + 210 := by omega
    exact_mod_cast this
  nlinarith

private lemma sum_n2_W_o_ge (N : ℕ) :
    (512 : ℝ) / 35 * (N : ℝ) ^ 3 - 22050 * (N : ℝ) ^ 2 - 3 * 10 ^ 6 * (N : ℝ) - 2 * 10 ^ 8 ≤
      ((∑ n ∈ range N, n ^ 2 * W_o n : ℕ) : ℝ) := by
  set q := N / 210
  set rem := N % 210
  have hN : N = 210 * q + rem := (Nat.div_add_mod N 210).symm
  have hrem : rem < 210 := Nat.mod_lt N (by norm_num)
  have hge : ∑ n ∈ range (210 * q), n ^ 2 * W_o n ≤ ∑ n ∈ range N, n ^ 2 * W_o n :=
    sum_le_sum_of_subset (range_mono (by omega))
  have hmain : ∑ n ∈ range (210 * q), n ^ 2 * W_o n =
      44100 * 9216 * (∑ b ∈ range q, b ^ 2) +
        420 * 967680 * (∑ b ∈ range q, b) + q * 135475200 := by
    rw [sum_range_mul_split]
    have hinner : ∀ b, ∑ r ∈ range 210, (210 * b + r) ^ 2 * W_o (210 * b + r) =
        44100 * 9216 * b ^ 2 + 420 * 967680 * b + 135475200 := by
      intro b
      calc ∑ r ∈ range 210, (210 * b + r) ^ 2 * W_o (210 * b + r)
          = ∑ r ∈ range 210,
              (((44100 * b ^ 2) * W_o r + (420 * b) * (r * W_o r)) + r ^ 2 * W_o r) := by
            refine sum_congr rfl fun r _ => ?_
            rw [W_o_add_mul]; ring
        _ = ((∑ r ∈ range 210, (44100 * b ^ 2) * W_o r) +
              ∑ r ∈ range 210, (420 * b) * (r * W_o r)) +
              ∑ r ∈ range 210, r ^ 2 * W_o r := by
            rw [sum_add_distrib, sum_add_distrib]
        _ = (44100 * b ^ 2) * (∑ r ∈ range 210, W_o r) +
              (420 * b) * (∑ r ∈ range 210, r * W_o r) + 135475200 := by
            rw [← mul_sum, ← mul_sum, sum_r2_W_o_210]
        _ = 44100 * 9216 * b ^ 2 + 420 * 967680 * b + 135475200 := by
            rw [sum_W_o_210, sum_r_W_o_210]; ring
    simp_rw [hinner]
    rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum,
      sum_const, card_range, smul_eq_mul]
  have hqNR : ((210 * q : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 210 * q ≤ N)
  have hNle : (N : ℝ) ≤ ((210 * q : ℕ) : ℝ) + 210 := by
    have : N ≤ 210 * q + 210 := by omega
    exact_mod_cast this
  have hmain_ge : (512 : ℝ) / 35 * ((210 * q : ℕ) : ℝ) ^ 3 ≤
      ((∑ n ∈ range (210 * q), n ^ 2 * W_o n : ℕ) : ℝ) := by
    rw [hmain]
    have hq1R := sum_range_id_real q
    have hq2R := sum_range_sq_real q
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul]
    push_cast at hq1R hq2R ⊢
    nlinarith
  have hgeR : ((∑ n ∈ range (210 * q), n ^ 2 * W_o n : ℕ) : ℝ) ≤
      ((∑ n ∈ range N, n ^ 2 * W_o n : ℕ) : ℝ) := by exact_mod_cast hge
  have hcube : (N : ℝ) ^ 3 ≤
      ((210 * q : ℕ) : ℝ) ^ 3 + 630 * (N : ℝ) ^ 2 + 132300 * (N : ℝ) + 9261000 := by
    have h0 : (0 : ℝ) ≤ ((210 * q : ℕ) : ℝ) := Nat.cast_nonneg _
    have h1 : (N : ℝ) ^ 3 ≤ (((210 * q : ℕ) : ℝ) + 210) ^ 3 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hNle 3
    nlinarith
  nlinarith

private lemma sum_n2_W357_ge (N : ℕ) :
    (1024 : ℝ) / 35 * (N : ℝ) ^ 3 - 22050 * (N : ℝ) ^ 2 - 3 * 10 ^ 6 * (N : ℝ) - 2 * 10 ^ 8 ≤
      ((∑ n ∈ range N, n ^ 2 * W357 n : ℕ) : ℝ) := by
  set q := N / 105
  set rem := N % 105
  have hN : N = 105 * q + rem := (Nat.div_add_mod N 105).symm
  have hrem : rem < 105 := Nat.mod_lt N (by norm_num)
  have hge : ∑ n ∈ range (105 * q), n ^ 2 * W357 n ≤
      ∑ n ∈ range N, n ^ 2 * W357 n :=
    sum_le_sum_of_subset (range_mono (by omega))
  have hmain : ∑ n ∈ range (105 * q), n ^ 2 * W357 n =
      11025 * 9216 * (∑ b ∈ range q, b ^ 2) +
        210 * 481320 * (∑ b ∈ range q, b) + q * 33604200 := by
    rw [sum_range_mul_split]
    have hinner : ∀ b, ∑ r ∈ range 105, (105 * b + r) ^ 2 * W357 (105 * b + r) =
        11025 * 9216 * b ^ 2 + 210 * 481320 * b + 33604200 := by
      intro b
      calc ∑ r ∈ range 105, (105 * b + r) ^ 2 * W357 (105 * b + r)
          = ∑ r ∈ range 105,
              (((11025 * b ^ 2) * W357 r + (210 * b) * (r * W357 r)) + r ^ 2 * W357 r) := by
            refine sum_congr rfl fun r _ => ?_
            rw [W357_add_mul]; ring
        _ = ((∑ r ∈ range 105, (11025 * b ^ 2) * W357 r) +
              ∑ r ∈ range 105, (210 * b) * (r * W357 r)) +
              ∑ r ∈ range 105, r ^ 2 * W357 r := by
            rw [sum_add_distrib, sum_add_distrib]
        _ = (11025 * b ^ 2) * (∑ r ∈ range 105, W357 r) +
              (210 * b) * (∑ r ∈ range 105, r * W357 r) + 33604200 := by
            rw [← mul_sum, ← mul_sum, sum_r2_W357_105]
        _ = 11025 * 9216 * b ^ 2 + 210 * 481320 * b + 33604200 := by
            rw [sum_W357_105, sum_r_W357_105]; ring
    simp_rw [hinner]
    rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum,
      sum_const, card_range, smul_eq_mul]
  have hqNR : ((105 * q : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 105 * q ≤ N)
  have hNle : (N : ℝ) ≤ ((105 * q : ℕ) : ℝ) + 105 := by
    have : N ≤ 105 * q + 105 := by omega
    exact_mod_cast this
  have hmain_ge : (1024 : ℝ) / 35 * ((105 * q : ℕ) : ℝ) ^ 3 - 500 * (N : ℝ) ^ 2 ≤
      ((∑ n ∈ range (105 * q), n ^ 2 * W357 n : ℕ) : ℝ) := by
    rw [hmain]
    have hq1R := sum_range_id_real q
    have hq2R := sum_range_sq_real q
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul]
    push_cast at hq1R hq2R hqNR ⊢
    nlinarith
  have hgeR : ((∑ n ∈ range (105 * q), n ^ 2 * W357 n : ℕ) : ℝ) ≤
      ((∑ n ∈ range N, n ^ 2 * W357 n : ℕ) : ℝ) := by exact_mod_cast hge
  have hcube : (N : ℝ) ^ 3 ≤
      ((105 * q : ℕ) : ℝ) ^ 3 + 315 * (N : ℝ) ^ 2 + 33075 * (N : ℝ) + 1157625 := by
    have h0 : (0 : ℝ) ≤ ((105 * q : ℕ) : ℝ) := Nat.cast_nonneg _
    have h1 : (N : ℝ) ^ 3 ≤ (((105 * q : ℕ) : ℝ) + 105) ^ 3 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hNle 3
    nlinarith
  nlinarith

private lemma sum_odd_inv_sq_le (N : ℕ) :
    ∑ j ∈ range N, (1 : ℝ) / ((2 * j + 1 : ℕ) : ℝ) ^ 2 ≤ 89 / 72 := by
  have haux : ∀ m : ℕ,
      ∑ j ∈ range (m + 2), (1 : ℝ) / ((2 * j + 1 : ℕ) : ℝ) ^ 2 ≤
        89 / 72 - 1 / (4 * ((m + 2 : ℕ) : ℝ)) := by
    intro m
    induction m with
    | zero =>
      simp [sum_range_succ]
      norm_num
    | succ m ih =>
      rw [sum_range_succ]
      have hm1 : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) := by positivity
      have hm2 : (0 : ℝ) < ((m + 3 : ℕ) : ℝ) := by positivity
      have hterm : (1 : ℝ) / ((2 * (m + 2) + 1 : ℕ) : ℝ) ^ 2 ≤
          1 / (4 * ((m + 2 : ℕ) : ℝ)) - 1 / (4 * ((m + 3 : ℕ) : ℝ)) := by
        rw [div_sub_div _ _ (by positivity) (by positivity)]
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        push_cast
        nlinarith
      linarith
  by_cases hN : N ≤ 2
  · interval_cases N <;> simp [sum_range_succ] <;> norm_num
  · have hN2 : N = (N - 2) + 2 := by omega
    rw [hN2]
    have h1 := haux (N - 2)
    have hpos : (0 : ℝ) ≤ 1 / (4 * (((N - 2) + 2 : ℕ) : ℝ)) := by positivity
    linarith

private lemma sum_odd_inv_sq_from_one_le (N : ℕ) :
    ∑ j ∈ Ico 1 N, (1 : ℝ) / ((2 * j + 1 : ℕ) : ℝ) ^ 2 ≤ 17 / 72 := by
  by_cases hN : N = 0
  · subst hN; norm_num
  · have hsplit : ∑ j ∈ range N, (1 : ℝ) / ((2 * j + 1 : ℕ) : ℝ) ^ 2 =
        1 + ∑ j ∈ Ico 1 N, (1 : ℝ) / ((2 * j + 1 : ℕ) : ℝ) ^ 2 := by
      have h1 : range N = insert 0 (Ico 1 N) := by
        ext x; simp only [mem_range, mem_insert, mem_Ico]; omega
      rw [h1, sum_insert (by simp)]
      norm_num
    linarith [sum_odd_inv_sq_le N]

private lemma sum_inv_Icc_le (N : ℕ) (hN : 1 ≤ N) :
    ∑ k ∈ Icc 1 N, (1 : ℝ) / (k : ℝ) ≤ Real.log (N : ℝ) + 1 := by
  induction N, hN using Nat.le_induction with
  | base =>
    simp
  | succ m hm ih =>
    have hIcc : Icc 1 (m + 1) = insert (m + 1) (Icc 1 m) := by
      ext x; simp only [mem_Icc, mem_insert]; omega
    rw [hIcc, sum_insert (by simp)]
    have hmpos : (0 : ℝ) < (m : ℝ) := by positivity
    have hm1pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have hlog : (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) := by
      have h1 : Real.log ((m : ℝ) / ((m + 1 : ℕ) : ℝ)) ≤ (m : ℝ) / ((m + 1 : ℕ) : ℝ) - 1 :=
        Real.log_le_sub_one_of_pos (div_pos hmpos hm1pos)
      rw [Real.log_div (ne_of_gt hmpos) (ne_of_gt hm1pos)] at h1
      have h2 : (m : ℝ) / ((m + 1 : ℕ) : ℝ) - 1 = -(1 / ((m + 1 : ℕ) : ℝ)) := by
        push_cast; field_simp; ring
      linarith
    linarith

private lemma sum_inv_odd_le (K : ℕ) (hK : 1 ≤ K) :
    ∑ j ∈ range K, (1 : ℝ) / ((2 * j + 1 : ℕ) : ℝ) ≤ Real.log (2 * (K : ℝ)) + 1 := by
  have hle : ∑ j ∈ range K, (1 : ℝ) / ((2 * j + 1 : ℕ) : ℝ) ≤
      ∑ k ∈ Icc 1 (2 * K), (1 : ℝ) / (k : ℝ) := by
    calc ∑ j ∈ range K, (1 : ℝ) / ((2 * j + 1 : ℕ) : ℝ)
        = ∑ k ∈ (range K).image (fun j : ℕ => 2 * j + 1), (1 : ℝ) / (k : ℝ) := by
          rw [sum_image (fun a _ b _ h => by omega)]
      _ ≤ ∑ k ∈ Icc 1 (2 * K), (1 : ℝ) / (k : ℝ) := by
          refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
          intro k hk
          rcases mem_image.mp hk with ⟨j, hj, rfl⟩
          rw [mem_range] at hj
          rw [mem_Icc]; omega
  have h2 := sum_inv_Icc_le (2 * K) (by omega)
  push_cast at h2
  linarith

private lemma fExp_eq_sum (m : ℕ) (hm : 1 ≤ m) :
    fExp m = 2 * m + ∑ j ∈ Ico 1 m, (m - (2 * j + 1)) := by
  induction m, hm using Nat.le_induction with
  | base => simp [fExp]
  | succ m hm ih =>
    have hstep_lhs : fExp (m + 1) = fExp m + 2 + (m - 1) / 2 := by
      unfold fExp
      have hm0 : m ≠ 0 := by omega
      simp only [hm0, Nat.succ_ne_zero, ↓reduceIte]
      rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · have h1 : (k + k + 2) ^ 2 = 4 * ((k + 1) ^ 2) := by ring
        have h2 : (k + k + 1 + 2) ^ 2 = 4 * (k ^ 2 + 3 * k + 2) + 1 := by ring
        rw [h1, h2, Nat.mul_div_cancel_left _ (by decide),
          Nat.mul_add_div (by decide : 0 < 4)]
        have hk2 : (k + k - 1) / 2 = k - 1 := by omega
        have h14 : 1 / 4 = 0 := by decide
        rw [hk2, h14]
        have hk1 : 1 ≤ k := by omega
        zify [hk1]; ring
      · have h1 : (2 * k + 1 + 2) ^ 2 = 4 * (k ^ 2 + 3 * k + 2) + 1 := by ring
        have h2 : (2 * k + 1 + 1 + 2) ^ 2 = 4 * ((k + 2) ^ 2) := by ring
        rw [h1, h2, Nat.mul_div_cancel_left _ (by decide),
          Nat.mul_add_div (by decide : 0 < 4)]
        have hk2 : (2 * k + 1 - 1) / 2 = k := by omega
        rw [hk2]
        have h14 : 1 / 4 = 0 := by decide
        rw [h14]; ring
    have hIco : Ico 1 (m + 1) = insert m (Ico 1 m) := by
      ext x; simp only [mem_Ico, mem_insert]; omega
    have hstep_rhs : ∑ j ∈ Ico 1 (m + 1), (m + 1 - (2 * j + 1)) =
        (∑ j ∈ Ico 1 m, (m - (2 * j + 1))) + (m - 1) / 2 := by
      rw [hIco, sum_insert (by simp)]
      have hm_zero : m + 1 - (2 * m + 1) = 0 := by omega
      rw [hm_zero, zero_add]
      have hterm : ∀ j ∈ Ico 1 m,
          m + 1 - (2 * j + 1) = (m - (2 * j + 1)) + if 2 * j + 1 ≤ m then 1 else 0 := by
        intro j _; split_ifs <;> omega
      rw [sum_congr rfl hterm, sum_add_distrib]
      congr 1
      have hfilter : (∑ j ∈ Ico 1 m, if 2 * j + 1 ≤ m then 1 else 0) =
          ((Ico 1 m).filter (fun j => 2 * j + 1 ≤ m)).card := by
        simp [Finset.sum_boole]
      rw [hfilter]
      have hset : (Ico 1 m).filter (fun j => 2 * j + 1 ≤ m) =
          Ico 1 ((m + 1) / 2) := by
        ext j; simp only [mem_filter, mem_Ico]; omega
      rw [hset, Nat.card_Ico]
      omega
    omega

private lemma rawE_odd_inner_eq (K d : ℕ) (hd1 : 1 ≤ d) (hdK : d ≤ K) (hodd : d % 2 = 1) :
    rawE K d = 2 * K + ∑ j ∈ Ico 1 K, (K - (2 * j + 1) * d) := by
  have hd0 : d ≠ 0 := by omega
  unfold rawE
  simp only [hd0, ↓reduceIte, hodd, hdK]
  set q := K / d
  set r := K % d
  have hK : K = q * d + r := by
    have := Nat.div_add_mod K d
    rw [mul_comm] at this
    exact this.symm
  have hr : r < d := Nat.mod_lt K (by omega)
  have hq : 1 ≤ q := Nat.div_pos hdK (by omega)
  rw [fExp_eq_sum (q + 1) (by omega), fExp_eq_sum q hq]
  have hpad1' : ∑ j ∈ Ico 1 (q + 1), (q + 1 - (2 * j + 1)) =
      ∑ j ∈ Ico 1 (K + 1), (q + 1 - (2 * j + 1)) := by
    refine sum_subset (Ico_subset_Ico_right (by
      have : q ≤ K := Nat.div_le_self K d; omega)) ?_
    intro j hj hnot
    simp only [mem_Ico] at hj hnot
    omega
  have hpad0' : ∑ j ∈ Ico 1 q, (q - (2 * j + 1)) =
      ∑ j ∈ Ico 1 (K + 1), (q - (2 * j + 1)) := by
    refine sum_subset (Ico_subset_Ico_right (by
      have : q ≤ K := Nat.div_le_self K d; omega)) ?_
    intro j hj hnot
    simp only [mem_Ico] at hj hnot
    omega
  have hpadK : ∑ j ∈ Ico 1 K, (K - (2 * j + 1) * d) =
      ∑ j ∈ Ico 1 (K + 1), (K - (2 * j + 1) * d) := by
    refine sum_subset (Ico_subset_Ico_right (by omega)) ?_
    intro j hj hnot
    simp only [mem_Ico] at hj hnot
    have hjK : j = K := by omega
    subst hjK
    have : (2 * j + 1) * d ≥ 2 * j + 1 := Nat.le_mul_of_pos_right _ (by omega)
    omega
  rw [hpad1', hpad0', hpadK, mul_add r, mul_add (d - r), mul_sum, mul_sum]
  have hlin : r * (2 * (q + 1)) + (d - r) * (2 * q) = 2 * K := by
    zify [le_of_lt hr] at hK ⊢; linarith
  have hsum : (∑ j ∈ Ico 1 (K + 1), r * (q + 1 - (2 * j + 1))) +
      (∑ j ∈ Ico 1 (K + 1), (d - r) * (q - (2 * j + 1))) =
      ∑ j ∈ Ico 1 (K + 1), (K - (2 * j + 1) * d) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    set a := 2 * j + 1
    by_cases ha : a ≤ q
    · have ha1 : a ≤ q + 1 := by omega
      have had : a * d ≤ K := by nlinarith
      zify [ha, ha1, le_of_lt hr, had] at hK ⊢
      nlinarith
    · have h1 : q + 1 - a = 0 := by omega
      have h2 : q - a = 0 := by omega
      have had : K < a * d := by nlinarith
      have h3 : K - a * d = 0 := by omega
      rw [h1, h2, h3]; simp
  omega

private lemma sum_sub_mul_W_o_le (K a : ℕ) (ha : 1 ≤ a) (haK : a ≤ K) :
    ((∑ d ∈ Icc 1 K, (K - a * d) * (d * W_o d) : ℕ) : ℝ) ≤
      (256 : ℝ) / 35 * (K : ℝ) ^ 3 / (a : ℝ) ^ 2 +
        3 * 10 ^ 8 * ((K : ℝ) ^ 2 / (a : ℝ) + (K : ℝ)) := by
  have hK1_nat : 1 ≤ K := by omega
  set M := K / a
  set N := M + 1
  have hcut : ∑ d ∈ Icc 1 K, (K - a * d) * (d * W_o d) =
      ∑ d ∈ range N, (K - a * d) * (d * W_o d) := by
    have h1 : ∑ d ∈ Icc 1 K, (K - a * d) * (d * W_o d) =
        ∑ d ∈ range (K + 1), (K - a * d) * (d * W_o d) := by
      have hr : range (K + 1) = insert 0 (Icc 1 K) := by
        ext x; simp only [mem_range, mem_insert, mem_Icc]; omega
      rw [hr, sum_insert (by simp)]
      simp
    rw [h1]
    have hNle : N ≤ K + 1 := by
      have : M ≤ K := Nat.div_le_self K a
      omega
    symm
    refine sum_subset (range_mono hNle) ?_
    intro d hd hnot
    simp only [mem_range] at hd hnot
    have hgt : K < a * d := by
      have hdm : M + 1 ≤ d := by omega
      have hmod : a * M + K % a = K := Nat.div_add_mod K a
      have hlt : K % a < a := Nat.mod_lt K (by omega)
      nlinarith
    have hsub : K - a * d = 0 := by omega
    simp [hsub]
  rw [hcut]
  have hsplit : ((∑ d ∈ range N, (K - a * d) * (d * W_o d) : ℕ) : ℝ) =
      (K : ℝ) * ((∑ d ∈ range N, d * W_o d : ℕ) : ℝ) -
        (a : ℝ) * ((∑ d ∈ range N, d ^ 2 * W_o d : ℕ) : ℝ) := by
    have hnat : ∑ d ∈ range N, (K - a * d) * (d * W_o d) +
        a * (∑ d ∈ range N, d ^ 2 * W_o d) =
        K * (∑ d ∈ range N, d * W_o d) := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun d hd => ?_
      rw [mem_range] at hd
      have hle : a * d ≤ K := by
        have hdm : d ≤ M := by omega
        calc a * d ≤ a * M := Nat.mul_le_mul_left a hdm
          _ ≤ K := Nat.mul_div_le K a
      zify [hle]; ring
    have hR : ((∑ d ∈ range N, (K - a * d) * (d * W_o d) : ℕ) : ℝ) +
        (a : ℝ) * ((∑ d ∈ range N, d ^ 2 * W_o d : ℕ) : ℝ) =
        (K : ℝ) * ((∑ d ∈ range N, d * W_o d : ℕ) : ℝ) := by
      exact_mod_cast hnat
    linarith
  rw [hsplit]
  have hup := sum_n_W_o_le N
  have hlo := sum_n2_W_o_ge N
  have ha_pos : (0 : ℝ) < (a : ℝ) := by positivity
  have hK_pos : (0 : ℝ) < (K : ℝ) := by positivity
  have hKa : (a : ℝ) ≤ (K : ℝ) := by exact_mod_cast haK
  have hN_ge : (K : ℝ) / (a : ℝ) ≤ (N : ℝ) := by
    rw [div_le_iff₀ ha_pos]
    have h1 : K ≤ N * a := by
      have hN : N = M + 1 := rfl
      have hmod : a * M + K % a = K := Nat.div_add_mod K a
      have hlt : K % a < a := Nat.mod_lt K (by omega)
      nlinarith
    exact_mod_cast h1
  have hN_le : (N : ℝ) ≤ (K : ℝ) / (a : ℝ) + 1 := by
    have h1 : a * M ≤ K := Nat.mul_div_le K a
    have h2 : (M : ℝ) ≤ (K : ℝ) / (a : ℝ) := by
      rw [le_div_iff₀ ha_pos]
      exact_mod_cast (by linarith : M * a ≤ K)
    have hNcast : (N : ℝ) = (M : ℝ) + 1 := by push_cast [N]; ring
    linarith
  have hN_le2 : (N : ℝ) ≤ 2 * ((K : ℝ) / (a : ℝ)) := by
    have : (1 : ℝ) ≤ (K : ℝ) / (a : ℝ) := by rw [one_le_div ha_pos]; exact hKa
    linarith
  have hN2_le : (N : ℝ) ^ 2 ≤ ((K : ℝ) / (a : ℝ)) ^ 2 + 3 * ((K : ℝ) / (a : ℝ)) := by
    have h1 : (1 : ℝ) ≤ (K : ℝ) / (a : ℝ) := by rw [one_le_div ha_pos]; exact hKa
    nlinarith
  have hN3_ge : ((K : ℝ) / (a : ℝ)) ^ 3 ≤ (N : ℝ) ^ 3 :=
    pow_le_pow_left₀ (by positivity) hN_ge 3
  have haN2 : (a : ℝ) * (N : ℝ) ^ 2 ≤ 4 * ((K : ℝ) ^ 2 / (a : ℝ)) := by
    have hsq : (N : ℝ) ^ 2 ≤ 4 * ((K : ℝ) / (a : ℝ)) ^ 2 := by nlinarith
    have heq : (a : ℝ) * (4 * ((K : ℝ) / (a : ℝ)) ^ 2) = 4 * ((K : ℝ) ^ 2 / (a : ℝ)) := by
      field_simp
    nlinarith
  have haN : (a : ℝ) * (N : ℝ) ≤ 2 * (K : ℝ) := by
    have heq : (a : ℝ) * (2 * ((K : ℝ) / (a : ℝ))) = 2 * (K : ℝ) := by field_simp
    nlinarith
  have hlead : (K : ℝ) * ((768 : ℝ) / 35 * ((K : ℝ) / (a : ℝ)) ^ 2) -
      (a : ℝ) * ((512 : ℝ) / 35 * ((K : ℝ) / (a : ℝ)) ^ 3) =
      (256 : ℝ) / 35 * (K : ℝ) ^ 3 / (a : ℝ) ^ 2 := by
    field_simp; ring
  have hKN : (K : ℝ) * (N : ℝ) ≤ 2 * ((K : ℝ) ^ 2 / (a : ℝ)) := by
    have : (K : ℝ) * (2 * ((K : ℝ) / (a : ℝ))) = 2 * ((K : ℝ) ^ 2 / (a : ℝ)) := by ring
    nlinarith
  nlinarith

private lemma sum_sub_mul_W357_le (K b : ℕ) (hb : 1 ≤ b) (hbK : b ≤ K) :
    ((∑ u ∈ Icc 1 K, (K - b * u) * (u * W357 u) : ℕ) : ℝ) ≤
      (512 : ℝ) / 35 * (K : ℝ) ^ 3 / (b : ℝ) ^ 2 +
        3 * 10 ^ 8 * ((K : ℝ) ^ 2 / (b : ℝ) + (K : ℝ)) := by
  have hK1_nat : 1 ≤ K := by omega
  set M := K / b
  set N := M + 1
  have hcut : ∑ u ∈ Icc 1 K, (K - b * u) * (u * W357 u) =
      ∑ u ∈ range N, (K - b * u) * (u * W357 u) := by
    have h1 : ∑ u ∈ Icc 1 K, (K - b * u) * (u * W357 u) =
        ∑ u ∈ range (K + 1), (K - b * u) * (u * W357 u) := by
      have hr : range (K + 1) = insert 0 (Icc 1 K) := by
        ext x; simp only [mem_range, mem_insert, mem_Icc]; omega
      rw [hr, sum_insert (by simp)]
      simp
    rw [h1]
    have hNle : N ≤ K + 1 := by
      have : M ≤ K := Nat.div_le_self K b
      omega
    symm
    refine sum_subset (range_mono hNle) ?_
    intro u hu hnot
    simp only [mem_range] at hu hnot
    have hgt : K < b * u := by
      have hum : M + 1 ≤ u := by omega
      have hmod : b * M + K % b = K := Nat.div_add_mod K b
      have hlt : K % b < b := Nat.mod_lt K (by omega)
      nlinarith
    have hsub : K - b * u = 0 := by omega
    simp [hsub]
  rw [hcut]
  have hsplit : ((∑ u ∈ range N, (K - b * u) * (u * W357 u) : ℕ) : ℝ) =
      (K : ℝ) * ((∑ u ∈ range N, u * W357 u : ℕ) : ℝ) -
        (b : ℝ) * ((∑ u ∈ range N, u ^ 2 * W357 u : ℕ) : ℝ) := by
    have hnat : ∑ u ∈ range N, (K - b * u) * (u * W357 u) +
        b * (∑ u ∈ range N, u ^ 2 * W357 u) =
        K * (∑ u ∈ range N, u * W357 u) := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun u hu => ?_
      rw [mem_range] at hu
      have hle : b * u ≤ K := by
        have hum : u ≤ M := by omega
        calc b * u ≤ b * M := Nat.mul_le_mul_left b hum
          _ ≤ K := Nat.mul_div_le K b
      zify [hle]; ring
    have hR : ((∑ u ∈ range N, (K - b * u) * (u * W357 u) : ℕ) : ℝ) +
        (b : ℝ) * ((∑ u ∈ range N, u ^ 2 * W357 u : ℕ) : ℝ) =
        (K : ℝ) * ((∑ u ∈ range N, u * W357 u : ℕ) : ℝ) := by
      exact_mod_cast hnat
    linarith
  rw [hsplit]
  have hup := sum_n_W357_le N
  have hlo := sum_n2_W357_ge N
  have hb_pos : (0 : ℝ) < (b : ℝ) := by positivity
  have hK_pos : (0 : ℝ) < (K : ℝ) := by positivity
  have hKb : (b : ℝ) ≤ (K : ℝ) := by exact_mod_cast hbK
  have hN_ge : (K : ℝ) / (b : ℝ) ≤ (N : ℝ) := by
    rw [div_le_iff₀ hb_pos]
    have h1 : K ≤ N * b := by
      have hN : N = M + 1 := rfl
      have hmod : b * M + K % b = K := Nat.div_add_mod K b
      have hlt : K % b < b := Nat.mod_lt K (by omega)
      nlinarith
    exact_mod_cast h1
  have hN_le : (N : ℝ) ≤ (K : ℝ) / (b : ℝ) + 1 := by
    have h1 : b * M ≤ K := Nat.mul_div_le K b
    have h2 : (M : ℝ) ≤ (K : ℝ) / (b : ℝ) := by
      rw [le_div_iff₀ hb_pos]
      exact_mod_cast (by linarith : M * b ≤ K)
    have hNcast : (N : ℝ) = (M : ℝ) + 1 := by push_cast [N]; ring
    linarith
  have hN_le2 : (N : ℝ) ≤ 2 * ((K : ℝ) / (b : ℝ)) := by
    have : (1 : ℝ) ≤ (K : ℝ) / (b : ℝ) := by rw [one_le_div hb_pos]; exact hKb
    linarith
  have hN2_le : (N : ℝ) ^ 2 ≤ ((K : ℝ) / (b : ℝ)) ^ 2 + 3 * ((K : ℝ) / (b : ℝ)) := by
    have h1 : (1 : ℝ) ≤ (K : ℝ) / (b : ℝ) := by rw [one_le_div hb_pos]; exact hKb
    nlinarith
  have hN3_ge : ((K : ℝ) / (b : ℝ)) ^ 3 ≤ (N : ℝ) ^ 3 :=
    pow_le_pow_left₀ (by positivity) hN_ge 3
  have hbN2 : (b : ℝ) * (N : ℝ) ^ 2 ≤ 4 * ((K : ℝ) ^ 2 / (b : ℝ)) := by
    have hsq : (N : ℝ) ^ 2 ≤ 4 * ((K : ℝ) / (b : ℝ)) ^ 2 := by nlinarith
    have heq : (b : ℝ) * (4 * ((K : ℝ) / (b : ℝ)) ^ 2) = 4 * ((K : ℝ) ^ 2 / (b : ℝ)) := by
      field_simp
    nlinarith
  have hbN : (b : ℝ) * (N : ℝ) ≤ 2 * (K : ℝ) := by
    have heq : (b : ℝ) * (2 * ((K : ℝ) / (b : ℝ))) = 2 * (K : ℝ) := by field_simp
    nlinarith
  have hlead : (K : ℝ) * ((1536 : ℝ) / 35 * ((K : ℝ) / (b : ℝ)) ^ 2) -
      (b : ℝ) * ((1024 : ℝ) / 35 * ((K : ℝ) / (b : ℝ)) ^ 3) =
      (512 : ℝ) / 35 * (K : ℝ) ^ 3 / (b : ℝ) ^ 2 := by
    field_simp; ring
  have hKN : (K : ℝ) * (N : ℝ) ≤ 2 * ((K : ℝ) ^ 2 / (b : ℝ)) := by
    have : (K : ℝ) * (2 * ((K : ℝ) / (b : ℝ))) = 2 * ((K : ℝ) ^ 2 / (b : ℝ)) := by ring
    nlinarith
  nlinarith

private lemma sum_rawE_odd1_le (K : ℕ) (hK : 1 ≤ K) :
    ((∑ d ∈ (Icc 1 K).filter (fun d => d % 2 = 1),
        rawE K d * Nat.totient d : ℕ) : ℝ) ≤
      (43104 : ℝ) / 99225 * (K : ℝ) ^ 3 +
        10 ^ 7 * (K : ℝ) ^ 2 * (Real.log (2 * (K : ℝ)) + 1) := by
  let S_odd1 := (Icc 1 K).filter (fun d => d % 2 = 1)
  have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hlog_nonneg : 0 ≤ Real.log (2 * (K : ℝ)) := Real.log_nonneg (by linarith)
  have hmul : 105 * (∑ d ∈ S_odd1, rawE K d * Nat.totient d) ≤
      2 * K * (∑ d ∈ range (K + 1), d * W_o d) +
        ∑ j ∈ Ico 1 K, ∑ d ∈ Icc 1 K, (K - (2 * j + 1) * d) * (d * W_o d) := by
    rw [mul_sum]
    calc ∑ d ∈ S_odd1, 105 * (rawE K d * Nat.totient d)
        ≤ ∑ d ∈ S_odd1, rawE K d * (d * W_o d) := by
          refine sum_le_sum fun d hd => ?_
          simp only [S_odd1, mem_filter, mem_Icc] at hd
          have hphi := totient_odd_le_W_o d hd.2
          have : 105 * (rawE K d * Nat.totient d) = rawE K d * (105 * Nat.totient d) := by ring
          rw [this]; exact Nat.mul_le_mul_left _ hphi
      _ = ∑ d ∈ S_odd1, (2 * K * (d * W_o d) +
            ∑ j ∈ Ico 1 K, (K - (2 * j + 1) * d) * (d * W_o d)) := by
          refine sum_congr rfl fun d hd => ?_
          simp only [S_odd1, mem_filter, mem_Icc] at hd
          rw [rawE_odd_inner_eq K d hd.1.1 hd.1.2 hd.2, add_mul, sum_mul]
      _ = (∑ d ∈ S_odd1, 2 * K * (d * W_o d)) +
            ∑ d ∈ S_odd1, ∑ j ∈ Ico 1 K, (K - (2 * j + 1) * d) * (d * W_o d) :=
          sum_add_distrib
      _ ≤ 2 * K * (∑ d ∈ range (K + 1), d * W_o d) +
            ∑ j ∈ Ico 1 K, ∑ d ∈ Icc 1 K, (K - (2 * j + 1) * d) * (d * W_o d) := by
          rw [← mul_sum, sum_comm]
          refine Nat.add_le_add (Nat.mul_le_mul_left _ ?_) (sum_le_sum fun j _ => ?_)
          · refine sum_le_sum_of_subset ?_
            intro d hd
            simp only [S_odd1, mem_filter, mem_Icc, mem_range] at hd ⊢; omega
          · refine sum_le_sum_of_subset ?_
            intro d hd; simp only [S_odd1, mem_filter] at hd; exact hd.1
  have hmulR : (105 : ℝ) * ((∑ d ∈ S_odd1, rawE K d * Nat.totient d : ℕ) : ℝ) ≤
      2 * (K : ℝ) * ((∑ d ∈ range (K + 1), d * W_o d : ℕ) : ℝ) +
        ∑ j ∈ Ico 1 K,
          ((∑ d ∈ Icc 1 K, (K - (2 * j + 1) * d) * (d * W_o d) : ℕ) : ℝ) := by
    have hcast : ((105 * (∑ d ∈ S_odd1, rawE K d * Nat.totient d) : ℕ) : ℝ) ≤
        ((2 * K * (∑ d ∈ range (K + 1), d * W_o d) +
          ∑ j ∈ Ico 1 K,
            ∑ d ∈ Icc 1 K, (K - (2 * j + 1) * d) * (d * W_o d) : ℕ) : ℝ) := by
      exact_mod_cast hmul
    rw [Nat.cast_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_sum] at hcast
    norm_num at hcast ⊢
    exact hcast
  have hfirst : 2 * (K : ℝ) * ((∑ d ∈ range (K + 1), d * W_o d : ℕ) : ℝ) ≤
      (1536 : ℝ) / 35 * (K : ℝ) ^ 3 + 100000 * (K : ℝ) ^ 2 := by
    have h1 := sum_n_W_o_le (K + 1)
    rw [Nat.cast_add, Nat.cast_one] at h1
    nlinarith
  have hsecond : ∑ j ∈ Ico 1 K,
      ((∑ d ∈ Icc 1 K, (K - (2 * j + 1) * d) * (d * W_o d) : ℕ) : ℝ) ≤
      (256 : ℝ) / 35 * (17 / 72) * (K : ℝ) ^ 3 +
        6 * 10 ^ 8 * (K : ℝ) ^ 2 * (Real.log (2 * (K : ℝ)) + 1) := by
    have hterm : ∀ j ∈ Ico 1 K,
        ((∑ d ∈ Icc 1 K, (K - (2 * j + 1) * d) * (d * W_o d) : ℕ) : ℝ) ≤
          (256 : ℝ) / 35 * (K : ℝ) ^ 3 * (1 / ((2 * j + 1 : ℕ) : ℝ) ^ 2) +
            (3 * 10 ^ 8 * (K : ℝ) ^ 2) * (1 / ((2 * j + 1 : ℕ) : ℝ)) +
            3 * 10 ^ 8 * (K : ℝ) := by
      intro j _
      by_cases hle : 2 * j + 1 ≤ K
      · have hsub := sum_sub_mul_W_o_le K (2 * j + 1) (by omega) hle
        have heq1 : (256 : ℝ) / 35 * (K : ℝ) ^ 3 / ((2 * j + 1 : ℕ) : ℝ) ^ 2 =
            (256 : ℝ) / 35 * (K : ℝ) ^ 3 * (1 / ((2 * j + 1 : ℕ) : ℝ) ^ 2) := by ring
        have heq2 : (K : ℝ) ^ 2 / ((2 * j + 1 : ℕ) : ℝ) =
            (K : ℝ) ^ 2 * (1 / ((2 * j + 1 : ℕ) : ℝ)) := by ring
        linarith
      · have hzero : ∑ d ∈ Icc 1 K, (K - (2 * j + 1) * d) * (d * W_o d) = 0 := by
          refine sum_eq_zero fun d hd => ?_
          rw [mem_Icc] at hd
          have : K < (2 * j + 1) * d := by nlinarith
          have : K - (2 * j + 1) * d = 0 := by omega
          simp [this]
        rw [hzero]; simp only [Nat.cast_zero]; positivity
    have hsum := sum_le_sum hterm
    rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum,
      sum_const, Nat.card_Ico, nsmul_eq_mul] at hsum
    have hsq := sum_odd_inv_sq_from_one_le K
    have hinv : ∑ j ∈ Ico 1 K, (1 : ℝ) / ((2 * j + 1 : ℕ) : ℝ) ≤
        Real.log (2 * (K : ℝ)) + 1 := by
      refine le_trans (sum_le_sum_of_subset_of_nonneg ?_
        (fun _ _ _ => by positivity)) (sum_inv_odd_le K hK)
      intro j hj; simp only [mem_Ico, mem_range] at hj ⊢; omega
    have hcard : ((K - 1 : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast (by omega : K - 1 ≤ K)
    have h1 : (256 : ℝ) / 35 * (K : ℝ) ^ 3 *
        (∑ j ∈ Ico 1 K, (1 : ℝ) / ((2 * j + 1 : ℕ) : ℝ) ^ 2) ≤
        (256 : ℝ) / 35 * (17 / 72) * (K : ℝ) ^ 3 := by
      have := mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ (256 : ℝ) / 35 * (K : ℝ) ^ 3)
      linarith
    have h2 : (3 * 10 ^ 8 * (K : ℝ) ^ 2) *
        (∑ j ∈ Ico 1 K, (1 : ℝ) / ((2 * j + 1 : ℕ) : ℝ)) ≤
        3 * 10 ^ 8 * (K : ℝ) ^ 2 * (Real.log (2 * (K : ℝ)) + 1) := by
      have := mul_le_mul_of_nonneg_left hinv (by positivity : (0 : ℝ) ≤ 3 * 10 ^ 8 * (K : ℝ) ^ 2)
      linarith
    have h3 : ((K - 1 : ℕ) : ℝ) * (3 * 10 ^ 8 * (K : ℝ)) ≤
        3 * 10 ^ 8 * (K : ℝ) ^ 2 * (Real.log (2 * (K : ℝ)) + 1) := by nlinarith
    linarith
  dsimp only [S_odd1] at hmulR
  nlinarith

private lemma sum_rawE_odd2_le (K : ℕ) (hK : 1 ≤ K) :
    ((∑ d ∈ (Icc (K + 1) (2 * K)).filter (fun d => d % 2 = 1),
        rawE K d * Nat.totient d : ℕ) : ℝ) ≤
      (1024 : ℝ) / 3675 * (K : ℝ) ^ 3 +
        10 ^ 7 * (K : ℝ) ^ 2 * (Real.log (2 * (K : ℝ)) + 1) := by
  let S_odd2 := (Icc (K + 1) (2 * K)).filter (fun d => d % 2 = 1)
  have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hlog_nonneg : 0 ≤ Real.log (2 * (K : ℝ)) := Real.log_nonneg (by linarith)
  have hmul : 105 * (∑ d ∈ S_odd2, rawE K d * Nat.totient d) ≤
      ∑ d ∈ Icc (K + 1) (2 * K), (2 * K + 1 - d) * (d * W_o d) := by
    rw [mul_sum]
    calc ∑ d ∈ S_odd2, 105 * (rawE K d * Nat.totient d)
        ≤ ∑ d ∈ S_odd2, rawE K d * (d * W_o d) := by
          refine sum_le_sum fun d hd => ?_
          simp only [S_odd2, mem_filter, mem_Icc] at hd
          have hphi := totient_odd_le_W_o d hd.2
          have : 105 * (rawE K d * Nat.totient d) = rawE K d * (105 * Nat.totient d) := by ring
          rw [this]; exact Nat.mul_le_mul_left _ hphi
      _ = ∑ d ∈ S_odd2, (2 * K + 1 - d) * (d * W_o d) := by
          refine sum_congr rfl fun d hd => ?_
          simp only [S_odd2, mem_filter, mem_Icc] at hd
          have hd0 : d ≠ 0 := by omega
          have hnotK : ¬ d ≤ K := by omega
          have hraw : rawE K d = 2 * K + 1 - d := by
            unfold rawE
            simp only [hd0, ↓reduceIte, hd.2, hnotK, hd.1.2]
            omega
          rw [hraw]
      _ ≤ ∑ d ∈ Icc (K + 1) (2 * K), (2 * K + 1 - d) * (d * W_o d) :=
          sum_le_sum_of_subset (filter_subset _ _)
  have hsplit_nat :
      (∑ d ∈ Icc (K + 1) (2 * K), (2 * K + 1 - d) * (d * W_o d)) +
        (∑ d ∈ Icc (K + 1) (2 * K), d ^ 2 * W_o d) =
      (2 * K + 1) * (∑ d ∈ Icc (K + 1) (2 * K), d * W_o d) := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun d hd => ?_
    rw [mem_Icc] at hd
    zify [show d ≤ 2 * K + 1 by omega]; ring
  have hIcc_diff : ∀ f : ℕ → ℕ,
      (∑ d ∈ Icc (K + 1) (2 * K), f d) + (∑ d ∈ range (K + 1), f d) =
        ∑ d ∈ range (2 * K + 1), f d := by
    intro f
    have hunion : range (2 * K + 1) =
        Icc (K + 1) (2 * K) ∪ range (K + 1) := by
      ext x; simp only [mem_range, mem_union, mem_Icc]; omega
    rw [hunion, sum_union]
    rw [disjoint_left]
    intro x hx1 hx2
    simp only [mem_Icc, mem_range] at hx1 hx2; omega
  have hd1 := hIcc_diff (fun d => d * W_o d)
  have hd2 := hIcc_diff (fun d => d ^ 2 * W_o d)
  have hmulR : (105 : ℝ) * ((∑ d ∈ S_odd2, rawE K d * Nat.totient d : ℕ) : ℝ) ≤
      ((∑ d ∈ Icc (K + 1) (2 * K), (2 * K + 1 - d) * (d * W_o d) : ℕ) : ℝ) := by
    exact_mod_cast hmul
  have hspR : ((∑ d ∈ Icc (K + 1) (2 * K), (2 * K + 1 - d) * (d * W_o d) : ℕ) : ℝ) =
      (2 * (K : ℝ) + 1) *
        (((∑ d ∈ range (2 * K + 1), d * W_o d : ℕ) : ℝ) -
          ((∑ d ∈ range (K + 1), d * W_o d : ℕ) : ℝ)) -
      (((∑ d ∈ range (2 * K + 1), d ^ 2 * W_o d : ℕ) : ℝ) -
        ((∑ d ∈ range (K + 1), d ^ 2 * W_o d : ℕ) : ℝ)) := by
    have h1 : ((∑ d ∈ Icc (K + 1) (2 * K), (2 * K + 1 - d) * (d * W_o d) : ℕ) : ℝ) +
        ((∑ d ∈ Icc (K + 1) (2 * K), d ^ 2 * W_o d : ℕ) : ℝ) =
        ((2 * K + 1 : ℕ) : ℝ) * ((∑ d ∈ Icc (K + 1) (2 * K), d * W_o d : ℕ) : ℝ) := by
      exact_mod_cast hsplit_nat
    have h2 : ((∑ d ∈ Icc (K + 1) (2 * K), d * W_o d : ℕ) : ℝ) +
        ((∑ d ∈ range (K + 1), d * W_o d : ℕ) : ℝ) =
        ((∑ d ∈ range (2 * K + 1), d * W_o d : ℕ) : ℝ) := by exact_mod_cast hd1
    have h3 : ((∑ d ∈ Icc (K + 1) (2 * K), d ^ 2 * W_o d : ℕ) : ℝ) +
        ((∑ d ∈ range (K + 1), d ^ 2 * W_o d : ℕ) : ℝ) =
        ((∑ d ∈ range (2 * K + 1), d ^ 2 * W_o d : ℕ) : ℝ) := by exact_mod_cast hd2
    have h2K1 : ((2 * K + 1 : ℕ) : ℝ) = 2 * (K : ℝ) + 1 := by push_cast; ring
    rw [h2K1] at h1
    nlinarith
  have hu1 := sum_n_W_o_le (2 * K + 1)
  have hl1 := sum_n_W_o_ge (K + 1)
  have hl2 := sum_n2_W_o_ge (2 * K + 1)
  have hu2 := sum_n2_W_o_le (K + 1)
  have hc2K : ((2 * K + 1 : ℕ) : ℝ) = 2 * (K : ℝ) + 1 := by push_cast; ring
  have hcK1 : ((K + 1 : ℕ) : ℝ) = (K : ℝ) + 1 := by push_cast; ring
  rw [hc2K] at hu1 hl2
  rw [hcK1] at hl1 hu2
  dsimp only [S_odd2] at hmulR
  nlinarith

private lemma sum_rawE_mod2_le (K : ℕ) (hK : 1 ≤ K) :
    ((∑ d ∈ (Icc 1 (4 * K)).filter (fun d => d % 4 = 2),
        rawE K d * Nat.totient d : ℕ) : ℝ) ≤
      (256 : ℝ) / 3675 * (89 / 72) * (K : ℝ) ^ 3 +
        10 ^ 7 * (K : ℝ) ^ 2 * (Real.log (2 * (K : ℝ)) + 1) := by
  let S_mod2 := (Icc 1 (4 * K)).filter (fun d => d % 4 = 2)
  have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hlog_nonneg : 0 ≤ Real.log (2 * (K : ℝ)) := Real.log_nonneg (by linarith)
  have hmul : 105 * (∑ d ∈ S_mod2, rawE K d * Nat.totient d) ≤
      ∑ j ∈ range K, ∑ h ∈ Icc 1 K, (K - (2 * j + 1) * h) * (h * W_o h) := by
    have hbij : ∑ d ∈ S_mod2, rawE K d * Nat.totient d =
        ∑ h ∈ (Icc 1 (2 * K)).filter (fun h => h % 2 = 1),
          R_odd K h * Nat.totient h := by
      have hmap : S_mod2 = ((Icc 1 (2 * K)).filter (fun h => h % 2 = 1)).image (2 * ·) := by
        ext d
        simp only [S_mod2, mem_filter, mem_Icc, mem_image]
        constructor
        · intro ⟨⟨h1, h2⟩, h4⟩
          exact ⟨d / 2, ⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩
        · rintro ⟨h, ⟨⟨h1, h2⟩, hodd⟩, rfl⟩
          exact ⟨⟨by omega, by omega⟩, by omega⟩
      rw [hmap, sum_image (fun a _ b _ hab => by omega)]
      refine sum_congr rfl fun h hh => ?_
      simp only [mem_filter, mem_Icc] at hh
      have hraw : rawE K (2 * h) = R_odd K h := by
        unfold rawE
        have h0 : 2 * h ≠ 0 := by omega
        have h4 : (2 * h) % 4 = 2 := by omega
        have hdiv : 2 * h / 2 = h := by omega
        simp [h0, h4, hdiv]
      have hphi : Nat.totient (2 * h) = Nat.totient h := by
        have hcop : Nat.Coprime 2 h := by
          rw [Nat.coprime_two_left]
          exact Nat.odd_iff.mpr hh.2
        rw [Nat.totient_mul hcop]
        simp
      rw [hraw, hphi]
    rw [hbij, mul_sum]
    calc ∑ h ∈ (Icc 1 (2 * K)).filter (fun h => h % 2 = 1),
          105 * (R_odd K h * Nat.totient h)
        ≤ ∑ h ∈ (Icc 1 (2 * K)).filter (fun h => h % 2 = 1),
            R_odd K h * (h * W_o h) := by
          refine sum_le_sum fun h hh => ?_
          simp only [mem_filter, mem_Icc] at hh
          have hphi := totient_odd_le_W_o h hh.2
          have : 105 * (R_odd K h * Nat.totient h) = R_odd K h * (105 * Nat.totient h) := by ring
          rw [this]; exact Nat.mul_le_mul_left _ hphi
      _ = ∑ h ∈ (Icc 1 (2 * K)).filter (fun h => h % 2 = 1),
            ∑ j ∈ range K, (K - (2 * j + 1) * h) * (h * W_o h) := by
          refine sum_congr rfl fun h _ => ?_
          unfold R_odd; rw [sum_mul]
      _ = ∑ j ∈ range K,
            ∑ h ∈ (Icc 1 (2 * K)).filter (fun h => h % 2 = 1),
              (K - (2 * j + 1) * h) * (h * W_o h) := sum_comm
      _ ≤ ∑ j ∈ range K,
            ∑ h ∈ Icc 1 K, (K - (2 * j + 1) * h) * (h * W_o h) := by
          refine sum_le_sum fun j _ => ?_
          have hcut : ∑ h ∈ (Icc 1 (2 * K)).filter (fun h => h % 2 = 1),
              (K - (2 * j + 1) * h) * (h * W_o h) =
              ∑ h ∈ (Icc 1 K).filter (fun h => h % 2 = 1),
                (K - (2 * j + 1) * h) * (h * W_o h) := by
            symm
            refine sum_subset ?_ ?_
            · intro h hh; simp only [mem_filter, mem_Icc] at hh ⊢; omega
            · intro h hh hnot
              simp only [mem_filter, mem_Icc] at hh hnot
              have hKh : K < h := by omega
              have hgt : K < (2 * j + 1) * h := by nlinarith
              have : K - (2 * j + 1) * h = 0 := by omega
              simp [this]
          rw [hcut]
          exact sum_le_sum_of_subset (filter_subset _ _)
  have hmulR : (105 : ℝ) * ((∑ d ∈ S_mod2, rawE K d * Nat.totient d : ℕ) : ℝ) ≤
      ∑ j ∈ range K,
        ((∑ h ∈ Icc 1 K, (K - (2 * j + 1) * h) * (h * W_o h) : ℕ) : ℝ) := by
    have hcast : ((105 * (∑ d ∈ S_mod2, rawE K d * Nat.totient d) : ℕ) : ℝ) ≤
        ((∑ j ∈ range K,
          ∑ h ∈ Icc 1 K, (K - (2 * j + 1) * h) * (h * W_o h) : ℕ) : ℝ) := by
      exact_mod_cast hmul
    rw [Nat.cast_mul, Nat.cast_sum] at hcast
    norm_num at hcast ⊢
    exact hcast
  have hterm : ∀ j ∈ range K,
      ((∑ h ∈ Icc 1 K, (K - (2 * j + 1) * h) * (h * W_o h) : ℕ) : ℝ) ≤
        (256 : ℝ) / 35 * (K : ℝ) ^ 3 * (1 / ((2 * j + 1 : ℕ) : ℝ) ^ 2) +
          (3 * 10 ^ 8 * (K : ℝ) ^ 2) * (1 / ((2 * j + 1 : ℕ) : ℝ)) +
          3 * 10 ^ 8 * (K : ℝ) := by
    intro j _
    by_cases hle : 2 * j + 1 ≤ K
    · have hsub := sum_sub_mul_W_o_le K (2 * j + 1) (by omega) hle
      have heq1 : (256 : ℝ) / 35 * (K : ℝ) ^ 3 / ((2 * j + 1 : ℕ) : ℝ) ^ 2 =
          (256 : ℝ) / 35 * (K : ℝ) ^ 3 * (1 / ((2 * j + 1 : ℕ) : ℝ) ^ 2) := by ring
      have heq2 : (K : ℝ) ^ 2 / ((2 * j + 1 : ℕ) : ℝ) =
          (K : ℝ) ^ 2 * (1 / ((2 * j + 1 : ℕ) : ℝ)) := by ring
      linarith
    · have hzero : ∑ h ∈ Icc 1 K, (K - (2 * j + 1) * h) * (h * W_o h) = 0 := by
        refine sum_eq_zero fun h hh => ?_
        rw [mem_Icc] at hh
        have : K < (2 * j + 1) * h := by nlinarith
        have : K - (2 * j + 1) * h = 0 := by omega
        simp [this]
      rw [hzero]; simp only [Nat.cast_zero]; positivity
  have hsum := sum_le_sum hterm
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum,
    sum_const, card_range, nsmul_eq_mul] at hsum
  have hsq := sum_odd_inv_sq_le K
  have hinv := sum_inv_odd_le K hK
  have h1 : (256 : ℝ) / 35 * (K : ℝ) ^ 3 *
      (∑ j ∈ range K, (1 : ℝ) / ((2 * j + 1 : ℕ) : ℝ) ^ 2) ≤
      (256 : ℝ) / 35 * (89 / 72) * (K : ℝ) ^ 3 := by
    have := mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ (256 : ℝ) / 35 * (K : ℝ) ^ 3)
    linarith
  have h2 : (3 * 10 ^ 8 * (K : ℝ) ^ 2) *
      (∑ j ∈ range K, (1 : ℝ) / ((2 * j + 1 : ℕ) : ℝ)) ≤
      3 * 10 ^ 8 * (K : ℝ) ^ 2 * (Real.log (2 * (K : ℝ)) + 1) := by
    have := mul_le_mul_of_nonneg_left hinv (by positivity : (0 : ℝ) ≤ 3 * 10 ^ 8 * (K : ℝ) ^ 2)
    linarith
  have h3 : (K : ℝ) * (3 * 10 ^ 8 * (K : ℝ)) ≤
      3 * 10 ^ 8 * (K : ℝ) ^ 2 * (Real.log (2 * (K : ℝ)) + 1) := by nlinarith
  have hpos_err : 0 ≤ (K : ℝ) ^ 2 * (Real.log (2 * (K : ℝ)) + 1) := by positivity
  dsimp only [S_mod2] at hmulR
  linarith

private lemma sum_rawE_mod0_le (K : ℕ) (hK : 1 ≤ K) :
    ((∑ d ∈ (Icc 1 (4 * K)).filter (fun d => d % 4 = 0),
        rawE K d * Nat.totient d : ℕ) : ℝ) ≤
      ((256 : ℝ) / 3675 * (89 / 72) + (1024 : ℝ) / 3675) * (K : ℝ) ^ 3 +
        3 * 10 ^ 7 * (K : ℝ) ^ 2 * (Real.log (2 * (K : ℝ)) + 1) := by
  let S_mod0 := (Icc 1 (4 * K)).filter (fun d => d % 4 = 0)
  have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hlog_nonneg : 0 ≤ Real.log (2 * (K : ℝ)) := Real.log_nonneg (by linarith)
  have hmul : 105 * (∑ d ∈ S_mod0, rawE K d * Nat.totient d) ≤
      2 * (∑ j ∈ range K, ∑ u ∈ Icc 1 K,
            (K - (2 * (2 * j + 1)) * u) * (u * W357 u)) +
      2 * (∑ u ∈ Icc 1 K, (K - 1 * u) * (u * W357 u)) := by
    have hmap : S_mod0 = (Icc 1 K).image (4 * ·) := by
      ext d
      simp only [S_mod0, mem_filter, mem_Icc, mem_image]
      constructor
      · intro ⟨⟨h1, h2⟩, h4⟩; exact ⟨d / 4, ⟨by omega, by omega⟩, by omega⟩
      · rintro ⟨u, ⟨h1, h2⟩, rfl⟩; exact ⟨⟨by omega, by omega⟩, by omega⟩
    rw [hmap, sum_image (fun a _ b _ hab => by omega), mul_sum]
    calc ∑ u ∈ Icc 1 K, 105 * (rawE K (4 * u) * Nat.totient (4 * u))
        ≤ ∑ u ∈ Icc 1 K, rawE K (4 * u) * (2 * u * W357 u) := by
          refine sum_le_sum fun u hu => ?_
          have hphi := totient_four_mul_le_W357 u
          have : 105 * (rawE K (4 * u) * Nat.totient (4 * u)) =
              rawE K (4 * u) * (105 * Nat.totient (4 * u)) := by ring
          rw [this]; exact Nat.mul_le_mul_left _ hphi
      _ ≤ ∑ u ∈ Icc 1 K,
            (2 * (∑ j ∈ range K, (K - (2 * (2 * j + 1)) * u) * (u * W357 u)) +
              2 * ((K - 1 * u) * (u * W357 u))) := by
          refine sum_le_sum fun u hu => ?_
          rw [mem_Icc] at hu
          have hraw : rawE K (4 * u) = R_odd K (2 * u) + (K - u - 1) := by
            unfold rawE
            have h0 : 4 * u ≠ 0 := by omega
            have h2 : (4 * u) % 2 ≠ 1 := by omega
            have hd2 : 4 * u / 2 = 2 * u := by omega
            have hd4 : 4 * u / 4 = u := by omega
            simp [h0, h2, hd2, hd4]
          rw [hraw, add_mul]
          refine Nat.add_le_add ?_ ?_
          · unfold R_odd
            rw [sum_mul, mul_sum]
            refine sum_le_sum fun j _ => ?_
            have hmul_eq : (2 * j + 1) * (2 * u) = (2 * (2 * j + 1)) * u := by ring
            rw [hmul_eq]; exact le_of_eq (by ring)
          · have hsub : K - u - 1 ≤ K - 1 * u := by omega
            calc (K - u - 1) * (2 * u * W357 u)
                ≤ (K - 1 * u) * (2 * u * W357 u) := Nat.mul_le_mul_right _ hsub
              _ = 2 * ((K - 1 * u) * (u * W357 u)) := by ring
      _ = 2 * (∑ j ∈ range K, ∑ u ∈ Icc 1 K,
            (K - (2 * (2 * j + 1)) * u) * (u * W357 u)) +
          2 * (∑ u ∈ Icc 1 K, (K - 1 * u) * (u * W357 u)) := by
          rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_comm]
  have hmulR : (105 : ℝ) * ((∑ d ∈ S_mod0, rawE K d * Nat.totient d : ℕ) : ℝ) ≤
      2 * (∑ j ∈ range K,
            ((∑ u ∈ Icc 1 K, (K - (2 * (2 * j + 1)) * u) * (u * W357 u) : ℕ) : ℝ)) +
      2 * ((∑ u ∈ Icc 1 K, (K - 1 * u) * (u * W357 u) : ℕ) : ℝ) := by
    have hcast : ((105 * (∑ d ∈ S_mod0, rawE K d * Nat.totient d) : ℕ) : ℝ) ≤
        ((2 * (∑ j ∈ range K, ∑ u ∈ Icc 1 K,
            (K - (2 * (2 * j + 1)) * u) * (u * W357 u)) +
          2 * (∑ u ∈ Icc 1 K, (K - 1 * u) * (u * W357 u)) : ℕ) : ℝ) := by
      exact_mod_cast hmul
    rw [Nat.cast_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_sum] at hcast
    norm_num at hcast ⊢
    exact hcast
  have hterm : ∀ j ∈ range K,
      ((∑ u ∈ Icc 1 K, (K - (2 * (2 * j + 1)) * u) * (u * W357 u) : ℕ) : ℝ) ≤
        (128 : ℝ) / 35 * (K : ℝ) ^ 3 * (1 / ((2 * j + 1 : ℕ) : ℝ) ^ 2) +
          (3 * 10 ^ 8 * (K : ℝ) ^ 2) * (1 / ((2 * j + 1 : ℕ) : ℝ)) +
          3 * 10 ^ 8 * (K : ℝ) := by
    intro j _
    by_cases hle : 2 * (2 * j + 1) ≤ K
    · have hsub := sum_sub_mul_W357_le K (2 * (2 * j + 1)) (by omega) hle
      have heq1 : (512 : ℝ) / 35 * (K : ℝ) ^ 3 / ((2 * (2 * j + 1) : ℕ) : ℝ) ^ 2 =
          (128 : ℝ) / 35 * (K : ℝ) ^ 3 * (1 / ((2 * j + 1 : ℕ) : ℝ) ^ 2) := by
        push_cast; field_simp; ring
      have heq2 : (K : ℝ) ^ 2 / ((2 * (2 * j + 1) : ℕ) : ℝ) ≤
          (K : ℝ) ^ 2 * (1 / ((2 * j + 1 : ℕ) : ℝ)) := by
        push_cast
        have ha : (0 : ℝ) < (2 * (j : ℝ) + 1) := by positivity
        have heq2' : (K : ℝ) ^ 2 / (2 * (2 * (j : ℝ) + 1)) =
            (1 / 2) * ((K : ℝ) ^ 2 * (1 / (2 * (j : ℝ) + 1))) := by field_simp
        have hnn : 0 ≤ (K : ℝ) ^ 2 * (1 / (2 * (j : ℝ) + 1)) := by positivity
        linarith
      linarith
    · have hzero : ∑ u ∈ Icc 1 K,
          (K - (2 * (2 * j + 1)) * u) * (u * W357 u) = 0 := by
        refine sum_eq_zero fun u hu => ?_
        rw [mem_Icc] at hu
        have : K < (2 * (2 * j + 1)) * u := by nlinarith
        have : K - (2 * (2 * j + 1)) * u = 0 := by omega
        simp [this]
      rw [hzero]; simp only [Nat.cast_zero]; positivity
  have hsum := sum_le_sum hterm
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum,
    sum_const, card_range, nsmul_eq_mul] at hsum
  have hsq := sum_odd_inv_sq_le K
  have hinv := sum_inv_odd_le K hK
  have h1 : (128 : ℝ) / 35 * (K : ℝ) ^ 3 *
      (∑ j ∈ range K, (1 : ℝ) / ((2 * j + 1 : ℕ) : ℝ) ^ 2) ≤
      (128 : ℝ) / 35 * (89 / 72) * (K : ℝ) ^ 3 := by
    have := mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ (128 : ℝ) / 35 * (K : ℝ) ^ 3)
    linarith
  have h2 : (3 * 10 ^ 8 * (K : ℝ) ^ 2) *
      (∑ j ∈ range K, (1 : ℝ) / ((2 * j + 1 : ℕ) : ℝ)) ≤
      3 * 10 ^ 8 * (K : ℝ) ^ 2 * (Real.log (2 * (K : ℝ)) + 1) := by
    have := mul_le_mul_of_nonneg_left hinv (by positivity : (0 : ℝ) ≤ 3 * 10 ^ 8 * (K : ℝ) ^ 2)
    linarith
  have h3 : (K : ℝ) * (3 * 10 ^ 8 * (K : ℝ)) ≤
      3 * 10 ^ 8 * (K : ℝ) ^ 2 * (Real.log (2 * (K : ℝ)) + 1) := by nlinarith
  have hpart2 : 2 * ((∑ u ∈ Icc 1 K, (K - 1 * u) * (u * W357 u) : ℕ) : ℝ) ≤
      (1024 : ℝ) / 35 * (K : ℝ) ^ 3 +
        12 * 10 ^ 8 * (K : ℝ) ^ 2 * (Real.log (2 * (K : ℝ)) + 1) := by
    have h4 := sum_sub_mul_W357_le K 1 (le_refl 1) hK
    simp only [Nat.cast_one, one_pow, div_one] at h4
    nlinarith
  have hpos_err : 0 ≤ (K : ℝ) ^ 2 * (Real.log (2 * (K : ℝ)) + 1) := by positivity
  dsimp only [S_mod0] at hmulR
  linarith

private lemma sum_rawE_totient_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ K : ℕ, 1 ≤ K →
      ((∑ d ∈ Icc 1 (4 * K), rawE K d * Nat.totient d : ℕ) : ℝ) ≤
        (115488 : ℝ) / 99225 * (K : ℝ) ^ 3 +
          C * (K : ℝ) ^ 2 * (Real.log (2 * (K : ℝ)) + 1) := by
  refine ⟨6 * 10 ^ 7, by positivity, fun K hK => ?_⟩
  let S_odd1 := (Icc 1 K).filter (fun d => d % 2 = 1)
  let S_odd2 := (Icc (K + 1) (2 * K)).filter (fun d => d % 2 = 1)
  let S_mod2 := (Icc 1 (4 * K)).filter (fun d => d % 4 = 2)
  let S_mod0 := (Icc 1 (4 * K)).filter (fun d => d % 4 = 0)
  have hdecomp : ∑ d ∈ Icc 1 (4 * K), rawE K d * Nat.totient d =
      (∑ d ∈ S_odd1, rawE K d * Nat.totient d) +
      (∑ d ∈ S_odd2, rawE K d * Nat.totient d) +
      (∑ d ∈ S_mod2, rawE K d * Nat.totient d) +
      (∑ d ∈ S_mod0, rawE K d * Nat.totient d) := by
    have hsplit_odd : ∑ d ∈ Icc 1 (4 * K), rawE K d * Nat.totient d =
        (∑ d ∈ (Icc 1 (4 * K)).filter (fun d => d % 2 = 1), rawE K d * Nat.totient d) +
        (∑ d ∈ (Icc 1 (4 * K)).filter (fun d => d % 2 = 0), rawE K d * Nat.totient d) := by
      have := (Finset.sum_filter_add_sum_filter_not (Icc 1 (4 * K))
        (fun d => d % 2 = 1) (fun d => rawE K d * Nat.totient d)).symm
      rw [this]; congr 1; refine sum_congr ?_ (fun _ _ => rfl)
      ext x; simp only [mem_filter, mem_Icc]; omega
    have hodd_split :
        ∑ d ∈ (Icc 1 (4 * K)).filter (fun d => d % 2 = 1), rawE K d * Nat.totient d =
        (∑ d ∈ S_odd1, rawE K d * Nat.totient d) + (∑ d ∈ S_odd2, rawE K d * Nat.totient d) := by
      have hsub : ∑ d ∈ (Icc 1 (4 * K)).filter (fun d => d % 2 = 1),
          rawE K d * Nat.totient d =
          ∑ d ∈ (Icc 1 (2 * K)).filter (fun d => d % 2 = 1),
            rawE K d * Nat.totient d := by
        symm
        refine sum_subset ?_ ?_
        · intro d hd
          simp only [mem_filter, mem_Icc] at hd ⊢; omega
        · intro d hd hnot
          simp only [mem_filter, mem_Icc] at hd hnot
          have hgt : ¬ d ≤ 2 * K := by omega
          have hgt1 : ¬ d ≤ K := by omega
          have hd0 : d ≠ 0 := by omega
          simp [rawE, hd0, hd.2, hgt1, hgt]
      rw [hsub]
      have hunion : (Icc 1 (2 * K)).filter (fun d => d % 2 = 1) = S_odd1 ∪ S_odd2 := by
        ext x; simp only [S_odd1, S_odd2, mem_union, mem_filter, mem_Icc]
        omega
      rw [hunion, sum_union]
      rw [disjoint_left]
      intro x hx1 hx2
      simp only [S_odd1, S_odd2, mem_filter, mem_Icc] at hx1 hx2
      omega
    have heven_split :
        ∑ d ∈ (Icc 1 (4 * K)).filter (fun d => d % 2 = 0), rawE K d * Nat.totient d =
        (∑ d ∈ S_mod2, rawE K d * Nat.totient d) + (∑ d ∈ S_mod0, rawE K d * Nat.totient d) := by
      have hunion : (Icc 1 (4 * K)).filter (fun d => d % 2 = 0) = S_mod2 ∪ S_mod0 := by
        ext x; simp only [S_mod2, S_mod0, mem_union, mem_filter, mem_Icc]
        omega
      rw [hunion, sum_union]
      rw [disjoint_left]
      intro x hx1 hx2
      simp only [S_mod2, S_mod0, mem_filter, mem_Icc] at hx1 hx2
      omega
    rw [hsplit_odd, hodd_split, heven_split]; ring
  rw [hdecomp, Nat.cast_add, Nat.cast_add, Nat.cast_add]
  have hB1 := sum_rawE_odd1_le K hK
  have hB2 := sum_rawE_odd2_le K hK
  have hB3 := sum_rawE_mod2_le K hK
  have hB4 := sum_rawE_mod0_le K hK
  linarith

private lemma sum_rawE_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ K ≥ 1,
      ((∑ d ∈ Icc 1 (4 * K), rawE K d : ℕ) : ℝ) ≤
        C * (K : ℝ) ^ 2 * (Real.log (2 * (K : ℝ)) + 1) := by
  refine ⟨20, by positivity, fun K hK => ?_⟩
  have hKpos : (0 : ℝ) < (K : ℝ) := by positivity
  have hlog_nonneg : 0 ≤ Real.log (2 * (K : ℝ)) := by
    apply Real.log_nonneg
    have : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
    linarith
  have hRodd : ∀ h : ℕ, 1 ≤ h → (R_odd K h : ℝ) ≤ (K : ℝ) ^ 2 / (h : ℝ) + (K : ℝ) := by
    intro h hh
    have hhpos : (0 : ℝ) < (h : ℝ) := by positivity
    have hRnat : R_odd K h ≤ (K / h + 1) * K := by
      unfold R_odd
      calc ∑ j ∈ range K, (K - (2 * j + 1) * h)
          ≤ ∑ j ∈ range (K / h + 1), (K - (2 * j + 1) * h) := by
            by_cases hle : K ≤ K / h + 1
            · exact sum_le_sum_of_subset (range_mono hle)
            · have hsub : ∑ j ∈ range K, (K - (2 * j + 1) * h) =
                  ∑ j ∈ range (K / h + 1), (K - (2 * j + 1) * h) := by
                symm
                refine sum_subset (range_mono (by omega)) ?_
                intro j hj hnot
                simp only [mem_range] at hj hnot
                have hmod := Nat.div_add_mod K h
                have hlt : K % h < h := Nat.mod_lt K (by omega)
                have : K < (2 * j + 1) * h := by nlinarith
                omega
              exact le_of_eq hsub
        _ ≤ ∑ _j ∈ range (K / h + 1), K :=
            sum_le_sum fun _ _ => Nat.sub_le _ _
        _ = (K / h + 1) * K := by simp
    have hRcast : (R_odd K h : ℝ) ≤ (((K / h : ℕ) : ℝ) + 1) * (K : ℝ) := by
      have : ((R_odd K h : ℕ) : ℝ) ≤ (((K / h + 1) * K : ℕ) : ℝ) := by exact_mod_cast hRnat
      push_cast at this; exact this
    have hdiv : ((K / h : ℕ) : ℝ) ≤ (K : ℝ) / (h : ℝ) := by
      rw [le_div_iff₀ hhpos]
      exact_mod_cast (by linarith [Nat.mul_div_le K h] : (K / h) * h ≤ K)
    have hmul : ((K : ℝ) / (h : ℝ) + 1) * (K : ℝ) = (K : ℝ) ^ 2 / (h : ℝ) + (K : ℝ) := by ring
    nlinarith
  have hpoint : ∀ d ∈ Icc 1 (4 * K),
      (rawE K d : ℝ) ≤ 2 * (K : ℝ) ^ 2 / (d : ℝ) + 3 * (K : ℝ) := by
    intro d hd
    rw [mem_Icc] at hd
    have hd0 : d ≠ 0 := by omega
    have hdpos : (0 : ℝ) < (d : ℝ) := by positivity
    by_cases hodd : d % 2 = 1
    · by_cases hdK : d ≤ K
      · have hraw := rawE_odd_inner_eq K d hd.1 hdK hodd
        have hleR : ∑ j ∈ Ico 1 K, (K - (2 * j + 1) * d) ≤ R_odd K d := by
          unfold R_odd
          refine sum_le_sum_of_subset ?_
          intro j hj; simp only [mem_Ico, mem_range] at hj ⊢; omega
        have hnat : rawE K d ≤ 2 * K + R_odd K d := by omega
        have hcast : (rawE K d : ℝ) ≤ 2 * (K : ℝ) + (R_odd K d : ℝ) := by exact_mod_cast hnat
        have hR := hRodd d hd.1
        have hpos1 : (0 : ℝ) ≤ (K : ℝ) ^ 2 / (d : ℝ) := by positivity
        have h2eq : 2 * (K : ℝ) ^ 2 / (d : ℝ) = 2 * ((K : ℝ) ^ 2 / (d : ℝ)) := by ring
        linarith
      · by_cases hd2K : d ≤ 2 * K
        · have hraw : rawE K d ≤ 2 * K := by
            unfold rawE; simp only [hd0, ↓reduceIte, hodd, hdK, hd2K]; omega
          have hcast : (rawE K d : ℝ) ≤ 2 * (K : ℝ) := by exact_mod_cast hraw
          have : (0 : ℝ) ≤ 2 * (K : ℝ) ^ 2 / (d : ℝ) := by positivity
          linarith
        · have hraw : rawE K d = 0 := by
            unfold rawE; simp only [hd0, ↓reduceIte, hodd, hdK, hd2K]
          rw [hraw]; simp only [Nat.cast_zero]; positivity
    · have hd2pos : 1 ≤ d / 2 := by omega
      have hd_eq : (d : ℝ) = 2 * ((d / 2 : ℕ) : ℝ) := by
        have : d = 2 * (d / 2) := by omega
        exact_mod_cast this
      have hR := hRodd (d / 2) hd2pos
      have hdiv2 : (K : ℝ) ^ 2 / ((d / 2 : ℕ) : ℝ) = 2 * (K : ℝ) ^ 2 / (d : ℝ) := by
        rw [hd_eq]; field_simp
      by_cases hm4 : d % 4 = 2
      · have hraw : rawE K d = R_odd K (d / 2) := by
          unfold rawE; simp only [hd0, ↓reduceIte, hodd, hm4]
        rw [hraw]; linarith
      · have hraw : rawE K d ≤ R_odd K (d / 2) + K := by
          unfold rawE; simp only [hd0, ↓reduceIte, hodd, hm4]; omega
        have hcast : (rawE K d : ℝ) ≤ (R_odd K (d / 2) : ℝ) + (K : ℝ) := by exact_mod_cast hraw
        linarith
  have hsum : ((∑ d ∈ Icc 1 (4 * K), rawE K d : ℕ) : ℝ) ≤
      2 * (K : ℝ) ^ 2 * (∑ d ∈ Icc 1 (4 * K), (1 : ℝ) / (d : ℝ)) +
        12 * (K : ℝ) ^ 2 := by
    push_cast
    calc ∑ d ∈ Icc 1 (4 * K), (rawE K d : ℝ)
        ≤ ∑ d ∈ Icc 1 (4 * K), (2 * (K : ℝ) ^ 2 * (1 / (d : ℝ)) + 3 * (K : ℝ)) := by
          refine sum_le_sum fun d hd => ?_
          have h := hpoint d hd
          have : 2 * (K : ℝ) ^ 2 / (d : ℝ) = 2 * (K : ℝ) ^ 2 * (1 / (d : ℝ)) := by ring
          linarith
      _ = 2 * (K : ℝ) ^ 2 * (∑ d ∈ Icc 1 (4 * K), (1 : ℝ) / (d : ℝ)) +
            ((Icc 1 (4 * K)).card : ℝ) * (3 * (K : ℝ)) := by
          rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
      _ = 2 * (K : ℝ) ^ 2 * (∑ d ∈ Icc 1 (4 * K), (1 : ℝ) / (d : ℝ)) +
            12 * (K : ℝ) ^ 2 := by
          rw [Nat.card_Icc]; push_cast; ring
  have hharm := sum_inv_Icc_le (4 * K) (by omega)
  have hlog4 : Real.log ((4 * K : ℕ) : ℝ) ≤ Real.log (2 * (K : ℝ)) + 1 := by
    have hmul : ((4 * K : ℕ) : ℝ) = 2 * (2 * (K : ℝ)) := by push_cast; ring
    rw [hmul, Real.log_mul (by norm_num) (by positivity)]
    have hlog2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    linarith
  nlinarith

/-- Conservative cyclotomic clearing multiplier `rawCK K ∈ ℤ[t]`. -/
noncomputable def rawCK (K : ℕ) : Polynomial ℤ :=
  ∏ d ∈ Icc 1 (4 * K), (Polynomial.cyclotomic d ℤ) ^ (rawE K d)

private lemma moebius_cases (n : ℕ) :
    ArithmeticFunction.moebius n = 0 ∨ ArithmeticFunction.moebius n = 1 ∨
      ArithmeticFunction.moebius n = -1 := by
  by_cases hs : Squarefree n
  · rw [ArithmeticFunction.moebius_apply_of_squarefree hs]
    rcases Nat.even_or_odd (ArithmeticFunction.cardFactors n) with he | ho
    · right; left; exact he.neg_one_pow
    · right; right; exact ho.neg_one_pow
  · left; exact ArithmeticFunction.moebius_eq_zero_of_not_squarefree hs

private lemma eval_cyclotomic_div_pow_moebius_real (z : ℝ) (hz : 1 < z) (n : ℕ) (hn : 1 ≤ n) :
    (Polynomial.cyclotomic n ℝ).eval z / z ^ (Nat.totient n) =
      ∏ i ∈ n.divisorsAntidiagonal, (1 - z⁻¹ ^ i.snd) ^ (ArithmeticFunction.moebius i.fst : ℤ) := by
  have hzpos : 0 < z := by linarith
  have hne : ∀ m : ℕ, 0 < m → (1 - z⁻¹ ^ m) ≠ 0 := by
    intro m hm
    have hlt : z⁻¹ ^ m < 1 := by
      have hzinv : z⁻¹ < 1 := inv_lt_one_of_one_lt₀ hz
      exact pow_lt_one₀ (by positivity) hzinv (Nat.ne_of_gt hm)
    linarith
  have hcyc_ne : ∀ d : ℕ, 0 < d → (Polynomial.cyclotomic d ℝ).eval z / z ^ (Nat.totient d) ≠ 0 := by
    intro d hd
    have hprod : ∏ k ∈ d.divisors, (Polynomial.cyclotomic k ℝ).eval z = z ^ d - 1 := by
      have h := congr_arg (Polynomial.eval z) (prod_cyclotomic_eq_X_pow_sub_one hd ℝ)
      simpa [eval_prod] using h
    have hzd : z ^ d - 1 ≠ 0 := by
      have : 1 < z ^ d := one_lt_pow₀ hz (Nat.ne_of_gt hd)
      linarith
    have hmem : d ∈ d.divisors := Nat.mem_divisors.mpr ⟨dvd_refl d, Nat.ne_of_gt hd⟩
    have heval_ne : (Polynomial.cyclotomic d ℝ).eval z ≠ 0 := by
      intro hzero
      rw [prod_eq_zero hmem hzero] at hprod
      exact hzd hprod.symm
    exact div_ne_zero heval_ne (pow_ne_zero _ (ne_of_gt hzpos))
  have hprod_eq : ∀ m : ℕ, 0 < m →
      (∏ d ∈ m.divisors, ((Polynomial.cyclotomic d ℝ).eval z / z ^ (Nat.totient d))) =
        1 - z⁻¹ ^ m := by
    intro m hm
    rw [prod_div_distrib]
    have hpow : ∏ d ∈ m.divisors, z ^ (Nat.totient d) = z ^ m := by
      rw [prod_pow_eq_pow_sum, Nat.sum_totient m]
    have h1 : ∏ d ∈ m.divisors, (Polynomial.cyclotomic d ℝ).eval z = z ^ m - 1 := by
      have h := congr_arg (Polynomial.eval z) (prod_cyclotomic_eq_X_pow_sub_one hm ℝ)
      simpa [eval_prod] using h
    rw [h1, hpow, sub_div, div_self (pow_ne_zero _ (ne_of_gt hzpos)), one_div, inv_pow]
  exact ((ArithmeticFunction.prod_eq_iff_prod_pow_moebius_eq_of_nonzero
    (f := fun d => (Polynomial.cyclotomic d ℝ).eval z / z ^ (Nat.totient d))
    (g := fun m => 1 - z⁻¹ ^ m) hcyc_ne hne).mp hprod_eq n (by omega)).symm

private lemma eval_cyclotomic_div_pow_moebius_complex (z : ℂ) (hz : 1 < ‖z‖) (n : ℕ) (hn : 1 ≤ n) :
    (Polynomial.cyclotomic n ℂ).eval z / z ^ (Nat.totient n) =
      ∏ i ∈ n.divisorsAntidiagonal, (1 - z⁻¹ ^ i.snd) ^ (ArithmeticFunction.moebius i.fst : ℤ) := by
  have hz0 : z ≠ 0 := by
    intro h; rw [h, norm_zero] at hz; linarith
  have hne : ∀ m : ℕ, 0 < m → (1 - z⁻¹ ^ m) ≠ 0 := by
    intro m hm hzero
    have h1 : z⁻¹ ^ m = 1 := by linear_combination -hzero
    have hnorm := congr_arg norm h1
    rw [norm_pow, norm_inv, norm_one] at hnorm
    have hlt : ‖z‖⁻¹ ^ m < 1 :=
      pow_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ hz) (Nat.ne_of_gt hm)
    linarith
  have hcyc_ne : ∀ d : ℕ, 0 < d → (Polynomial.cyclotomic d ℂ).eval z / z ^ (Nat.totient d) ≠ 0 := by
    intro d hd
    have hprod : ∏ k ∈ d.divisors, (Polynomial.cyclotomic k ℂ).eval z = z ^ d - 1 := by
      have h := congr_arg (Polynomial.eval z) (prod_cyclotomic_eq_X_pow_sub_one hd ℂ)
      simpa [eval_prod] using h
    have hzd : z ^ d - 1 ≠ 0 := by
      intro hzero
      have h1 : z ^ d = 1 := by linear_combination hzero
      have hnorm := congr_arg norm h1
      rw [norm_pow, norm_one] at hnorm
      have hgt : 1 < ‖z‖ ^ d := one_lt_pow₀ hz (Nat.ne_of_gt hd)
      linarith
    have hmem : d ∈ d.divisors := Nat.mem_divisors.mpr ⟨dvd_refl d, Nat.ne_of_gt hd⟩
    have heval_ne : (Polynomial.cyclotomic d ℂ).eval z ≠ 0 := by
      intro hzero
      rw [prod_eq_zero hmem hzero] at hprod
      exact hzd hprod.symm
    exact div_ne_zero heval_ne (pow_ne_zero _ hz0)
  have hprod_eq : ∀ m : ℕ, 0 < m →
      (∏ d ∈ m.divisors, ((Polynomial.cyclotomic d ℂ).eval z / z ^ (Nat.totient d))) =
        1 - z⁻¹ ^ m := by
    intro m hm
    rw [prod_div_distrib]
    have hpow : ∏ d ∈ m.divisors, z ^ (Nat.totient d) = z ^ m := by
      rw [prod_pow_eq_pow_sum, Nat.sum_totient m]
    have h1 : ∏ d ∈ m.divisors, (Polynomial.cyclotomic d ℂ).eval z = z ^ m - 1 := by
      have h := congr_arg (Polynomial.eval z) (prod_cyclotomic_eq_X_pow_sub_one hm ℂ)
      simpa [eval_prod] using h
    rw [h1, hpow, sub_div, div_self (pow_ne_zero _ hz0), one_div, inv_pow]
  exact ((ArithmeticFunction.prod_eq_iff_prod_pow_moebius_eq_of_nonzero
    (f := fun d => (Polynomial.cyclotomic d ℂ).eval z / z ^ (Nat.totient d))
    (g := fun m => 1 - z⁻¹ ^ m) hcyc_ne hne).mp hprod_eq n (by omega)).symm

private lemma abs_eval_cyclotomic_b0_le (n : ℕ) (hn : 1 ≤ n) :
    |(Polynomial.cyclotomic n ℤ).eval₂ (Int.castRingHom ℝ) b0| ≤
      Real.exp 2 * b0 ^ (Nat.totient n) := by
  have hb0pos : 0 < b0 := b0_pos
  have heq : (Polynomial.cyclotomic n ℤ).eval₂ (Int.castRingHom ℝ) b0 =
      (Polynomial.cyclotomic n ℝ).eval b0 := by
    rw [← eval_map, map_cyclotomic_int]
  rw [heq]
  have hmob := eval_cyclotomic_div_pow_moebius_real b0 b0_gt_one n hn
  have hbpow : 0 < b0 ^ (Nat.totient n) := pow_pos b0_pos _
  rw [← div_le_iff₀ hbpow, ← abs_of_pos hbpow, ← abs_div, hmob, abs_prod]
  have hfactor : ∀ i ∈ n.divisorsAntidiagonal,
      |(1 - b0⁻¹ ^ i.snd) ^ (ArithmeticFunction.moebius i.fst : ℤ)| ≤
        Real.exp (2 * ((1 : ℝ) / 2) ^ i.snd) := by
    intro i hi
    have hisnd : 1 ≤ i.snd := by
      have hmul := (Nat.mem_divisorsAntidiagonal.mp hi).1
      rcases Nat.eq_zero_or_pos i.snd with h0 | hpos
      · rw [h0, mul_zero] at hmul; omega
      · exact hpos
    have hb_inv_le : b0⁻¹ ≤ (1 : ℝ) / 2 := by
      rw [inv_le_comm₀ b0_pos (by norm_num)]
      linarith [b0_gt_two]
    have hpow_le : b0⁻¹ ^ i.snd ≤ ((1 : ℝ) / 2) ^ i.snd :=
      pow_le_pow_left₀ (by positivity) hb_inv_le _
    have hpow_half : ((1 : ℝ) / 2) ^ i.snd ≤ (1 : ℝ) / 2 := by
      calc ((1 : ℝ) / 2) ^ i.snd ≤ ((1 : ℝ) / 2) ^ 1 :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) hisnd
        _ = 1 / 2 := pow_one _
    have hpos1 : (1 : ℝ) / 2 ≤ 1 - b0⁻¹ ^ i.snd := by linarith
    have hle1 : 1 - b0⁻¹ ^ i.snd ≤ 1 := by
      have : 0 ≤ b0⁻¹ ^ i.snd := by positivity
      linarith
    rcases moebius_cases i.fst with h0 | h1 | hm1
    · rw [h0, zpow_zero, abs_one]
      exact Real.one_le_exp (by positivity)
    · rw [h1, zpow_one, abs_of_nonneg (by linarith)]
      exact le_trans hle1 (Real.one_le_exp (by positivity))
    · rw [hm1, zpow_neg_one, abs_inv, abs_of_nonneg (by linarith)]
      have hinv_le : (1 - b0⁻¹ ^ i.snd)⁻¹ ≤ 1 + 2 * ((1 : ℝ) / 2) ^ i.snd := by
        rw [inv_le_comm₀ (by linarith) (by positivity)]
        rw [inv_le_iff_one_le_mul₀ (by positivity)]
        nlinarith
      exact le_trans hinv_le (by linarith [Real.add_one_le_exp (2 * ((1 : ℝ) / 2) ^ i.snd)])
  calc ∏ i ∈ n.divisorsAntidiagonal,
        |(1 - b0⁻¹ ^ i.snd) ^ (ArithmeticFunction.moebius i.fst : ℤ)|
      ≤ ∏ i ∈ n.divisorsAntidiagonal, Real.exp (2 * ((1 : ℝ) / 2) ^ i.snd) :=
        prod_le_prod (fun _ _ => abs_nonneg _) hfactor
    _ = Real.exp (∑ i ∈ n.divisorsAntidiagonal, 2 * ((1 : ℝ) / 2) ^ i.snd) := by
        rw [Real.exp_sum]
    _ ≤ Real.exp 2 := by
        apply Real.exp_le_exp.mpr
        rw [← mul_sum]
        have hsum_eq : ∑ i ∈ n.divisorsAntidiagonal, ((1 : ℝ) / 2) ^ i.snd =
            ∑ k ∈ n.divisors, ((1 : ℝ) / 2) ^ k := by
          refine sum_bij (fun i _ => i.snd) ?_ ?_ ?_ ?_
          · intro i hi
            rcases Nat.mem_divisorsAntidiagonal.mp hi with ⟨hmul, hn0⟩
            exact Nat.mem_divisors.mpr ⟨⟨i.fst, by linarith⟩, hn0⟩
          · intro a ha b hb hab
            rcases Nat.mem_divisorsAntidiagonal.mp ha with ⟨ha1, hn0⟩
            rcases Nat.mem_divisorsAntidiagonal.mp hb with ⟨hb1, _⟩
            have hsnd_ne : a.snd ≠ 0 := by intro h0; rw [h0, mul_zero] at ha1; exact hn0 ha1.symm
            have hfst : a.fst = b.fst := Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hsnd_ne)
              (by rw [ha1, ← hb1, hab])
            exact Prod.ext hfst hab
          · intro k hk
            rcases Nat.mem_divisors.mp hk with ⟨⟨m, hm⟩, hn0⟩
            exact ⟨(m, k), Nat.mem_divisorsAntidiagonal.mpr ⟨by linarith, hn0⟩, rfl⟩
          · intro _ _; rfl
        rw [hsum_eq]
        have hsub : ∑ k ∈ n.divisors, ((1 : ℝ) / 2) ^ k ≤
            ∑ k ∈ Icc 1 n, ((1 : ℝ) / 2) ^ k := by
          refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
          intro k hk
          rcases Nat.mem_divisors.mp hk with ⟨hdvd, hn0⟩
          rw [mem_Icc]
          exact ⟨Nat.pos_of_dvd_of_pos hdvd (Nat.pos_of_ne_zero hn0),
            Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hdvd⟩
        have hgeom : ∑ k ∈ Icc 1 n, ((1 : ℝ) / 2) ^ k ≤ 1 := by
          have hshift : ∑ k ∈ Icc 1 n, ((1 : ℝ) / 2) ^ k =
              ((1 : ℝ) / 2) * ∑ j ∈ range n, ((1 : ℝ) / 2) ^ j := by
            rw [mul_sum]
            refine sum_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
            · intro k hk; rw [mem_Icc] at hk; rw [mem_range]; omega
            · intro a ha b hb hab; rw [mem_Icc] at ha hb; omega
            · intro j hj; rw [mem_range] at hj
              exact ⟨j + 1, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
            · intro k hk; rw [mem_Icc] at hk
              have hk1 : k = (k - 1) + 1 := by omega
              conv_lhs => rw [hk1, pow_succ']
          rw [hshift, geom_sum_eq (by norm_num : (1 : ℝ) / 2 ≠ 1)]
          have : (0 : ℝ) ≤ ((1 : ℝ) / 2) ^ n := by positivity
          have hsimp : (1 : ℝ) / 2 * ((((1 : ℝ) / 2) ^ n - 1) / ((1 : ℝ) / 2 - 1)) =
              1 - ((1 : ℝ) / 2) ^ n := by ring
          linarith
        linarith

private lemma divisors_card_le_two_sqrt (n : ℕ) (hn : 1 ≤ n) :
    n.divisors.card ≤ 2 * (Nat.sqrt n + 1) := by
  let S1 := n.divisors.filter (fun a => a ≤ Nat.sqrt n)
  let S2 := n.divisors.filter (fun a => ¬ a ≤ Nat.sqrt n)
  have hcard : n.divisors.card = S1.card + S2.card := by
    have hunion : n.divisors = S1 ∪ S2 := by
      ext a; simp only [S1, S2, mem_union, mem_filter]; tauto
    rw [hunion, card_union_of_disjoint]
    rw [disjoint_left]
    intro a ha1 ha2; simp only [S1, S2, mem_filter] at ha1 ha2; exact ha2.2 ha1.2
  have hS1 : S1.card ≤ Nat.sqrt n + 1 := by
    calc S1.card ≤ (range (Nat.sqrt n + 1)).card := by
          refine card_le_card fun a ha => ?_
          simp only [S1, mem_filter, mem_range] at ha ⊢; omega
      _ = Nat.sqrt n + 1 := card_range _
  have hS2 : S2.card ≤ Nat.sqrt n + 1 := by
    have hinj : Set.InjOn (fun a => n / a) (S2 : Set ℕ) := by
      intro a ha b hb hab
      dsimp only at hab
      simp only [Finset.mem_coe, S2, mem_filter, Nat.mem_divisors] at ha hb
      have ha_mul : a * (n / a) = n := Nat.mul_div_cancel' ha.1.1
      have hb_mul : b * (n / b) = n := Nat.mul_div_cancel' hb.1.1
      have hdiv_pos : 0 < n / a := by
        rcases Nat.eq_zero_or_pos (n / a) with h0 | hpos
        · rw [h0, mul_zero] at ha_mul; omega
        · exact hpos
      exact Nat.eq_of_mul_eq_mul_right hdiv_pos (by rw [ha_mul, hab, hb_mul])
    calc S2.card = (S2.image (fun a => n / a)).card := (card_image_of_injOn hinj).symm
      _ ≤ (range (Nat.sqrt n + 1)).card := by
          refine card_le_card fun q hq => ?_
          rcases mem_image.mp hq with ⟨a, ha, rfl⟩
          simp only [S2, mem_filter, Nat.mem_divisors] at ha
          rw [mem_range]
          have hlt := Nat.lt_succ_sqrt n
          have ha_mul : a * (n / a) = n := Nat.mul_div_cancel' ha.1.1
          have ha_ge : Nat.sqrt n + 1 ≤ a := by omega
          nlinarith
      _ = Nat.sqrt n + 1 := card_range _
  omega

private lemma norm_eval_cyclotomic_circle_le (K n : ℕ) (hK : 1 ≤ K) (hn1 : 1 ≤ n)
    (hn2 : n ≤ 4 * K) (z : ℂ) (hz : ‖z‖ = 1 + 1 / (K : ℝ)) :
    ‖(Polynomial.cyclotomic n ℤ).eval₂ (Int.castRingHom ℂ) z‖ ≤
      ‖z‖ ^ (Nat.totient n) * (2 * ((K : ℝ) + 1)) ^ (2 * (Nat.sqrt (4 * K) + 1)) := by
  have heq : (Polynomial.cyclotomic n ℤ).eval₂ (Int.castRingHom ℂ) z =
      (Polynomial.cyclotomic n ℂ).eval z := by
    rw [← eval_map, map_cyclotomic_int]
  rw [heq]
  have hKpos : (0 : ℝ) < (K : ℝ) := by positivity
  have hz_gt : 1 < ‖z‖ := by rw [hz]; linarith [div_pos (zero_lt_one' ℝ) hKpos]
  have hmob := eval_cyclotomic_div_pow_moebius_complex z hz_gt n hn1
  have hzpow : 0 < ‖z‖ ^ (Nat.totient n) := pow_pos (by linarith) _
  rw [← div_le_iff₀' hzpow, ← norm_pow, ← norm_div, hmob, norm_prod]
  have hfactor : ∀ i ∈ n.divisorsAntidiagonal,
      ‖(1 - z⁻¹ ^ i.snd) ^ (ArithmeticFunction.moebius i.fst : ℤ)‖ ≤ 2 * ((K : ℝ) + 1) := by
    intro i hi
    have hisnd : 1 ≤ i.snd := by
      have hmul := (Nat.mem_divisorsAntidiagonal.mp hi).1
      rcases Nat.eq_zero_or_pos i.snd with h0 | hpos
      · rw [h0, mul_zero] at hmul; omega
      · exact hpos
    have hinv_norm : ‖z⁻¹‖ = (K : ℝ) / ((K : ℝ) + 1) := by
      rw [norm_inv, hz]; field_simp
    have hpow_le : ‖z⁻¹ ^ i.snd‖ ≤ (K : ℝ) / ((K : ℝ) + 1) := by
      rw [norm_pow, hinv_norm]
      calc ((K : ℝ) / ((K : ℝ) + 1)) ^ i.snd ≤ ((K : ℝ) / ((K : ℝ) + 1)) ^ 1 := by
            apply pow_le_pow_of_le_one (by positivity)
            · rw [div_le_one (by positivity)]; linarith
            · exact hisnd
        _ = (K : ℝ) / ((K : ℝ) + 1) := pow_one _
    have hnorm_up : ‖1 - z⁻¹ ^ i.snd‖ ≤ 2 := by
      calc ‖1 - z⁻¹ ^ i.snd‖ ≤ ‖(1 : ℂ)‖ + ‖z⁻¹ ^ i.snd‖ := norm_sub_le _ _
        _ ≤ 1 + (K : ℝ) / ((K : ℝ) + 1) := by rw [norm_one]; linarith
        _ ≤ 2 := by
            have : (K : ℝ) / ((K : ℝ) + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
            linarith
    have hnorm_lo : 1 / ((K : ℝ) + 1) ≤ ‖1 - z⁻¹ ^ i.snd‖ := by
      have htri := norm_sub_norm_le (1 : ℂ) (z⁻¹ ^ i.snd)
      rw [norm_one] at htri
      have heq1 : 1 - (K : ℝ) / ((K : ℝ) + 1) = 1 / ((K : ℝ) + 1) := by field_simp; ring
      linarith
    rcases moebius_cases i.fst with h0 | h1 | hm1
    · rw [h0, zpow_zero, norm_one]; linarith
    · rw [h1, zpow_one]; linarith
    · rw [hm1, zpow_neg_one, norm_inv]
      have hinv_le : ‖1 - z⁻¹ ^ i.snd‖⁻¹ ≤ (K : ℝ) + 1 := by
        rw [inv_le_comm₀ (by linarith [div_pos (zero_lt_one' ℝ) (by positivity : (0 : ℝ) < (K : ℝ) + 1)])
          (by positivity)]
        simpa [one_div] using hnorm_lo
      linarith
  have hcard : n.divisorsAntidiagonal.card ≤ 2 * (Nat.sqrt (4 * K) + 1) := by
    have hbij : n.divisorsAntidiagonal.card = n.divisors.card := by
      refine card_bij (fun i _ => i.snd) ?_ ?_ ?_
      · intro i hi
        rcases Nat.mem_divisorsAntidiagonal.mp hi with ⟨hmul, hn0⟩
        exact Nat.mem_divisors.mpr ⟨⟨i.fst, by linarith⟩, hn0⟩
      · intro a ha b hb hab
        rcases Nat.mem_divisorsAntidiagonal.mp ha with ⟨ha1, hn0⟩
        rcases Nat.mem_divisorsAntidiagonal.mp hb with ⟨hb1, _⟩
        have hsnd_ne : a.snd ≠ 0 := by intro h0; rw [h0, mul_zero] at ha1; exact hn0 ha1.symm
        have hfst : a.fst = b.fst := Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hsnd_ne)
          (by rw [ha1, ← hb1, hab])
        exact Prod.ext hfst hab
      · intro k hk
        rcases Nat.mem_divisors.mp hk with ⟨⟨m, hm⟩, hn0⟩
        exact ⟨(m, k), Nat.mem_divisorsAntidiagonal.mpr ⟨by linarith, hn0⟩, rfl⟩
    rw [hbij]
    have h1 := divisors_card_le_two_sqrt n hn1
    have h2 := Nat.sqrt_le_sqrt hn2
    omega
  calc ∏ i ∈ n.divisorsAntidiagonal,
        ‖(1 - z⁻¹ ^ i.snd) ^ (ArithmeticFunction.moebius i.fst : ℤ)‖
      ≤ ∏ _i ∈ n.divisorsAntidiagonal, (2 * ((K : ℝ) + 1)) :=
        prod_le_prod (fun _ _ => norm_nonneg _) hfactor
    _ = (2 * ((K : ℝ) + 1)) ^ n.divisorsAntidiagonal.card := by
        rw [prod_const]
    _ ≤ (2 * ((K : ℝ) + 1)) ^ (2 * (Nat.sqrt (4 * K) + 1)) := by
        apply pow_le_pow_right₀ (by linarith) hcard

private lemma abs_eval_rawCK_b0_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ K : ℕ, 1 ≤ K →
      |(rawCK K).eval₂ (Int.castRingHom ℝ) b0| ≤
        Real.exp (((115488 : ℝ) / 99225) * Real.log b0 * (K : ℝ) ^ 3 +
          C * (K : ℝ) ^ 2 * (Real.log (2 * (K : ℝ)) + 1)) := by
  rcases sum_rawE_totient_le with ⟨C1, hC1, htot⟩
  rcases sum_rawE_le with ⟨C2, hC2, hraw⟩
  have hlogb : 0 < Real.log b0 := Real.log_pos b0_gt_one
  refine ⟨C1 * Real.log b0 + 2 * C2, by positivity, fun K hK => ?_⟩
  have heval : |(rawCK K).eval₂ (Int.castRingHom ℝ) b0| =
      ∏ d ∈ Icc 1 (4 * K),
        |(Polynomial.cyclotomic d ℤ).eval₂ (Int.castRingHom ℝ) b0| ^ (rawE K d) := by
    unfold rawCK
    change |Polynomial.eval₂RingHom (Int.castRingHom ℝ) b0
      (∏ d ∈ Icc 1 (4 * K), Polynomial.cyclotomic d ℤ ^ rawE K d)| = _
    rw [map_prod, abs_prod]
    refine prod_congr rfl fun d _ => ?_
    rw [map_pow, abs_pow]; rfl
  rw [heval]
  calc ∏ d ∈ Icc 1 (4 * K),
        |(Polynomial.cyclotomic d ℤ).eval₂ (Int.castRingHom ℝ) b0| ^ (rawE K d)
      ≤ ∏ d ∈ Icc 1 (4 * K), (Real.exp 2 * b0 ^ (Nat.totient d)) ^ (rawE K d) := by
        refine prod_le_prod (fun _ _ => pow_nonneg (abs_nonneg _) _) fun d hd => ?_
        have hd1 : 1 ≤ d := (mem_Icc.mp hd).1
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_eval_cyclotomic_b0_le d hd1) _
    _ = Real.exp (2 * ((∑ d ∈ Icc 1 (4 * K), rawE K d : ℕ) : ℝ) +
          Real.log b0 * ((∑ d ∈ Icc 1 (4 * K), rawE K d * Nat.totient d : ℕ) : ℝ)) := by
        have hterm : ∀ d ∈ Icc 1 (4 * K),
            (Real.exp 2 * b0 ^ (Nat.totient d)) ^ (rawE K d) =
              Real.exp (2 * (rawE K d : ℝ) + Real.log b0 * ((rawE K d * Nat.totient d : ℕ) : ℝ)) := by
          intro d _
          rw [mul_pow, ← Real.exp_nat_mul, ← pow_mul, mul_comm (Nat.totient d)]
          rw [Real.exp_add, ← Real.rpow_natCast b0, Real.rpow_def_of_pos b0_pos]
          ring_nf
        rw [prod_congr rfl hterm, ← Real.exp_sum, sum_add_distrib,
          ← mul_sum, ← mul_sum]
        push_cast; rfl
    _ ≤ Real.exp (((115488 : ℝ) / 99225) * Real.log b0 * (K : ℝ) ^ 3 +
          (C1 * Real.log b0 + 2 * C2) * (K : ℝ) ^ 2 * (Real.log (2 * (K : ℝ)) + 1)) := by
        apply Real.exp_le_exp.mpr
        have h1 := htot K hK
        have h2 := hraw K hK
        nlinarith

private lemma norm_eval_rawCK_circle_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ K : ℕ, 1 ≤ K → ∀ z : ℂ, ‖z‖ = 1 + 1 / (K : ℝ) →
      ‖(rawCK K).eval₂ (Int.castRingHom ℂ) z‖ ≤
        Real.exp (C * (K : ℝ) ^ 2 * sqrt (K : ℝ) * (Real.log (2 * (K : ℝ)) + 1) ^ 2) := by
  rcases sum_rawE_totient_le with ⟨C1, hC1, htot⟩
  rcases sum_rawE_le with ⟨C2, hC2, hraw⟩
  refine ⟨2 + C1 + 12 * C2, by positivity, fun K hK z hz => ?_⟩
  have hKpos : (0 : ℝ) < (K : ℝ) := by positivity
  have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hlog_nonneg : 0 ≤ Real.log (2 * (K : ℝ)) := Real.log_nonneg (by linarith)
  have hsqrt_ge : (1 : ℝ) ≤ sqrt (K : ℝ) := by
    rw [Real.one_le_sqrt]; exact hK1
  have heval : ‖(rawCK K).eval₂ (Int.castRingHom ℂ) z‖ =
      ∏ d ∈ Icc 1 (4 * K),
        ‖(Polynomial.cyclotomic d ℤ).eval₂ (Int.castRingHom ℂ) z‖ ^ (rawE K d) := by
    unfold rawCK
    change ‖Polynomial.eval₂RingHom (Int.castRingHom ℂ) z
      (∏ d ∈ Icc 1 (4 * K), Polynomial.cyclotomic d ℤ ^ rawE K d)‖ = _
    rw [map_prod, norm_prod]
    refine prod_congr rfl fun d _ => ?_
    rw [map_pow, norm_pow]; rfl
  rw [heval]
  have hbase_pos : (0 : ℝ) < 2 * ((K : ℝ) + 1) := by positivity
  have hzpos : (0 : ℝ) < ‖z‖ := by rw [hz]; positivity
  calc ∏ d ∈ Icc 1 (4 * K),
        ‖(Polynomial.cyclotomic d ℤ).eval₂ (Int.castRingHom ℂ) z‖ ^ (rawE K d)
      ≤ ∏ d ∈ Icc 1 (4 * K),
          (‖z‖ ^ (Nat.totient d) *
            (2 * ((K : ℝ) + 1)) ^ (2 * (Nat.sqrt (4 * K) + 1))) ^ (rawE K d) := by
        refine prod_le_prod (fun _ _ => pow_nonneg (norm_nonneg _) _) fun d hd => ?_
        rcases mem_Icc.mp hd with ⟨hd1, hd2⟩
        exact pow_le_pow_left₀ (norm_nonneg _)
          (norm_eval_cyclotomic_circle_le K d hK hd1 hd2 z hz) _
    _ = Real.exp (Real.log ‖z‖ * ((∑ d ∈ Icc 1 (4 * K), rawE K d * Nat.totient d : ℕ) : ℝ) +
          ((2 * (Nat.sqrt (4 * K) + 1) : ℕ) : ℝ) * Real.log (2 * ((K : ℝ) + 1)) *
            ((∑ d ∈ Icc 1 (4 * K), rawE K d : ℕ) : ℝ)) := by
        have hterm : ∀ d ∈ Icc 1 (4 * K),
            (‖z‖ ^ (Nat.totient d) *
              (2 * ((K : ℝ) + 1)) ^ (2 * (Nat.sqrt (4 * K) + 1))) ^ (rawE K d) =
            Real.exp (Real.log ‖z‖ * ((rawE K d * Nat.totient d : ℕ) : ℝ) +
              ((2 * (Nat.sqrt (4 * K) + 1) : ℕ) : ℝ) * Real.log (2 * ((K : ℝ) + 1)) *
                (rawE K d : ℝ)) := by
          intro d _
          rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm (Nat.totient d), Real.exp_add]
          rw [← Real.rpow_natCast ‖z‖, Real.rpow_def_of_pos hzpos]
          rw [← Real.rpow_natCast (2 * ((K : ℝ) + 1)), Real.rpow_def_of_pos hbase_pos]
          push_cast; ring_nf
        rw [prod_congr rfl hterm, ← Real.exp_sum, sum_add_distrib,
          ← mul_sum, ← mul_sum]
        push_cast; rfl
    _ ≤ Real.exp ((2 + C1 + 12 * C2) * (K : ℝ) ^ 2 * sqrt (K : ℝ) *
          (Real.log (2 * (K : ℝ)) + 1) ^ 2) := by
        apply Real.exp_le_exp.mpr
        have hlogz : Real.log ‖z‖ ≤ 1 / (K : ℝ) := by
          rw [hz]
          have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + 1 / (K : ℝ))
          linarith
        have htot1 := htot K hK
        have hraw1 := hraw K hK
        have hpart1 : Real.log ‖z‖ *
            ((∑ d ∈ Icc 1 (4 * K), rawE K d * Nat.totient d : ℕ) : ℝ) ≤
            (2 + C1) * (K : ℝ) ^ 2 * (Real.log (2 * (K : ℝ)) + 1) := by
          have hstep : Real.log ‖z‖ *
              ((∑ d ∈ Icc 1 (4 * K), rawE K d * Nat.totient d : ℕ) : ℝ) ≤
              (1 / (K : ℝ)) * ((115488 : ℝ) / 99225 * (K : ℝ) ^ 3 +
                C1 * (K : ℝ) ^ 2 * (Real.log (2 * (K : ℝ)) + 1)) := by
            have hnn : 0 ≤ ((∑ d ∈ Icc 1 (4 * K), rawE K d * Nat.totient d : ℕ) : ℝ) :=
              Nat.cast_nonneg _
            calc Real.log ‖z‖ * _ ≤ (1 / (K : ℝ)) * _ := mul_le_mul_of_nonneg_right hlogz hnn
              _ ≤ _ := mul_le_mul_of_nonneg_left htot1 (by positivity)
          have hsimp : (1 / (K : ℝ)) * ((115488 : ℝ) / 99225 * (K : ℝ) ^ 3 +
                C1 * (K : ℝ) ^ 2 * (Real.log (2 * (K : ℝ)) + 1)) =
              (115488 : ℝ) / 99225 * (K : ℝ) ^ 2 +
                C1 * (K : ℝ) * (Real.log (2 * (K : ℝ)) + 1) := by field_simp
          have hK_le_K2 : (K : ℝ) ≤ (K : ℝ) ^ 2 := by nlinarith
          have hC1_term : C1 * (K : ℝ) * (Real.log (2 * (K : ℝ)) + 1) ≤
              C1 * (K : ℝ) ^ 2 * (Real.log (2 * (K : ℝ)) + 1) := by
            have h1 : C1 * (K : ℝ) ≤ C1 * (K : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hK_le_K2 hC1
            exact mul_le_mul_of_nonneg_right h1 (by linarith)
          have h2_term : (115488 : ℝ) / 99225 * (K : ℝ) ^ 2 ≤
              2 * (K : ℝ) ^ 2 * (Real.log (2 * (K : ℝ)) + 1) := by
            nlinarith
          linarith
        have hsqrt4 : ((2 * (Nat.sqrt (4 * K) + 1) : ℕ) : ℝ) ≤ 6 * sqrt (K : ℝ) := by
          have hsq : ((Nat.sqrt (4 * K) : ℕ) : ℝ) ≤ 2 * sqrt (K : ℝ) := by
            have h1 : (Nat.sqrt (4 * K)) ^ 2 ≤ 4 * K := by
              rw [sq]; exact Nat.sqrt_le (4 * K)
            have h2 : (((Nat.sqrt (4 * K) : ℕ) : ℝ)) ^ 2 ≤ (2 * sqrt (K : ℝ)) ^ 2 := by
              rw [mul_pow, Real.sq_sqrt (by positivity)]
              have : ((Nat.sqrt (4 * K) ^ 2 : ℕ) : ℝ) ≤ ((4 * K : ℕ) : ℝ) := by exact_mod_cast h1
              push_cast at this; linarith
            have hnn1 : (0 : ℝ) ≤ ((Nat.sqrt (4 * K) : ℕ) : ℝ) := Nat.cast_nonneg _
            have hnn2 : (0 : ℝ) ≤ 2 * sqrt (K : ℝ) := by positivity
            nlinarith
          push_cast; linarith
        have hlog2K : Real.log (2 * ((K : ℝ) + 1)) ≤ 2 * (Real.log (2 * (K : ℝ)) + 1) := by
          have hle : 2 * ((K : ℝ) + 1) ≤ 2 * (2 * (K : ℝ)) := by linarith
          have h1 : Real.log (2 * ((K : ℝ) + 1)) ≤ Real.log (2 * (2 * (K : ℝ))) :=
            Real.log_le_log (by positivity) hle
          have h2 : Real.log (2 * (2 * (K : ℝ))) = Real.log 2 + Real.log (2 * (K : ℝ)) :=
            Real.log_mul (by norm_num) (by positivity)
          have hlog2 : Real.log 2 ≤ 1 := by
            linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
          linarith
        have hpart2 : ((2 * (Nat.sqrt (4 * K) + 1) : ℕ) : ℝ) * Real.log (2 * ((K : ℝ) + 1)) *
            ((∑ d ∈ Icc 1 (4 * K), rawE K d : ℕ) : ℝ) ≤
            12 * C2 * (K : ℝ) ^ 2 * sqrt (K : ℝ) * (Real.log (2 * (K : ℝ)) + 1) ^ 2 := by
          have hlog_nn : 0 ≤ Real.log (2 * ((K : ℝ) + 1)) := Real.log_nonneg (by linarith)
          have hprod_le : ((2 * (Nat.sqrt (4 * K) + 1) : ℕ) : ℝ) * Real.log (2 * ((K : ℝ) + 1)) ≤
              12 * sqrt (K : ℝ) * (Real.log (2 * (K : ℝ)) + 1) := by
            have := mul_le_mul hsqrt4 hlog2K hlog_nn (by positivity)
            linarith
          have hsum_nn : 0 ≤ ((∑ d ∈ Icc 1 (4 * K), rawE K d : ℕ) : ℝ) := Nat.cast_nonneg _
          have hmul := mul_le_mul hprod_le hraw1 hsum_nn (by positivity)
          linarith
        have hL1 : (1 : ℝ) ≤ Real.log (2 * (K : ℝ)) + 1 := by linarith
        have hpart1' : (2 + C1) * (K : ℝ) ^ 2 * (Real.log (2 * (K : ℝ)) + 1) ≤
            (2 + C1) * (K : ℝ) ^ 2 * sqrt (K : ℝ) * (Real.log (2 * (K : ℝ)) + 1) ^ 2 := by
          have h1 : (1 : ℝ) ≤ sqrt (K : ℝ) * (Real.log (2 * (K : ℝ)) + 1) := by nlinarith
          have hnn : 0 ≤ (2 + C1) * (K : ℝ) ^ 2 * (Real.log (2 * (K : ℝ)) + 1) := by positivity
          nlinarith
        linarith

/-! ## Section 3: Algebraic Determinant, Local Valuations, and Integer Polynomial `P_K` -/

/-! ### Section 3.1: Polymorphic Functional and Rational Determinant -/

noncomputable def rNode {F : Type*} [Field F] (t : F) (a : ℕ) : F :=
  t ^ (2 * (a + 1))

noncomputable def muVal {F : Type*} [Field F] (t : F) (j : ℕ) : F :=
  if j = 0 then 0 else (j : F) * t ^ j / (1 + t ^ (2 * j))

noncomputable def SVal {F : Type*} [Field F] (t : F) (a : ℕ) : F :=
  ∑ j ∈ range a, (-1 : F) ^ j * t ^ (2 * j + 1) / (t ^ (2 * j + 1) - 1) ^ 2

noncomputable def FPoly {F : Type*} [Field F] (t : F) (K : ℕ) : Polynomial F :=
  ∏ a : Fin K, (X - C (rNode t a.1))

private lemma FPoly_monic {F : Type*} [Field F] (t : F) (K : ℕ) : (FPoly t K).Monic := by
  unfold FPoly
  exact monic_prod_of_monic _ _ fun a _ => monic_X_sub_C _

private lemma FPoly_natDegree {F : Type*} [Field F] (t : F) (K : ℕ) :
    (FPoly t K).natDegree = K := by
  unfold FPoly
  rw [natDegree_prod_of_monic _ _ (fun a _ => monic_X_sub_C _)]
  simp

private lemma FPoly_eval_rNode {F : Type*} [Field F] (t : F) (K : ℕ) (a : Fin K) :
    (FPoly t K).eval (rNode t a.1) = 0 := by
  unfold FPoly
  rw [eval_prod]
  exact prod_eq_zero (mem_univ a) (by simp)

private lemma FPoly_derivative_eval_rNode {F : Type*} [Field F] (t : F) (K : ℕ) (a : Fin K) :
    (FPoly t K).derivative.eval (rNode t a.1) =
      ∏ b ∈ Finset.univ.erase a, (rNode t a.1 - rNode t b.1) := by
  unfold FPoly
  have hsplit : (∏ b : Fin K, (X - C (rNode t b.1))) =
      (X - C (rNode t a.1)) *
        ∏ b ∈ Finset.univ.erase a, (X - C (rNode t b.1)) := by
    rw [← mul_prod_erase Finset.univ _ (mem_univ a)]
  rw [hsplit, derivative_mul, derivative_sub,
    derivative_X, derivative_C, sub_zero, one_mul]
  simp [eval_prod]

private lemma divByMonic_add_left {F : Type*} [Field F] (P Q D : Polynomial F) (hD : D.Monic) :
    divByMonic (P + Q) D =
      divByMonic P D + divByMonic Q D := by
  have hspec := div_modByMonic_unique
    (divByMonic P D + divByMonic Q D)
    (modByMonic P D + modByMonic Q D) hD
    ⟨by
        calc modByMonic P D + modByMonic Q D +
                D * (divByMonic P D + divByMonic Q D)
            = (modByMonic P D + D * divByMonic P D) +
                (modByMonic Q D + D * divByMonic Q D) := by ring
          _ = P + Q := by rw [modByMonic_add_div P D, modByMonic_add_div Q D],
      lt_of_le_of_lt (Polynomial.degree_add_le _ _)
        (max_lt (degree_modByMonic_lt P hD) (degree_modByMonic_lt Q hD))⟩
  exact hspec.1

private lemma divByMonic_C_mul_left {F : Type*} [Field F] (c : F) (P D : Polynomial F)
    (hD : D.Monic) :
    divByMonic (C c * P) D =
      C c * divByMonic P D := by
  have hdeg : (C c * modByMonic P D).degree < D.degree := by
    by_cases hc : c = 0
    · simp only [hc, map_zero, zero_mul, degree_zero]
      exact lt_of_le_of_lt bot_le (degree_modByMonic_lt P hD)
    · rw [Polynomial.degree_C_mul hc]
      exact degree_modByMonic_lt P hD
  have hspec := div_modByMonic_unique
    (C c * divByMonic P D)
    (C c * modByMonic P D) hD
    ⟨by
        calc C c * modByMonic P D +
                D * (C c * divByMonic P D)
            = C c * (modByMonic P D + D * divByMonic P D) := by ring
          _ = C c * P := by rw [modByMonic_add_div P D],
      hdeg⟩
  exact hspec.1

private lemma polySum_mu_add {F : Type*} [Field F] (t : F) (P Q : Polynomial F) :
    (P + Q).sum (fun j c => c * muVal t j) =
      P.sum (fun j c => c * muVal t j) + Q.sum (fun j c => c * muVal t j) := by
  classical
  let s := P.support ∪ Q.support
  have h1 : (P + Q).sum (fun j c => c * muVal t j) = ∑ j ∈ s, (P + Q).coeff j * muVal t j := by
    rw [Polynomial.sum_def]
    refine sum_subset (Polynomial.support_add.trans subset_rfl) fun j _ hj => ?_
    rw [mem_support_iff, not_not] at hj; rw [hj, zero_mul]
  have h2 : P.sum (fun j c => c * muVal t j) = ∑ j ∈ s, P.coeff j * muVal t j := by
    rw [Polynomial.sum_def]
    refine sum_subset Finset.subset_union_left fun j _ hj => ?_
    rw [mem_support_iff, not_not] at hj; rw [hj, zero_mul]
  have h3 : Q.sum (fun j c => c * muVal t j) = ∑ j ∈ s, Q.coeff j * muVal t j := by
    rw [Polynomial.sum_def]
    refine sum_subset Finset.subset_union_right fun j _ hj => ?_
    rw [mem_support_iff, not_not] at hj; rw [hj, zero_mul]
  rw [h1, h2, h3, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [coeff_add, add_mul]

private lemma polySum_mu_C_mul {F : Type*} [Field F] (t c : F) (P : Polynomial F) :
    (C c * P).sum (fun j a => a * muVal t j) =
      c * P.sum (fun j a => a * muVal t j) := by
  rw [Polynomial.sum_def, Polynomial.sum_def, mul_sum]
  have hsub : (C c * P).support ⊆ P.support := by
    intro j hj
    rw [mem_support_iff] at hj ⊢
    rw [coeff_C_mul] at hj
    exact right_ne_zero_of_mul hj
  rw [sum_subset hsub]
  · refine sum_congr rfl fun j _ => ?_
    rw [coeff_C_mul]; ring
  · intro j _ hj
    rw [mem_support_iff, not_not] at hj
    rw [hj, zero_mul]

noncomputable def LPoly {F : Type*} [Field F] (t X : F) (K : ℕ) (P : Polynomial F) : F :=
  (divByMonic P (FPoly t K)).sum (fun j c => c * muVal t j) +
  ∑ a : Fin K,
    (P.eval (rNode t a.1) / (FPoly t K).derivative.eval (rNode t a.1)) *
      (((-1 : F) ^ a.1 / rNode t a.1) * (X - SVal t (a.1 + 1)))

private lemma LPoly_zero {F : Type*} [Field F] (t X : F) (K : ℕ) :
    LPoly t X K 0 = 0 := by
  simp [LPoly, zero_divByMonic]

private lemma LPoly_add {F : Type*} [Field F] (t X : F) (K : ℕ) (P Q : Polynomial F) :
    LPoly t X K (P + Q) = LPoly t X K P + LPoly t X K Q := by
  unfold LPoly
  rw [divByMonic_add_left P Q (FPoly t K) (FPoly_monic t K), polySum_mu_add]
  simp only [eval_add, add_div, add_mul, sum_add_distrib]
  ring

private lemma LPoly_smul {F : Type*} [Field F] (t X : F) (K : ℕ) (c : F) (P : Polynomial F) :
    LPoly t X K (C c * P) = c * LPoly t X K P := by
  unfold LPoly
  rw [divByMonic_C_mul_left c P (FPoly t K) (FPoly_monic t K), polySum_mu_C_mul, mul_add,
    mul_sum]
  congr 1
  refine sum_congr rfl fun a _ => ?_
  simp only [eval_mul, eval_C]
  ring

private lemma LPoly_sum {F : Type*} [Field F] {ι : Type*} (s : Finset ι)
    (t X : F) (K : ℕ) (f : ι → Polynomial F) :
    LPoly t X K (∑ i ∈ s, f i) = ∑ i ∈ s, LPoly t X K (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [LPoly_zero]
  | insert i s hi ih =>
    rw [sum_insert hi, LPoly_add, ih, sum_insert hi]

noncomputable def DeltaVal {F : Type*} [Field F] (t X : F) (K : ℕ) : F :=
  (-1 : F) ^ (K * K) * t ^ (K * K * (K + 1)) *
    Matrix.det (Matrix.of fun i j : Fin K => LPoly t X K (Polynomial.X ^ (i.1 + j.1)))

private lemma LPoly_basis_det {F : Type*} [Field F] (t X : F) (K : ℕ)
    (B : Matrix (Fin K) (Fin K) F) :
    Matrix.det (Matrix.of fun i j : Fin K =>
      LPoly t X K
        ((∑ k : Fin K, C (B i k) * Polynomial.X ^ k.1) *
         (∑ l : Fin K, C (B j l) * Polynomial.X ^ l.1))) =
      B.det ^ 2 *
        Matrix.det (Matrix.of fun i j : Fin K => LPoly t X K (Polynomial.X ^ (i.1 + j.1))) := by
  let M : Matrix (Fin K) (Fin K) F :=
    Matrix.of fun i j : Fin K => LPoly t X K (Polynomial.X ^ (i.1 + j.1))
  have hmat : (Matrix.of fun i j : Fin K =>
      LPoly t X K
        ((∑ k : Fin K, C (B i k) * Polynomial.X ^ k.1) *
         (∑ l : Fin K, C (B j l) * Polynomial.X ^ l.1))) =
      B * M * B.transpose := by
    refine Matrix.ext fun i j => ?_
    simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply, M]
    rw [sum_mul, LPoly_sum]
    have hinner : ∀ k : Fin K,
        LPoly t X K
          (C (B i k) * Polynomial.X ^ k.1 *
            ∑ l : Fin K, C (B j l) * Polynomial.X ^ l.1) =
        ∑ l : Fin K, B i k * LPoly t X K (Polynomial.X ^ (k.1 + l.1)) * B j l := by
      intro k
      rw [mul_sum, LPoly_sum]
      refine sum_congr rfl fun l _ => ?_
      have hterm : C (B i k) * Polynomial.X ^ k.1 *
            (C (B j l) * Polynomial.X ^ l.1) =
          C (B i k * B j l) * Polynomial.X ^ (k.1 + l.1) := by
        rw [Polynomial.C_mul, pow_add]; ring
      rw [hterm, LPoly_smul]; ring
    rw [sum_congr rfl (fun k _ => hinner k), sum_comm]
    refine sum_congr rfl fun l _ => ?_
    rw [sum_mul]
  rw [hmat, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  ring

noncomputable def LPolyX (K : ℕ) (P : Polynomial (RatFunc ℂ)) : Polynomial (RatFunc ℂ) :=
  C ((divByMonic P (FPoly (RatFunc.X : RatFunc ℂ) K)).sum
    (fun j c => c * muVal (RatFunc.X : RatFunc ℂ) j)) +
  ∑ a : Fin K,
    C
      ((P.eval (rNode (RatFunc.X : RatFunc ℂ) a.1) /
        (FPoly (RatFunc.X : RatFunc ℂ) K).derivative.eval
          (rNode (RatFunc.X : RatFunc ℂ) a.1)) *
        ((-1 : RatFunc ℂ) ^ a.1 / rNode (RatFunc.X : RatFunc ℂ) a.1)) *
      (X - C (SVal (RatFunc.X : RatFunc ℂ) (a.1 + 1)))

private lemma LPolyX_zero (K : ℕ) : LPolyX K 0 = 0 := by
  simp [LPolyX, zero_divByMonic]

private lemma LPolyX_add (K : ℕ) (P Q : Polynomial (RatFunc ℂ)) :
    LPolyX K (P + Q) = LPolyX K P + LPolyX K Q := by
  unfold LPolyX
  rw [divByMonic_add_left P Q (FPoly (RatFunc.X : RatFunc ℂ) K) (FPoly_monic _ K),
    polySum_mu_add, Polynomial.C_add]
  simp only [eval_add, add_div, add_mul, Polynomial.C_add, sum_add_distrib]
  ring

private lemma LPolyX_smul (K : ℕ) (c : RatFunc ℂ) (P : Polynomial (RatFunc ℂ)) :
    LPolyX K (C c * P) = C c * LPolyX K P := by
  unfold LPolyX
  rw [divByMonic_C_mul_left c P (FPoly (RatFunc.X : RatFunc ℂ) K) (FPoly_monic _ K),
    polySum_mu_C_mul, Polynomial.C_mul, mul_add, mul_sum]
  congr 1
  refine sum_congr rfl fun a _ => ?_
  simp only [eval_mul, eval_C, ← mul_assoc, ← Polynomial.C_mul]
  congr 1; congr 1; ring

private lemma LPolyX_sum {ι : Type*} (s : Finset ι) (K : ℕ)
    (f : ι → Polynomial (RatFunc ℂ)) :
    LPolyX K (∑ i ∈ s, f i) = ∑ i ∈ s, LPolyX K (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [LPolyX_zero]
  | insert i s hi ih =>
    rw [sum_insert hi, LPolyX_add, ih, sum_insert hi]

private lemma LPolyX_natDegree_le_one (K : ℕ) (P : Polynomial (RatFunc ℂ)) :
    (LPolyX K P).natDegree ≤ 1 := by
  unfold LPolyX
  refine le_trans (Polynomial.natDegree_add_le _ _) (max_le (by simp) ?_)
  refine le_trans (natDegree_sum_le _ _) ?_
  rw [fold_max_le]
  refine ⟨Nat.zero_le 1, fun a _ => ?_⟩
  refine le_trans (natDegree_mul_le) ?_
  rw [natDegree_C, zero_add]
  exact le_trans (natDegree_sub_le _ _) (max_le (by simp) (by simp))

noncomputable def DeltaPolyC (K : ℕ) : Polynomial (RatFunc ℂ) :=
  C ((-1 : RatFunc ℂ) ^ (K * K) * (RatFunc.X : RatFunc ℂ) ^ (K * K * (K + 1))) *
    Matrix.det (Matrix.of fun i j : Fin K => LPolyX K (X ^ (i.1 + j.1)))

private lemma DeltaPolyC_natDegree_le (K : ℕ) : (DeltaPolyC K).natDegree ≤ K := by
  unfold DeltaPolyC
  refine le_trans natDegree_mul_le ?_
  rw [natDegree_C, zero_add, Matrix.det_apply]
  refine le_trans (natDegree_sum_le _ _) ?_
  rw [fold_max_le]
  refine ⟨Nat.zero_le K, fun σ _ => ?_⟩
  dsimp only [Function.comp_apply, Matrix.of_apply]
  have hsmul : (Equiv.Perm.sign σ •
      ∏ i : Fin K, LPolyX K (X ^ ((σ i).1 + i.1))).natDegree ≤
      (∏ i : Fin K, LPolyX K (X ^ ((σ i).1 + i.1))).natDegree := by
    rw [Units.smul_def, zsmul_eq_mul]
    refine le_trans natDegree_mul_le ?_
    have : ((Equiv.Perm.sign σ : ℤ) : Polynomial (RatFunc ℂ)).natDegree = 0 := by
      rw [← C_eq_intCast, natDegree_C]
    rw [this, zero_add]
  refine le_trans hsmul (le_trans (natDegree_prod_le _ _) ?_)
  calc ∑ i : Fin K, (LPolyX K (X ^ ((σ i).1 + i.1))).natDegree
      ≤ ∑ _i : Fin K, 1 := sum_le_sum fun i _ => LPolyX_natDegree_le_one K _
    _ = K := by simp

private lemma LPolyX_basis_det (K : ℕ) (B : Matrix (Fin K) (Fin K) (RatFunc ℂ)) :
    Matrix.det (Matrix.of fun i j : Fin K =>
      LPolyX K
        ((∑ k : Fin K, C (B i k) * X ^ k.1) *
         (∑ l : Fin K, C (B j l) * X ^ l.1))) =
      C (B.det ^ 2) *
        Matrix.det (Matrix.of fun i j : Fin K => LPolyX K (X ^ (i.1 + j.1))) := by
  let M : Matrix (Fin K) (Fin K) (Polynomial (RatFunc ℂ)) :=
    Matrix.of fun i j : Fin K => LPolyX K (X ^ (i.1 + j.1))
  let BP : Matrix (Fin K) (Fin K) (Polynomial (RatFunc ℂ)) := B.map C
  have hmat : (Matrix.of fun i j : Fin K =>
      LPolyX K
        ((∑ k : Fin K, C (B i k) * X ^ k.1) *
         (∑ l : Fin K, C (B j l) * X ^ l.1))) =
      BP * M * BP.transpose := by
    refine Matrix.ext fun i j => ?_
    simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply, M, BP,
      Matrix.map_apply]
    rw [sum_mul, LPolyX_sum]
    have hinner : ∀ k : Fin K,
        LPolyX K
          (C (B i k) * X ^ k.1 *
            ∑ l : Fin K, C (B j l) * X ^ l.1) =
        ∑ l : Fin K, C (B i k) * LPolyX K (X ^ (k.1 + l.1)) *
            C (B j l) := by
      intro k
      rw [mul_sum, LPolyX_sum]
      refine sum_congr rfl fun l _ => ?_
      have hterm : C (B i k) * X ^ k.1 *
            (C (B j l) * X ^ l.1) =
          C (B i k * B j l) * X ^ (k.1 + l.1) := by
        rw [Polynomial.C_mul, pow_add]; ring
      rw [hterm, LPolyX_smul, Polynomial.C_mul]; ring
    rw [sum_congr rfl (fun k _ => hinner k), sum_comm]
    refine sum_congr rfl fun l _ => ?_
    rw [sum_mul]
  rw [hmat, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  have hdetBP : BP.det = C B.det := by
    dsimp only [BP]
    exact (RingHom.map_det C B).symm
  rw [hdetBP, Polynomial.C_pow]
  ring

/-! ### Section 3.2: Local Regularity, Pole Orders, and Matrix Multilinearity -/

private lemma ratFunc_algebraMap_injective :
    Function.Injective (algebraMap (Polynomial ℂ) (RatFunc ℂ)) :=
  IsFractionRing.injective (Polynomial ℂ) (RatFunc ℂ)

private lemma ratFunc_algebraMap_ne_zero {Q : Polynomial ℂ} (hQ : Q ≠ 0) :
    algebraMap (Polynomial ℂ) (RatFunc ℂ) Q ≠ 0 :=
  fun h => hQ (ratFunc_algebraMap_injective (by simpa using h))

private lemma ratFunc_algebraMap_ne_zero_of_eval {ω : ℂ} {Q : Polynomial ℂ} (hQ : Q.eval ω ≠ 0) :
    algebraMap (Polynomial ℂ) (RatFunc ℂ) Q ≠ 0 :=
  ratFunc_algebraMap_ne_zero (fun h => hQ (by simp [h]))

noncomputable def locUnit (ω : ℂ) : RatFunc ℂ :=
  RatFunc.X - RatFunc.C ω

private lemma locUnit_eq_algebraMap (ω : ℂ) :
    locUnit ω = algebraMap (Polynomial ℂ) (RatFunc ℂ) (X - C ω) := by
  unfold locUnit
  rw [map_sub, RatFunc.algebraMap_X, RatFunc.algebraMap_C]

private lemma locUnit_ne_zero (ω : ℂ) : locUnit ω ≠ 0 := by
  rw [locUnit_eq_algebraMap]
  exact ratFunc_algebraMap_ne_zero (X_sub_C_ne_zero ω)

def IsLocReg (ω : ℂ) (f : RatFunc ℂ) : Prop :=
  ∃ P Q : Polynomial ℂ, Q.eval ω ≠ 0 ∧
    f = algebraMap (Polynomial ℂ) (RatFunc ℂ) P / algebraMap (Polynomial ℂ) (RatFunc ℂ) Q

private lemma isLocReg_algebraMap (ω : ℂ) (P : Polynomial ℂ) :
    IsLocReg ω (algebraMap (Polynomial ℂ) (RatFunc ℂ) P) :=
  ⟨P, 1, by simp, by simp⟩

private lemma isLocReg_zero (ω : ℂ) : IsLocReg ω 0 := by
  simpa using isLocReg_algebraMap ω 0

private lemma isLocReg_one (ω : ℂ) : IsLocReg ω 1 := by
  simpa using isLocReg_algebraMap ω 1

private lemma isLocReg_locUnit (ω : ℂ) : IsLocReg ω (locUnit ω) := by
  rw [locUnit_eq_algebraMap]; exact isLocReg_algebraMap ω _

private lemma isLocReg_add {ω : ℂ} {f g : RatFunc ℂ}
    (hf : IsLocReg ω f) (hg : IsLocReg ω g) : IsLocReg ω (f + g) := by
  rcases hf with ⟨P₁, Q₁, hQ₁, rfl⟩
  rcases hg with ⟨P₂, Q₂, hQ₂, rfl⟩
  refine ⟨P₁ * Q₂ + P₂ * Q₁, Q₁ * Q₂, by simp [hQ₁, hQ₂], ?_⟩
  have h1 := ratFunc_algebraMap_ne_zero_of_eval hQ₁
  have h2 := ratFunc_algebraMap_ne_zero_of_eval hQ₂
  simp only [map_add, map_mul]
  field_simp [h1, h2]

private lemma isLocReg_neg {ω : ℂ} {f : RatFunc ℂ} (hf : IsLocReg ω f) :
    IsLocReg ω (-f) := by
  rcases hf with ⟨P, Q, hQ, rfl⟩
  refine ⟨-P, Q, hQ, ?_⟩
  rw [map_neg, ← neg_div]

private lemma isLocReg_sub {ω : ℂ} {f g : RatFunc ℂ}
    (hf : IsLocReg ω f) (hg : IsLocReg ω g) : IsLocReg ω (f - g) := by
  rw [sub_eq_add_neg]; exact isLocReg_add hf (isLocReg_neg hg)

private lemma isLocReg_mul {ω : ℂ} {f g : RatFunc ℂ}
    (hf : IsLocReg ω f) (hg : IsLocReg ω g) : IsLocReg ω (f * g) := by
  rcases hf with ⟨P₁, Q₁, hQ₁, rfl⟩
  rcases hg with ⟨P₂, Q₂, hQ₂, rfl⟩
  refine ⟨P₁ * P₂, Q₁ * Q₂, by simp [hQ₁, hQ₂], ?_⟩
  simp only [map_mul]; ring

private lemma isLocReg_pow {ω : ℂ} {f : RatFunc ℂ} (hf : IsLocReg ω f) (n : ℕ) :
    IsLocReg ω (f ^ n) := by
  induction n with
  | zero => simpa using isLocReg_one ω
  | succ n ih => rw [pow_succ]; exact isLocReg_mul ih hf

private lemma isLocReg_sum {ι : Type*} {ω : ℂ} (s : Finset ι) (f : ι → RatFunc ℂ)
    (hf : ∀ i ∈ s, IsLocReg ω (f i)) : IsLocReg ω (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isLocReg_zero ω
  | insert i s hi ih =>
    rw [sum_insert hi]
    exact isLocReg_add (hf i (mem_insert_self i s))
      (ih fun j hj => hf j (mem_insert_of_mem hj))

private lemma isLocReg_prod {ι : Type*} {ω : ℂ} (s : Finset ι) (f : ι → RatFunc ℂ)
    (hf : ∀ i ∈ s, IsLocReg ω (f i)) : IsLocReg ω (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isLocReg_one ω
  | insert i s hi ih =>
    rw [prod_insert hi]
    exact isLocReg_mul (hf i (mem_insert_self i s))
      (ih fun j hj => hf j (mem_insert_of_mem hj))

private lemma isLocReg_div_algebraMap {ω : ℂ} (P Q : Polynomial ℂ) (hQ : Q.eval ω ≠ 0) :
    IsLocReg ω (algebraMap (Polynomial ℂ) (RatFunc ℂ) P /
      algebraMap (Polynomial ℂ) (RatFunc ℂ) Q) :=
  ⟨P, Q, hQ, rfl⟩

private lemma isLocReg_inv_algebraMap {ω : ℂ} (Q : Polynomial ℂ) (hQ : Q.eval ω ≠ 0) :
    IsLocReg ω ((algebraMap (Polynomial ℂ) (RatFunc ℂ) Q)⁻¹) := by
  simpa [one_div] using isLocReg_div_algebraMap 1 Q hQ

/-- Local evaluation at `ω` for locally regular rational functions. -/
noncomputable def locEval (ω : ℂ) (f : RatFunc ℂ) : ℂ := by
  classical
  exact if h : IsLocReg ω f then
    (Classical.choose h).eval ω / (Classical.choose (Classical.choose_spec h)).eval ω
  else 0

private lemma locEval_eq {ω : ℂ} {f : RatFunc ℂ} (P Q : Polynomial ℂ) (hQ : Q.eval ω ≠ 0)
    (hf : f = algebraMap (Polynomial ℂ) (RatFunc ℂ) P / algebraMap (Polynomial ℂ) (RatFunc ℂ) Q) :
    locEval ω f = P.eval ω / Q.eval ω := by
  have hreg : IsLocReg ω f := ⟨P, Q, hQ, hf⟩
  unfold locEval
  rw [dif_pos hreg]
  set P' := Classical.choose hreg
  set Q' := Classical.choose (Classical.choose_spec hreg)
  have hspec := Classical.choose_spec (Classical.choose_spec hreg)
  have hQ'_ne : Q'.eval ω ≠ 0 := hspec.1
  have heq : algebraMap (Polynomial ℂ) (RatFunc ℂ) P' / algebraMap (Polynomial ℂ) (RatFunc ℂ) Q' =
      algebraMap (Polynomial ℂ) (RatFunc ℂ) P / algebraMap (Polynomial ℂ) (RatFunc ℂ) Q :=
    hspec.2.symm.trans hf
  have hQa := ratFunc_algebraMap_ne_zero_of_eval hQ
  have hQ'a := ratFunc_algebraMap_ne_zero_of_eval hQ'_ne
  have hcross : algebraMap (Polynomial ℂ) (RatFunc ℂ) (P' * Q) =
      algebraMap (Polynomial ℂ) (RatFunc ℂ) (P * Q') := by
    simp only [map_mul]
    rw [div_eq_div_iff hQ'a hQa] at heq
    exact heq
  have hpoly : P' * Q = P * Q' := ratFunc_algebraMap_injective hcross
  have heval : (P' * Q).eval ω = (P * Q').eval ω := congrArg (Polynomial.eval ω) hpoly
  simp only [eval_mul] at heval
  rw [div_eq_div_iff hQ'_ne hQ]
  exact heval

private lemma locEval_algebraMap (ω : ℂ) (P : Polynomial ℂ) :
    locEval ω (algebraMap (Polynomial ℂ) (RatFunc ℂ) P) = P.eval ω := by
  simpa using locEval_eq P 1 (by simp) (by simp)

private lemma locEval_add {ω : ℂ} {f g : RatFunc ℂ}
    (hf : IsLocReg ω f) (hg : IsLocReg ω g) :
    locEval ω (f + g) = locEval ω f + locEval ω g := by
  rcases hf with ⟨P₁, Q₁, hQ₁, rfl⟩
  rcases hg with ⟨P₂, Q₂, hQ₂, rfl⟩
  have h1 := ratFunc_algebraMap_ne_zero_of_eval hQ₁
  have h2 := ratFunc_algebraMap_ne_zero_of_eval hQ₂
  have hsum : algebraMap (Polynomial ℂ) (RatFunc ℂ) P₁ / algebraMap (Polynomial ℂ) (RatFunc ℂ) Q₁ +
      algebraMap (Polynomial ℂ) (RatFunc ℂ) P₂ / algebraMap (Polynomial ℂ) (RatFunc ℂ) Q₂ =
      algebraMap (Polynomial ℂ) (RatFunc ℂ) (P₁ * Q₂ + P₂ * Q₁) /
        algebraMap (Polynomial ℂ) (RatFunc ℂ) (Q₁ * Q₂) := by
    simp only [map_add, map_mul]; field_simp [h1, h2]
  rw [locEval_eq P₁ Q₁ hQ₁ rfl, locEval_eq P₂ Q₂ hQ₂ rfl,
    locEval_eq (P₁ * Q₂ + P₂ * Q₁) (Q₁ * Q₂) (by simp [hQ₁, hQ₂]) hsum]
  simp only [eval_add, eval_mul]
  field_simp [hQ₁, hQ₂]

private lemma locEval_mul {ω : ℂ} {f g : RatFunc ℂ}
    (hf : IsLocReg ω f) (hg : IsLocReg ω g) :
    locEval ω (f * g) = locEval ω f * locEval ω g := by
  rcases hf with ⟨P₁, Q₁, hQ₁, rfl⟩
  rcases hg with ⟨P₂, Q₂, hQ₂, rfl⟩
  have hprod : (algebraMap (Polynomial ℂ) (RatFunc ℂ) P₁ / algebraMap (Polynomial ℂ) (RatFunc ℂ) Q₁) *
      (algebraMap (Polynomial ℂ) (RatFunc ℂ) P₂ / algebraMap (Polynomial ℂ) (RatFunc ℂ) Q₂) =
      algebraMap (Polynomial ℂ) (RatFunc ℂ) (P₁ * P₂) /
        algebraMap (Polynomial ℂ) (RatFunc ℂ) (Q₁ * Q₂) := by
    simp only [map_mul]; ring
  rw [locEval_eq P₁ Q₁ hQ₁ rfl, locEval_eq P₂ Q₂ hQ₂ rfl,
    locEval_eq (P₁ * P₂) (Q₁ * Q₂) (by simp [hQ₁, hQ₂]) hprod]
  simp only [eval_mul]; ring

private lemma locEval_sub {ω : ℂ} {f g : RatFunc ℂ}
    (hf : IsLocReg ω f) (hg : IsLocReg ω g) :
    locEval ω (f - g) = locEval ω f - locEval ω g := by
  have hneg : locEval ω (-g) = -locEval ω g := by
    rcases hg with ⟨P, Q, hQ, rfl⟩
    rw [locEval_eq P Q hQ rfl,
      locEval_eq (-P) Q hQ (by rw [map_neg, ← neg_div]), eval_neg, neg_div]
  rw [sub_eq_add_neg, locEval_add hf (isLocReg_neg hg), hneg, sub_eq_add_neg]

private lemma locEval_div {ω : ℂ} {f g : RatFunc ℂ}
    (hf : IsLocReg ω f) (hg : IsLocReg ω g) (hg0 : locEval ω g ≠ 0) :
    IsLocReg ω (f / g) ∧ locEval ω (f / g) = locEval ω f / locEval ω g := by
  rcases hf with ⟨P₁, Q₁, hQ₁, rfl⟩
  rcases hg with ⟨P₂, Q₂, hQ₂, rfl⟩
  rw [locEval_eq P₂ Q₂ hQ₂ rfl] at hg0
  have hP₂ : P₂.eval ω ≠ 0 := fun h => hg0 (by simp [h])
  have hQ₁a := ratFunc_algebraMap_ne_zero_of_eval hQ₁
  have hQ₂a := ratFunc_algebraMap_ne_zero_of_eval hQ₂
  have hP₂a := ratFunc_algebraMap_ne_zero_of_eval hP₂
  have hdiv : (algebraMap (Polynomial ℂ) (RatFunc ℂ) P₁ / algebraMap (Polynomial ℂ) (RatFunc ℂ) Q₁) /
      (algebraMap (Polynomial ℂ) (RatFunc ℂ) P₂ / algebraMap (Polynomial ℂ) (RatFunc ℂ) Q₂) =
      algebraMap (Polynomial ℂ) (RatFunc ℂ) (P₁ * Q₂) /
        algebraMap (Polynomial ℂ) (RatFunc ℂ) (Q₁ * P₂) := by
    simp only [map_mul]; field_simp [hQ₁a, hQ₂a, hP₂a]
  refine ⟨⟨P₁ * Q₂, Q₁ * P₂, by simp [hQ₁, hP₂], hdiv⟩, ?_⟩
  rw [locEval_eq (P₁ * Q₂) (Q₁ * P₂) (by simp [hQ₁, hP₂]) hdiv,
    locEval_eq P₁ Q₁ hQ₁ rfl, locEval_eq P₂ Q₂ hQ₂ rfl]
  simp only [eval_mul]; field_simp [hQ₁, hQ₂, hP₂]

private lemma locEval_pow {ω : ℂ} {f : RatFunc ℂ} (hf : IsLocReg ω f) (n : ℕ) :
    locEval ω (f ^ n) = (locEval ω f) ^ n := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero]
    simpa using locEval_algebraMap ω 1
  | succ n ih =>
    rw [pow_succ, pow_succ, locEval_mul (isLocReg_pow hf n) hf, ih]

private lemma locEval_sum {ι : Type*} {ω : ℂ} (s : Finset ι) (f : ι → RatFunc ℂ)
    (hf : ∀ i ∈ s, IsLocReg ω (f i)) :
    locEval ω (∑ i ∈ s, f i) = ∑ i ∈ s, locEval ω (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using locEval_algebraMap ω 0
  | insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi,
      locEval_add (hf i (mem_insert_self i s))
        (isLocReg_sum s f fun j hj => hf j (mem_insert_of_mem hj)),
      ih fun j hj => hf j (mem_insert_of_mem hj)]

private lemma locEval_prod {ι : Type*} {ω : ℂ} (s : Finset ι) (f : ι → RatFunc ℂ)
    (hf : ∀ i ∈ s, IsLocReg ω (f i)) :
    locEval ω (∏ i ∈ s, f i) = ∏ i ∈ s, locEval ω (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using locEval_algebraMap ω 1
  | insert i s hi ih =>
    rw [prod_insert hi, prod_insert hi,
      locEval_mul (hf i (mem_insert_self i s))
        (isLocReg_prod s f fun j hj => hf j (mem_insert_of_mem hj)),
      ih fun j hj => hf j (mem_insert_of_mem hj)]

def HasOrdGe (ω : ℂ) (k : ℤ) (f : RatFunc ℂ) : Prop :=
  IsLocReg ω (f * (locUnit ω) ^ (-k))

private lemma hasOrdGe_zero_iff (ω : ℂ) (f : RatFunc ℂ) :
    HasOrdGe ω 0 f ↔ IsLocReg ω f := by
  simp [HasOrdGe]

private lemma hasOrdGe_of_zero (ω : ℂ) (k : ℤ) : HasOrdGe ω k 0 := by
  simpa [HasOrdGe] using isLocReg_zero ω

private lemma hasOrdGe_mono {ω : ℂ} {k₁ k₂ : ℤ} {f : RatFunc ℂ}
    (hk : k₁ ≤ k₂) (hf : HasOrdGe ω k₂ f) : HasOrdGe ω k₁ f := by
  unfold HasOrdGe at hf ⊢
  have hpow : f * (locUnit ω) ^ (-k₁) =
      (f * (locUnit ω) ^ (-k₂)) * (locUnit ω) ^ (k₂ - k₁).toNat := by
    rw [mul_assoc, ← zpow_natCast, ← zpow_add₀ (locUnit_ne_zero ω)]
    congr 2; omega
  rw [hpow]
  exact isLocReg_mul hf (isLocReg_pow (isLocReg_locUnit ω) _)

private lemma hasOrdGe_add {ω : ℂ} {k : ℤ} {f g : RatFunc ℂ}
    (hf : HasOrdGe ω k f) (hg : HasOrdGe ω k g) : HasOrdGe ω k (f + g) := by
  unfold HasOrdGe at *
  rw [add_mul]
  exact isLocReg_add hf hg

private lemma hasOrdGe_mul {ω : ℂ} {k l : ℤ} {f g : RatFunc ℂ}
    (hf : HasOrdGe ω k f) (hg : HasOrdGe ω l g) : HasOrdGe ω (k + l) (f * g) := by
  unfold HasOrdGe at *
  have h : f * g * (locUnit ω) ^ (-(k + l)) =
      (f * (locUnit ω) ^ (-k)) * (g * (locUnit ω) ^ (-l)) := by
    rw [neg_add, zpow_add₀ (locUnit_ne_zero ω)]; ring
  rw [h]
  exact isLocReg_mul hf hg

private lemma hasOrdGe_sum {ι : Type*} {ω : ℂ} {k : ℤ} (s : Finset ι) (f : ι → RatFunc ℂ)
    (hf : ∀ i ∈ s, HasOrdGe ω k (f i)) : HasOrdGe ω k (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasOrdGe_of_zero ω k
  | insert i s hi ih =>
    rw [sum_insert hi]
    exact hasOrdGe_add (hf i (mem_insert_self i s))
      (ih fun j hj => hf j (mem_insert_of_mem hj))

private lemma hasOrdGe_prod {ι : Type*} {ω : ℂ} (s : Finset ι) (k : ι → ℤ) (f : ι → RatFunc ℂ)
    (hf : ∀ i ∈ s, HasOrdGe ω (k i) (f i)) :
    HasOrdGe ω (∑ i ∈ s, k i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [sum_empty, prod_empty, hasOrdGe_zero_iff]
    exact isLocReg_one ω
  | insert i s hi ih =>
    rw [sum_insert hi, prod_insert hi]
    exact hasOrdGe_mul (hf i (mem_insert_self i s))
      (ih fun j hj => hf j (mem_insert_of_mem hj))

private lemma hasOrdGe_locUnit_zpow (ω : ℂ) (k : ℤ) :
    HasOrdGe ω k ((locUnit ω) ^ k) := by
  unfold HasOrdGe
  rw [← zpow_add₀ (locUnit_ne_zero ω), add_neg_cancel, zpow_zero]
  exact isLocReg_one ω

private lemma hasOrdGe_inv_of_deriv_ne_zero {ω : ℂ} (P : Polynomial ℂ)
    (hderiv : P.derivative.eval ω ≠ 0) :
    HasOrdGe ω (-1) ((algebraMap (Polynomial ℂ) (RatFunc ℂ) P)⁻¹) := by
  by_cases h0 : P.eval ω = 0
  · rcases dvd_iff_isRoot.mpr h0 with ⟨R, hR⟩
    have hRne : R.eval ω ≠ 0 := by
      have hder := congrArg (fun q => q.derivative.eval ω) hR
      simp only [derivative_mul, derivative_sub, derivative_X,
        derivative_C, sub_zero, one_mul, eval_add, eval_mul,
        eval_sub, eval_X, eval_C, sub_self, zero_mul,
        add_zero] at hder
      rw [← hder]; exact hderiv
    unfold HasOrdGe
    rw [hR, map_mul, ← locUnit_eq_algebraMap, neg_neg, zpow_one, mul_inv]
    have hcancel : (locUnit ω)⁻¹ * (algebraMap (Polynomial ℂ) (RatFunc ℂ) R)⁻¹ * locUnit ω =
        (algebraMap (Polynomial ℂ) (RatFunc ℂ) R)⁻¹ := by
      rw [mul_comm _ (locUnit ω), ← mul_assoc, mul_inv_cancel₀ (locUnit_ne_zero ω), one_mul]
    rw [hcancel]
    exact isLocReg_inv_algebraMap R hRne
  · exact hasOrdGe_mono (by omega : (-1 : ℤ) ≤ 0)
      ((hasOrdGe_zero_iff ω _).mpr (isLocReg_inv_algebraMap P h0))

private lemma rootMultiplicity_ge_of_hasOrdGe {ω : ℂ} {k : ℤ} {N D : Polynomial ℂ}
    (hN : N ≠ 0) (hD : D ≠ 0)
    (hord : HasOrdGe ω k
      (algebraMap (Polynomial ℂ) (RatFunc ℂ) N / algebraMap (Polynomial ℂ) (RatFunc ℂ) D)) :
    (Polynomial.rootMultiplicity ω D : ℤ) + k ≤ (Polynomial.rootMultiplicity ω N : ℤ) := by
  rcases hord with ⟨P, Q, hQ, hPQ⟩
  have hQa := ratFunc_algebraMap_ne_zero_of_eval hQ
  have hDa := ratFunc_algebraMap_ne_zero hD
  have hlu : locUnit ω ≠ 0 := locUnit_ne_zero ω
  have hQ_mult : Polynomial.rootMultiplicity ω Q = 0 :=
    rootMultiplicity_eq_zero hQ
  have hXsub_mult : ∀ m : ℕ, Polynomial.rootMultiplicity ω ((X - C ω) ^ m) = m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ,
        rootMultiplicity_mul
          (mul_ne_zero (pow_ne_zero m (X_sub_C_ne_zero ω))
            (X_sub_C_ne_zero ω)),
        ih, rootMultiplicity_X_sub_C, if_pos rfl]
  by_cases hk : 0 ≤ k
  · lift k to ℕ using hk
    have hmul_eq : algebraMap (Polynomial ℂ) (RatFunc ℂ) (N * Q) =
        algebraMap (Polynomial ℂ) (RatFunc ℂ) (P * D * (X - C ω) ^ k) := by
      simp only [map_mul, map_pow, ← locUnit_eq_algebraMap]
      rw [zpow_neg, zpow_natCast] at hPQ
      have hlu_pow : (locUnit ω) ^ k ≠ 0 := pow_ne_zero k hlu
      have h1 := congrArg (fun x => x * algebraMap (Polynomial ℂ) (RatFunc ℂ) D *
          algebraMap (Polynomial ℂ) (RatFunc ℂ) Q * (locUnit ω) ^ k) hPQ
      calc algebraMap (Polynomial ℂ) (RatFunc ℂ) N * algebraMap (Polynomial ℂ) (RatFunc ℂ) Q
          = algebraMap (Polynomial ℂ) (RatFunc ℂ) N / algebraMap (Polynomial ℂ) (RatFunc ℂ) D *
              ((locUnit ω) ^ k)⁻¹ * algebraMap (Polynomial ℂ) (RatFunc ℂ) D *
              algebraMap (Polynomial ℂ) (RatFunc ℂ) Q * (locUnit ω) ^ k := by
                field_simp [hDa, hlu_pow]
        _ = algebraMap (Polynomial ℂ) (RatFunc ℂ) P / algebraMap (Polynomial ℂ) (RatFunc ℂ) Q *
              algebraMap (Polynomial ℂ) (RatFunc ℂ) D *
              algebraMap (Polynomial ℂ) (RatFunc ℂ) Q * (locUnit ω) ^ k := h1
        _ = algebraMap (Polynomial ℂ) (RatFunc ℂ) P * algebraMap (Polynomial ℂ) (RatFunc ℂ) D *
              (locUnit ω) ^ k := by field_simp [hQa]
    have hpoly : N * Q = P * D * (X - C ω) ^ k :=
      ratFunc_algebraMap_injective hmul_eq
    have hQne : Q ≠ 0 := fun h => hQ (by simp [h])
    have hPne : P ≠ 0 := by
      intro h; simp [h] at hpoly
      rcases hpoly with h1 | h2
      · exact hN h1
      · exact hQne h2
    have hXne : (X - C ω) ^ k ≠ 0 :=
      pow_ne_zero k (X_sub_C_ne_zero ω)
    have hrm := congrArg (Polynomial.rootMultiplicity ω) hpoly
    rw [rootMultiplicity_mul (mul_ne_zero hN hQne),
      rootMultiplicity_mul (mul_ne_zero (mul_ne_zero hPne hD) hXne),
      rootMultiplicity_mul (mul_ne_zero hPne hD),
      hQ_mult, hXsub_mult k] at hrm
    omega
  · push Not at hk
    have hneg : 0 ≤ -k := by omega
    lift (-k) to ℕ using hneg with m hm
    have hk_eq : k = -(m : ℤ) := by omega
    have hmul_eq : algebraMap (Polynomial ℂ) (RatFunc ℂ)
          (N * (X - C ω) ^ m * Q) =
        algebraMap (Polynomial ℂ) (RatFunc ℂ) (P * D) := by
      simp only [map_mul, map_pow, ← locUnit_eq_algebraMap]
      rw [zpow_natCast] at hPQ
      have h1 := congrArg (fun x => x * algebraMap (Polynomial ℂ) (RatFunc ℂ) D *
          algebraMap (Polynomial ℂ) (RatFunc ℂ) Q) hPQ
      calc algebraMap (Polynomial ℂ) (RatFunc ℂ) N * (locUnit ω) ^ m *
              algebraMap (Polynomial ℂ) (RatFunc ℂ) Q
          = algebraMap (Polynomial ℂ) (RatFunc ℂ) N / algebraMap (Polynomial ℂ) (RatFunc ℂ) D *
              (locUnit ω) ^ m * algebraMap (Polynomial ℂ) (RatFunc ℂ) D *
              algebraMap (Polynomial ℂ) (RatFunc ℂ) Q := by field_simp [hDa]
        _ = algebraMap (Polynomial ℂ) (RatFunc ℂ) P / algebraMap (Polynomial ℂ) (RatFunc ℂ) Q *
              algebraMap (Polynomial ℂ) (RatFunc ℂ) D *
              algebraMap (Polynomial ℂ) (RatFunc ℂ) Q := h1
        _ = algebraMap (Polynomial ℂ) (RatFunc ℂ) P * algebraMap (Polynomial ℂ) (RatFunc ℂ) D := by
              field_simp [hQa]
    have hpoly : N * (X - C ω) ^ m * Q = P * D :=
      ratFunc_algebraMap_injective hmul_eq
    have hQne : Q ≠ 0 := fun h => hQ (by simp [h])
    have hXne : (X - C ω) ^ m ≠ 0 :=
      pow_ne_zero m (X_sub_C_ne_zero ω)
    have hPne : P ≠ 0 := by
      intro h; simp [h] at hpoly
      rcases hpoly with (h3 | h4) | h2
      · exact hN h3
      · exact X_sub_C_ne_zero ω h4.1
      · exact hQne h2
    have hrm := congrArg (Polynomial.rootMultiplicity ω) hpoly
    rw [rootMultiplicity_mul (mul_ne_zero (mul_ne_zero hN hXne) hQne),
      rootMultiplicity_mul (mul_ne_zero hN hXne),
      rootMultiplicity_mul (mul_ne_zero hPne hD),
      hQ_mult, hXsub_mult m] at hrm
    omega

/-- Coefficientwise local regularity and order for `Polynomial (RatFunc ℂ)`. -/
def PolyIsLocReg (ω : ℂ) (p : Polynomial (RatFunc ℂ)) : Prop :=
  ∀ m : ℕ, IsLocReg ω (p.coeff m)

def PolyHasOrdGe (ω : ℂ) (k : ℤ) (p : Polynomial (RatFunc ℂ)) : Prop :=
  ∀ m : ℕ, HasOrdGe ω k (p.coeff m)

private lemma polyHasOrdGe_zero_iff (ω : ℂ) (p : Polynomial (RatFunc ℂ)) :
    PolyHasOrdGe ω 0 p ↔ PolyIsLocReg ω p := by
  simp [PolyHasOrdGe, PolyIsLocReg, hasOrdGe_zero_iff]

private lemma polyIsLocReg_zero (ω : ℂ) : PolyIsLocReg ω 0 := fun m => by
  simpa using isLocReg_zero ω

private lemma polyIsLocReg_one (ω : ℂ) : PolyIsLocReg ω 1 := fun m => by
  by_cases hm : m = 0
  · subst hm; simpa using isLocReg_one ω
  · simp [coeff_one, hm, isLocReg_zero]

private lemma polyIsLocReg_X (ω : ℂ) : PolyIsLocReg ω X := fun m => by
  by_cases hm : m = 1
  · subst hm; simpa using isLocReg_one ω
  · rw [coeff_X, if_neg (Ne.symm hm)]; exact isLocReg_zero ω

private lemma polyIsLocReg_C {ω : ℂ} {c : RatFunc ℂ} (hc : IsLocReg ω c) :
    PolyIsLocReg ω (C c) := fun m => by
  cases m with
  | zero => simpa using hc
  | succ m => simpa using isLocReg_zero ω

private lemma polyIsLocReg_add {ω : ℂ} {p q : Polynomial (RatFunc ℂ)}
    (hp : PolyIsLocReg ω p) (hq : PolyIsLocReg ω q) : PolyIsLocReg ω (p + q) := fun m => by
  rw [coeff_add]; exact isLocReg_add (hp m) (hq m)

private lemma polyIsLocReg_sub {ω : ℂ} {p q : Polynomial (RatFunc ℂ)}
    (hp : PolyIsLocReg ω p) (hq : PolyIsLocReg ω q) : PolyIsLocReg ω (p - q) := fun m => by
  rw [coeff_sub]; exact isLocReg_sub (hp m) (hq m)

private lemma polyIsLocReg_mul {ω : ℂ} {p q : Polynomial (RatFunc ℂ)}
    (hp : PolyIsLocReg ω p) (hq : PolyIsLocReg ω q) : PolyIsLocReg ω (p * q) := fun m => by
  rw [coeff_mul]
  exact isLocReg_sum _ _ fun x _ => isLocReg_mul (hp x.1) (hq x.2)

private lemma polyIsLocReg_sum {ι : Type*} {ω : ℂ} (s : Finset ι)
    (f : ι → Polynomial (RatFunc ℂ)) (hf : ∀ i ∈ s, PolyIsLocReg ω (f i)) :
    PolyIsLocReg ω (∑ i ∈ s, f i) := fun m => by
  rw [finsetSum_coeff]
  exact isLocReg_sum s _ fun i hi => hf i hi m

private lemma polyIsLocReg_prod {ι : Type*} {ω : ℂ} (s : Finset ι)
    (f : ι → Polynomial (RatFunc ℂ)) (hf : ∀ i ∈ s, PolyIsLocReg ω (f i)) :
    PolyIsLocReg ω (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using polyIsLocReg_one ω
  | insert i s hi ih =>
    rw [prod_insert hi]
    exact polyIsLocReg_mul (hf i (mem_insert_self i s))
      (ih fun j hj => hf j (mem_insert_of_mem hj))

private lemma polyIsLocReg_det {n : ℕ} {ω : ℂ}
    (M : Matrix (Fin n) (Fin n) (Polynomial (RatFunc ℂ)))
    (hM : ∀ i j, PolyIsLocReg ω (M i j)) :
    PolyIsLocReg ω M.det := by
  rw [Matrix.det_apply]
  refine polyIsLocReg_sum Finset.univ _ fun σ _ => ?_
  rw [Units.smul_def, zsmul_eq_mul]
  have hsign : PolyIsLocReg ω ((Equiv.Perm.sign σ : ℤ) : Polynomial (RatFunc ℂ)) := by
    rw [← C_eq_intCast]
    refine polyIsLocReg_C ?_
    have : ((Equiv.Perm.sign σ : ℤ) : RatFunc ℂ) =
        algebraMap (Polynomial ℂ) (RatFunc ℂ) (C ((Equiv.Perm.sign σ : ℤ) : ℂ)) := by
      simp
    rw [this]; exact isLocReg_algebraMap ω _
  exact polyIsLocReg_mul hsign (polyIsLocReg_prod Finset.univ _ fun i _ => hM (σ i) i)

private lemma polyHasOrdGe_mono {ω : ℂ} {k₁ k₂ : ℤ} {p : Polynomial (RatFunc ℂ)}
    (hk : k₁ ≤ k₂) (hp : PolyHasOrdGe ω k₂ p) : PolyHasOrdGe ω k₁ p := fun m =>
  hasOrdGe_mono hk (hp m)

private lemma polyHasOrdGe_add {ω : ℂ} {k : ℤ} {p q : Polynomial (RatFunc ℂ)}
    (hp : PolyHasOrdGe ω k p) (hq : PolyHasOrdGe ω k q) : PolyHasOrdGe ω k (p + q) := fun m => by
  rw [coeff_add]; exact hasOrdGe_add (hp m) (hq m)

private lemma polyHasOrdGe_mul {ω : ℂ} {k l : ℤ} {p q : Polynomial (RatFunc ℂ)}
    (hp : PolyHasOrdGe ω k p) (hq : PolyHasOrdGe ω l q) :
    PolyHasOrdGe ω (k + l) (p * q) := fun m => by
  rw [coeff_mul]
  exact hasOrdGe_sum _ _ fun x _ => hasOrdGe_mul (hp x.1) (hq x.2)

private lemma polyHasOrdGe_C {ω : ℂ} {k : ℤ} {c : RatFunc ℂ} (hc : HasOrdGe ω k c) :
    PolyHasOrdGe ω k (C c) := fun m => by
  cases m with
  | zero => simpa using hc
  | succ m => simpa using hasOrdGe_of_zero ω k

private lemma polyHasOrdGe_sum {ι : Type*} {ω : ℂ} {k : ℤ} (s : Finset ι)
    (f : ι → Polynomial (RatFunc ℂ)) (hf : ∀ i ∈ s, PolyHasOrdGe ω k (f i)) :
    PolyHasOrdGe ω k (∑ i ∈ s, f i) := fun m => by
  rw [finsetSum_coeff]
  exact hasOrdGe_sum s _ fun i hi => hf i hi m

private lemma polyHasOrdGe_prod {ι : Type*} {ω : ℂ} (s : Finset ι) (k : ι → ℤ)
    (f : ι → Polynomial (RatFunc ℂ)) (hf : ∀ i ∈ s, PolyHasOrdGe ω (k i) (f i)) :
    PolyHasOrdGe ω (∑ i ∈ s, k i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [sum_empty, prod_empty, polyHasOrdGe_zero_iff]
    exact polyIsLocReg_one ω
  | insert i s hi ih =>
    rw [sum_insert hi, prod_insert hi]
    exact polyHasOrdGe_mul (hf i (mem_insert_self i s))
      (ih fun j hj => hf j (mem_insert_of_mem hj))

/-- Scaling rows and columns of a determinant over any commutative ring. -/
private lemma det_scale_rows_cols {R : Type*} [CommRing R] {n : ℕ}
    (α β : Fin n → R) (M : Matrix (Fin n) (Fin n) R) :
    Matrix.det (Matrix.of fun i j => α i * β j * M i j) =
      (∏ i : Fin n, α i) * (∏ j : Fin n, β j) * M.det := by
  rw [Matrix.det_apply, Matrix.det_apply, mul_sum]
  refine sum_congr rfl fun σ _ => ?_
  simp only [Matrix.of_apply]
  have hprod : ∏ i : Fin n, (α (σ i) * β i * M (σ i) i) =
      (∏ i : Fin n, α (σ i)) * (∏ i : Fin n, β i) * (∏ i : Fin n, M (σ i) i) := by
    rw [prod_mul_distrib, prod_mul_distrib]
  rw [hprod, Equiv.prod_comp σ α]
  rw [Units.smul_def, Units.smul_def, zsmul_eq_mul, zsmul_eq_mul]
  ring

/-- Multilinearity of determinant in a single column for a finite sum of column vectors. -/
private lemma det_updateCol_finset_sum {R : Type*} [CommRing R] {n : ℕ} {ι : Type*}
    (M : Matrix (Fin n) (Fin n) R) (j₀ : Fin n) (s : Finset ι) (v : ι → Fin n → R) :
    (M.updateCol j₀ (∑ a ∈ s, v a)).det = ∑ a ∈ s, (M.updateCol j₀ (v a)).det := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    rw [Matrix.det_apply]
    refine sum_eq_zero fun σ _ => ?_
    have hz : ∏ i : Fin n, (M.updateCol j₀ 0) (σ i) i = 0 :=
      prod_eq_zero (mem_univ j₀) (by simp)
    rw [hz, smul_zero]
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha, Matrix.det_updateCol_add, ih]

/-- Column-multilinearity determinant expansion for `N_reg + inv_u * ∑_{s ∈ S} u_s ⊗ v_s`. -/
private lemma polyHasOrdGe_det_add_low_rank {K : ℕ} {ω : ℂ}
    (Nreg : Matrix (Fin K) (Fin K) (Polynomial (RatFunc ℂ)))
    (hNreg : ∀ i j, PolyIsLocReg ω (Nreg i j))
    (S : Finset (Fin K))
    (U V : Fin K → Fin K → Polynomial (RatFunc ℂ))
    (hU : ∀ s ∈ S, ∀ i, PolyIsLocReg ω (U s i))
    (hV : ∀ s ∈ S, ∀ j, PolyIsLocReg ω (V s j)) :
    PolyHasOrdGe ω (-(S.card : ℤ))
      (Matrix.det (Matrix.of fun i j : Fin K =>
        Nreg i j + C ((locUnit ω)⁻¹) * ∑ s ∈ S, U s i * V s j)) := by
  classical
  let R := Polynomial (RatFunc ℂ)
  let colChoice (j : Fin K) (o : Option (Fin K)) (i : Fin K) : R :=
    match o with
    | none => Nreg i j
    | some s => C ((locUnit ω)⁻¹) * (U s i * V s j)
  let opts : Finset (Option (Fin K)) := insert none (S.image some)
  have hcol_eq : ∀ i j : Fin K,
      Nreg i j + C ((locUnit ω)⁻¹) * ∑ s ∈ S, U s i * V s j =
        ∑ o ∈ opts, colChoice j o i := by
    intro i j
    have hnone : (none : Option (Fin K)) ∉ S.image some := by simp
    rw [sum_insert hnone, sum_image (fun _ _ _ _ h => Option.some_injective _ h)]
    simp only [colChoice, mul_sum]
  let allF (T : Finset (Fin K)) : Finset (Fin K → Option (Fin K)) :=
    Fintype.piFinset fun j => if j ∈ T then opts else {none}
  have hexpand_all : ∀ (T : Finset (Fin K)) (M : Matrix (Fin K) (Fin K) R),
      (∀ i j, j ∈ T → M i j = ∑ o ∈ opts, colChoice j o i) →
      M.det = ∑ f ∈ allF T,
        Matrix.det (Matrix.of fun i j => if j ∈ T then colChoice j (f j) i else M i j) := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro M _
      have hall : allF ∅ = {fun _ => none} := by
        ext f
        simp only [allF, Fintype.mem_piFinset, Finset.notMem_empty, ↓reduceIte,
          mem_singleton]
        exact ⟨fun h => funext h, fun h j => congrFun h j⟩
      rw [hall, Finset.sum_singleton]
      simp; rfl
    | insert j₀ T hj₀ ih =>
      intro M hM
      have hcol_j₀ : (fun i => M i j₀) = ∑ o ∈ opts, (fun i => colChoice j₀ o i) := by
        funext i; rw [Finset.sum_apply]; exact hM i j₀ (mem_insert_self j₀ T)
      have hupd : M = M.updateCol j₀ (∑ o ∈ opts, fun i => colChoice j₀ o i) := by
        refine Matrix.ext fun i j => ?_
        by_cases hj : j = j₀
        · subst hj; rw [Matrix.updateCol_self, ← hcol_j₀]
        · rw [Matrix.updateCol_ne hj]
      rw [hupd, det_updateCol_finset_sum]
      have hstep : ∀ o ∈ opts,
          (M.updateCol j₀ (fun i => colChoice j₀ o i)).det =
            ∑ f ∈ allF T,
              Matrix.det (Matrix.of fun i j =>
                if j ∈ insert j₀ T then colChoice j (Function.update f j₀ o j) i else M i j) := by
        intro o _
        rw [ih (M.updateCol j₀ (fun i => colChoice j₀ o i)) (fun i j hj => by
          have hne : j ≠ j₀ := fun h => hj₀ (h ▸ hj)
          rw [Matrix.updateCol_ne hne]
          exact hM i j (mem_insert_of_mem hj))]
        refine sum_congr rfl fun f _ => ?_
        congr 1
        refine Matrix.ext fun i j => ?_
        by_cases hjT : j ∈ T
        · have hne : j ≠ j₀ := fun h => hj₀ (h ▸ hjT)
          simp [hjT, hne]
        · by_cases hj : j = j₀
          · subst hj; simp [hjT]
          · simp [hjT, hj]
      rw [sum_congr rfl hstep, ← Finset.sum_product']
      symm
      refine Finset.sum_bij' (fun f _ => (f j₀, Function.update f j₀ none))
        (fun p _ => Function.update p.2 j₀ p.1) ?_ ?_ ?_ ?_ ?_
      · intro f hf
        simp only [allF, Fintype.mem_piFinset] at hf
        rw [mem_product]
        refine ⟨by simpa using hf j₀, ?_⟩
        simp only [allF, Fintype.mem_piFinset]
        intro j
        by_cases hj : j = j₀
        · subst hj; simp [hj₀]
        · have := hf j
          simp only [mem_insert, hj, false_or] at this
          simpa [Function.update_of_ne hj] using this
      · intro p hp
        rw [mem_product] at hp
        simp only [allF, Fintype.mem_piFinset] at hp ⊢
        intro j
        by_cases hj : j = j₀
        · subst hj; simpa using hp.1
        · have := hp.2 j
          simp only [mem_insert, hj, false_or, Function.update_of_ne hj]
          exact this
      · intro f hf
        funext j
        by_cases hj : j = j₀
        · subst hj; simp
        · simp [Function.update_of_ne hj]
      · intro p hp
        rw [mem_product] at hp
        simp only [allF, Fintype.mem_piFinset] at hp
        refine Prod.ext (by simp) (funext fun j => ?_)
        by_cases hj : j = j₀
        · subst hj
          have := hp.2 j
          simp only [hj₀, ↓reduceIte, mem_singleton] at this
          simp [this]
        · simp [Function.update_of_ne hj]
      · intro f _
        congr 1
        refine Matrix.ext fun i j => ?_
        by_cases hj : j = j₀
        · subst hj; simp
        · simp [Matrix.updateCol_ne hj]
  let Mfull : Matrix (Fin K) (Fin K) R :=
    Matrix.of fun i j : Fin K => Nreg i j + C ((locUnit ω)⁻¹) * ∑ s ∈ S, U s i * V s j
  have hdet_eq : Mfull.det =
      ∑ f ∈ allF Finset.univ, Matrix.det (Matrix.of fun i j => colChoice j (f j) i) := by
    have h := hexpand_all Finset.univ Mfull (fun i j _ => hcol_eq i j)
    simpa [Mfull] using h
  change PolyHasOrdGe ω (-(S.card : ℤ)) Mfull.det
  rw [hdet_eq]
  refine polyHasOrdGe_sum (allF Finset.univ) _ fun f hf => ?_
  simp only [allF, Fintype.mem_piFinset, mem_univ, ↓reduceIte] at hf
  by_cases hdup : ∃ j₁ j₂ : Fin K, j₁ ≠ j₂ ∧ ∃ s : Fin K, f j₁ = some s ∧ f j₂ = some s
  · rcases hdup with ⟨j₁, j₂, hne, s, hj₁, hj₂⟩
    -- Pull out column scalars `β j` so columns `j₁` and `j₂` become identical (`U s`).
    let β : Fin K → R := fun j =>
      match f j with
      | none => 1
      | some t => C ((locUnit ω)⁻¹) * V t j
    let A : Matrix (Fin K) (Fin K) R := Matrix.of fun i j =>
      match f j with
      | none => Nreg i j
      | some t => U t i
    have hfac : (Matrix.of fun i j => colChoice j (f j) i) =
        Matrix.of fun i j => (1 : R) * β j * A i j := by
      refine Matrix.ext fun i j => ?_
      cases hfj : f j with
      | none => simp [colChoice, β, A, hfj]
      | some t => simp [colChoice, β, A, hfj]; ring
    rw [hfac, det_scale_rows_cols]
    have hA0 : A.det = 0 := by
      refine Matrix.det_zero_of_column_eq hne ?_
      intro i
      simp [A, hj₁, hj₂]
    rw [hA0, mul_zero]
    intro m; simp [hasOrdGe_of_zero]
  · push Not at hdup
    let T_some : Finset (Fin K) := Finset.univ.filter (fun j => (f j).isSome)
    have hcard : T_some.card ≤ S.card := by
      have hinj : ∀ j₁ ∈ T_some, ∀ j₂ ∈ T_some, f j₁ = f j₂ → j₁ = j₂ := by
        intro j₁ hj₁ j₂ hj₂ heq
        by_contra hne
        simp only [T_some, mem_filter, mem_univ, true_and] at hj₁
        cases hfj₁ : f j₁ with
        | none => simp [hfj₁] at hj₁
        | some s => exact hdup j₁ j₂ hne s hfj₁ (heq.symm.trans hfj₁)
      have hsub : T_some.image f ⊆ S.image some := by
        intro o ho
        rcases mem_image.mp ho with ⟨j, hj, rfl⟩
        simp only [T_some, mem_filter, mem_univ, true_and] at hj
        have hmem := hf j
        simp only [opts, mem_insert] at hmem
        rcases hmem with hnone | hsome
        · simp [hnone] at hj
        · exact hsome
      calc T_some.card = (T_some.image f).card := (card_image_of_injOn hinj).symm
        _ ≤ (S.image some).card := card_le_card hsub
        _ = S.card := Finset.card_image_of_injective S (Option.some_injective _)
    let β : Fin K → R := fun j =>
      if (f j).isSome then C ((locUnit ω)⁻¹) else 1
    let A : Matrix (Fin K) (Fin K) R := Matrix.of fun i j =>
      match f j with
      | none => Nreg i j
      | some t => U t i * V t j
    have hfac : (Matrix.of fun i j => colChoice j (f j) i) =
        Matrix.of fun i j => (1 : R) * β j * A i j := by
      refine Matrix.ext fun i j => ?_
      cases hfj : f j with
      | none => simp [colChoice, β, A, hfj]
      | some t => simp [colChoice, β, A, hfj]
    rw [hfac, det_scale_rows_cols, Finset.prod_const_one, one_mul]
    have hAreg : PolyIsLocReg ω A.det := by
      refine polyIsLocReg_det A fun i j => ?_
      have hmem := hf j
      simp only [opts, mem_insert, mem_image] at hmem
      cases hfj : f j with
      | none => simpa [A, hfj] using hNreg i j
      | some t =>
        have htS : t ∈ S := by
          rw [hfj] at hmem
          rcases hmem with h1 | ⟨s, hs, h2⟩
          · cases h1
          · exact Option.some_injective _ h2 ▸ hs
        simpa [A, hfj] using polyIsLocReg_mul (hU t htS i) (hV t htS j)
    have hβord : PolyHasOrdGe ω (-(T_some.card : ℤ)) (∏ j : Fin K, β j) := by
      have hprod : ∏ j : Fin K, β j = (C ((locUnit ω)⁻¹)) ^ T_some.card := by
        rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j => (f j).isSome)]
        have h1 : ∏ j ∈ T_some, β j = (C ((locUnit ω)⁻¹)) ^ T_some.card := by
          have : ∀ j ∈ T_some, β j = C ((locUnit ω)⁻¹) := by
            intro j hj; simp only [T_some, mem_filter] at hj; simp [β, hj.2]
          rw [prod_congr rfl this, prod_const]
        have h2 : ∏ j ∈ Finset.univ.filter (fun j => ¬(f j).isSome), β j = 1 := by
          refine prod_eq_one fun j hj => ?_
          simp only [mem_filter] at hj; simp [β, hj.2]
        rw [h1, h2, mul_one]
      rw [hprod, ← Polynomial.C_pow]
      refine polyHasOrdGe_C ?_
      have : ((locUnit ω)⁻¹) ^ T_some.card = (locUnit ω) ^ (-(T_some.card : ℤ)) := by
        rw [zpow_neg, zpow_natCast, inv_pow]
      rw [this]
      exact hasOrdGe_locUnit_zpow ω _
    have hmul := polyHasOrdGe_mul hβord ((polyHasOrdGe_zero_iff ω _).mpr hAreg)
    rw [add_zero] at hmul
    exact polyHasOrdGe_mono (by omega : -(S.card : ℤ) ≤ -(T_some.card : ℤ)) hmul

/-! ### Section 3.3: Local Regularity of Monic Division and `t = 0` Content `cK K` -/

private lemma polyIsLocReg_pow {ω : ℂ} {p : Polynomial (RatFunc ℂ)}
    (hp : PolyIsLocReg ω p) (n : ℕ) : PolyIsLocReg ω (p ^ n) := by
  induction n with
  | zero => simpa using polyIsLocReg_one ω
  | succ n ih => rw [pow_succ]; exact polyIsLocReg_mul ih hp

private lemma polyIsLocReg_X_pow (ω : ℂ) (n : ℕ) :
    PolyIsLocReg ω (X ^ n : Polynomial (RatFunc ℂ)) :=
  polyIsLocReg_pow (polyIsLocReg_X ω) n

/-- Monic division preserves coefficientwise local regularity at every `ω : ℂ`. -/
private lemma polyIsLocReg_divByMonic_and_mod {ω : ℂ} (D : Polynomial (RatFunc ℂ))
    (hD : D.Monic) (hDreg : PolyIsLocReg ω D) :
    ∀ (P : Polynomial (RatFunc ℂ)), PolyIsLocReg ω P →
      PolyIsLocReg ω (divByMonic P D) ∧ PolyIsLocReg ω (modByMonic P D) := by
  have hmain : ∀ n : ℕ, ∀ P : Polynomial (RatFunc ℂ), P.natDegree ≤ n → PolyIsLocReg ω P →
      PolyIsLocReg ω (divByMonic P D) ∧ PolyIsLocReg ω (modByMonic P D) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro P hdeg hPreg
      by_cases hP0 : P = 0
      · subst hP0
        simp only [zero_divByMonic, Polynomial.zero_modByMonic]
        exact ⟨polyIsLocReg_zero ω, polyIsLocReg_zero ω⟩
      · by_cases hlt : P.natDegree < D.natDegree
        · have huniq := div_modByMonic_unique 0 P hD
            ⟨by rw [mul_zero, add_zero], Polynomial.degree_lt_degree hlt⟩
          rw [huniq.1, huniq.2]
          exact ⟨polyIsLocReg_zero ω, hPreg⟩
        · have hle : D.natDegree ≤ P.natDegree := Nat.le_of_not_lt hlt
          let c : RatFunc ℂ := P.leadingCoeff
          let Q₁ : Polynomial (RatFunc ℂ) :=
            C c * X ^ (P.natDegree - D.natDegree)
          let P' : Polynomial (RatFunc ℂ) := P - Q₁ * D
          have hcreg : IsLocReg ω c := hPreg P.natDegree
          have hQ₁reg : PolyIsLocReg ω Q₁ :=
            polyIsLocReg_mul (polyIsLocReg_C hcreg) (polyIsLocReg_X_pow ω _)
          have hP'reg : PolyIsLocReg ω P' :=
            polyIsLocReg_sub hPreg (polyIsLocReg_mul hQ₁reg hDreg)
          by_cases hP'0 : P' = 0
          · have hPeq : P = Q₁ * D := sub_eq_zero.mp hP'0
            have hdeg0 : (0 : Polynomial (RatFunc ℂ)).degree < D.degree := by
              rw [degree_zero, degree_eq_natDegree hD.ne_zero]
              exact WithBot.bot_lt_coe _
            have hu := div_modByMonic_unique Q₁ 0 hD
              ⟨by rw [zero_add, mul_comm, ← hPeq], hdeg0⟩
            rw [hu.1, hu.2]
            exact ⟨hQ₁reg, polyIsLocReg_zero ω⟩
          · have hQ₁D_deg : (Q₁ * D).natDegree = P.natDegree := by
              have hcne : c ≠ 0 := leadingCoeff_ne_zero.mpr hP0
              have hQ₁ne : Q₁ ≠ 0 := by
                intro h
                have : Q₁.coeff (P.natDegree - D.natDegree) = 0 := by rw [h]; simp
                simp [Q₁] at this
                exact hcne this
              have hQ₁deg : Q₁.natDegree = P.natDegree - D.natDegree := by
                dsimp only [Q₁]
                rw [Polynomial.natDegree_C_mul hcne, natDegree_X_pow]
              rw [natDegree_mul hQ₁ne hD.ne_zero, hQ₁deg, Nat.sub_add_cancel hle]
            have hQ₁D_lc : (Q₁ * D).coeff P.natDegree = c := by
              have hcne : c ≠ 0 := leadingCoeff_ne_zero.mpr hP0
              have hQ₁lc : Q₁.leadingCoeff = c := by
                dsimp only [Q₁]
                rw [leadingCoeff_mul, Polynomial.leadingCoeff_C,
                  Polynomial.leadingCoeff_X_pow, mul_one]
              rw [← hQ₁D_deg, ← Polynomial.leadingCoeff, leadingCoeff_mul, hQ₁lc,
                hD.leadingCoeff, mul_one]
            have hP'lt : P'.natDegree < P.natDegree := by
              refine Polynomial.natDegree_lt_iff_degree_lt hP'0 |>.mpr ?_
              rw [Polynomial.degree_lt_iff_coeff_zero]
              intro m hm
              dsimp only [P']
              rw [coeff_sub]
              by_cases hmeq : m = P.natDegree
              · subst hmeq
                rw [hQ₁D_lc, ← Polynomial.leadingCoeff, sub_self]
              · have hgt : P.natDegree < m := lt_of_le_of_ne hm (Ne.symm hmeq)
                rw [coeff_eq_zero_of_natDegree_lt hgt,
                  coeff_eq_zero_of_natDegree_lt (hQ₁D_deg ▸ hgt), sub_self]
            have hih := ih P'.natDegree (lt_of_lt_of_le hP'lt hdeg) P' le_rfl hP'reg
            have huniq := div_modByMonic_unique
              (Q₁ + divByMonic P' D) (modByMonic P' D) hD
              ⟨by
                calc modByMonic P' D + D * (Q₁ + divByMonic P' D)
                    = (modByMonic P' D + D * divByMonic P' D) + Q₁ * D := by
                        ring
                  _ = P' + Q₁ * D := by rw [modByMonic_add_div P' D]
                  _ = P := by dsimp only [P']; ring,
                degree_modByMonic_lt P' hD⟩
            rw [huniq.1, huniq.2]
            exact ⟨polyIsLocReg_add hQ₁reg hih.1, hih.2⟩
  intro P hPreg
  exact hmain P.natDegree P le_rfl hPreg

private lemma polyIsLocReg_divByMonic {ω : ℂ} (P D : Polynomial (RatFunc ℂ))
    (hD : D.Monic) (hDreg : PolyIsLocReg ω D) (hPreg : PolyIsLocReg ω P) :
    PolyIsLocReg ω (divByMonic P D) :=
  (polyIsLocReg_divByMonic_and_mod D hD hDreg P hPreg).1

private lemma ratFunc_X_eq_algebraMap :
    (RatFunc.X : RatFunc ℂ) = algebraMap (Polynomial ℂ) (RatFunc ℂ) X := by
  exact (RatFunc.algebraMap_X).symm

private lemma isLocReg_ratFunc_X (ω : ℂ) : IsLocReg ω (RatFunc.X : RatFunc ℂ) := by
  rw [ratFunc_X_eq_algebraMap]
  exact isLocReg_algebraMap ω X

private lemma isLocReg_rNode (ω : ℂ) (a : ℕ) :
    IsLocReg ω (rNode (RatFunc.X : RatFunc ℂ) a) := by
  unfold rNode
  exact isLocReg_pow (isLocReg_ratFunc_X ω) _

private lemma polyIsLocReg_FPoly (ω : ℂ) (K : ℕ) :
    PolyIsLocReg ω (FPoly (RatFunc.X : RatFunc ℂ) K) := by
  unfold FPoly
  refine polyIsLocReg_prod Finset.univ _ fun a _ => ?_
  exact polyIsLocReg_sub (polyIsLocReg_X ω) (polyIsLocReg_C (isLocReg_rNode ω a.1))

private lemma locUnit_zero : locUnit (0 : ℂ) = (RatFunc.X : RatFunc ℂ) := by
  rw [locUnit_eq_algebraMap, map_zero, sub_zero, ← ratFunc_X_eq_algebraMap]

private lemma isLocReg_zero_muVal (j : ℕ) :
    IsLocReg (0 : ℂ) (muVal (RatFunc.X : RatFunc ℂ) j) := by
  unfold muVal
  split_ifs with hj
  · exact isLocReg_zero 0
  · refine ⟨C (j : ℂ) * X ^ j, 1 + X ^ (2 * j), ?_, ?_⟩
    · have h2j : 2 * j ≠ 0 := by omega
      simp [zero_pow h2j]
    · simp only [map_add, map_mul, map_one, map_pow, ← ratFunc_X_eq_algebraMap]
      have hC : algebraMap (Polynomial ℂ) (RatFunc ℂ) (C (j : ℂ)) = (j : RatFunc ℂ) := by
        rw [C_eq_natCast, map_natCast]
      rw [hC]

private lemma isLocReg_zero_SVal (N : ℕ) :
    IsLocReg (0 : ℂ) (SVal (RatFunc.X : RatFunc ℂ) N) := by
  unfold SVal
  refine isLocReg_sum (range N) _ fun j _ => ?_
  refine ⟨(-1 : Polynomial ℂ) ^ j * X ^ (2 * j + 1),
    (X ^ (2 * j + 1) - 1) ^ 2, ?_, ?_⟩
  · have hpos : 2 * j + 1 ≠ 0 := by omega
    simp [zero_pow hpos]
  · simp only [map_mul, map_pow, map_sub, map_neg, map_one, ← ratFunc_X_eq_algebraMap]

private lemma sum_two_min_succ_erase (K : ℕ) (a : Fin K) :
    (∑ b ∈ (Finset.univ : Finset (Fin K)).erase a, 2 * (min a.1 b.1 + 1)) +
      (a.1 + 1) ^ 2 + (a.1 + 1) = 2 * K * (a.1 + 1) := by
  have hfull : ∑ b : Fin K, 2 * (min a.1 b.1 + 1) =
      (∑ b ∈ (Finset.univ : Finset (Fin K)).erase a, 2 * (min a.1 b.1 + 1)) +
        2 * (a.1 + 1) := by
    rw [← add_sum_erase Finset.univ (fun b : Fin K => 2 * (min a.1 b.1 + 1))
      (mem_univ a)]
    simp [add_comm]
  set m := a.1 with hm_def
  have hrange : ∑ b : Fin K, 2 * (min m b.1 + 1) =
      ∑ b ∈ range K, 2 * (min m b + 1) := by
    rw [Fin.sum_univ_eq_sum_range (fun b => 2 * (min m b + 1)) K]
  have hmK : m ≤ K := le_of_lt a.2
  have hsplit : ∑ b ∈ range K, 2 * (min m b + 1) =
      (∑ b ∈ range m, 2 * (b + 1)) + (K - m) * (2 * (m + 1)) := by
    have hK : K = m + (K - m) := (Nat.add_sub_of_le hmK).symm
    conv_lhs => rw [hK]
    rw [sum_range_add]
    congr 1
    · refine sum_congr rfl fun b hb => ?_
      have hb' : b < m := mem_range.mp hb
      simp [min_eq_right (le_of_lt hb')]
    · calc ∑ x ∈ range (K - m), 2 * (min m (m + x) + 1)
          = ∑ _x ∈ range (K - m), 2 * (m + 1) := by
            refine sum_congr rfl fun x _ => ?_
            simp
        _ = (K - m) * (2 * (m + 1)) := by simp
  have htri : ∑ b ∈ range m, 2 * (b + 1) = m * (m + 1) := by
    clear hfull hrange hsplit hmK hm_def
    induction m with
    | zero => simp
    | succ r ih => rw [sum_range_succ, ih]; ring
  rw [hrange, hsplit, htri] at hfull
  zify [hmK] at hfull ⊢
  linarith

private lemma hasOrdGe_zero_rNode_div_FPoly_deriv (K : ℕ) (a : Fin K) (k : ℕ) :
    HasOrdGe (0 : ℂ)
      (((a.1 + 1 : ℤ) ^ 2 + (2 * (k : ℤ) - 2 * (K : ℤ) - 1) * (a.1 + 1 : ℤ)))
      (((rNode (RatFunc.X : RatFunc ℂ) a.1) ^ k /
        (FPoly (RatFunc.X : RatFunc ℂ) K).derivative.eval (rNode (RatFunc.X : RatFunc ℂ) a.1)) *
        ((-1 : RatFunc ℂ) ^ a.1 / rNode (RatFunc.X : RatFunc ℂ) a.1)) := by
  rw [FPoly_derivative_eval_rNode]
  let e : Fin K → ℕ := fun b => 2 * (min a.1 b.1 + 1)
  let uPoly : Fin K → Polynomial ℂ := fun b =>
    if b.1 < a.1 then X ^ (2 * (a.1 - b.1)) - 1
    else 1 - X ^ (2 * (b.1 - a.1))
  have hfac : ∀ b ∈ (Finset.univ : Finset (Fin K)).erase a,
      rNode (RatFunc.X : RatFunc ℂ) a.1 - rNode (RatFunc.X : RatFunc ℂ) b.1 =
        (locUnit (0 : ℂ)) ^ (e b) * algebraMap (Polynomial ℂ) (RatFunc ℂ) (uPoly b) := by
    intro b hb
    have hne : b ≠ a := (mem_erase.mp hb).1
    have hne' : b.1 ≠ a.1 := fun h => hne (Fin.ext h)
    unfold rNode e uPoly
    rw [locUnit_zero]
    by_cases hlt : b.1 < a.1
    · rw [if_pos hlt, min_eq_right (le_of_lt hlt)]
      simp only [map_sub, map_pow, map_one, ← ratFunc_X_eq_algebraMap]
      rw [mul_sub, mul_one, ← pow_add]
      have hexp : 2 * (b.1 + 1) + 2 * (a.1 - b.1) = 2 * (a.1 + 1) := by omega
      rw [hexp]
    · have hgt : a.1 < b.1 := lt_of_le_of_ne (Nat.le_of_not_lt hlt) (Ne.symm hne')
      rw [if_neg hlt, min_eq_left (le_of_lt hgt)]
      simp only [map_sub, map_pow, map_one, ← ratFunc_X_eq_algebraMap]
      rw [mul_sub, mul_one, ← pow_add]
      have hexp : 2 * (a.1 + 1) + 2 * (b.1 - a.1) = 2 * (b.1 + 1) := by omega
      rw [hexp]
  have huEval : ∀ b ∈ (Finset.univ : Finset (Fin K)).erase a, (uPoly b).eval 0 ≠ 0 := by
    intro b hb
    have hne : b ≠ a := (mem_erase.mp hb).1
    have hne' : b.1 ≠ a.1 := fun h => hne (Fin.ext h)
    dsimp only [uPoly]
    by_cases hlt : b.1 < a.1
    · rw [if_pos hlt]
      have hpos : 2 * (a.1 - b.1) ≠ 0 := by omega
      simp [zero_pow hpos]
    · rw [if_neg hlt]
      have hpos : 2 * (b.1 - a.1) ≠ 0 := by omega
      simp [zero_pow hpos]
  let M : ℕ := ∑ b ∈ (Finset.univ : Finset (Fin K)).erase a, e b
  let U : Polynomial ℂ := ∏ b ∈ (Finset.univ : Finset (Fin K)).erase a, uPoly b
  have hUeval : U.eval 0 ≠ 0 := by
    dsimp only [U]
    rw [eval_prod, prod_ne_zero_iff]
    exact huEval
  have hprod_eq : ∏ b ∈ (Finset.univ : Finset (Fin K)).erase a,
        (rNode (RatFunc.X : RatFunc ℂ) a.1 - rNode (RatFunc.X : RatFunc ℂ) b.1) =
      (locUnit (0 : ℂ)) ^ M * algebraMap (Polynomial ℂ) (RatFunc ℂ) U := by
    rw [prod_congr rfl hfac, prod_mul_distrib, prod_pow_eq_pow_sum, map_prod]
  rw [hprod_eq]
  have hlu : locUnit (0 : ℂ) ≠ 0 := locUnit_ne_zero 0
  have hUa : algebraMap (Polynomial ℂ) (RatFunc ℂ) U ≠ 0 := ratFunc_algebraMap_ne_zero_of_eval hUeval
  have hr : rNode (RatFunc.X : RatFunc ℂ) a.1 = (locUnit (0 : ℂ)) ^ (2 * (a.1 + 1)) := by
    unfold rNode; rw [locUnit_zero]
  have hexp_eq :
      ((a.1 + 1 : ℤ) ^ 2 + (2 * (k : ℤ) - 2 * (K : ℤ) - 1) * (a.1 + 1 : ℤ)) =
        ((2 * (a.1 + 1) * k : ℕ) : ℤ) - (M : ℤ) - ((2 * (a.1 + 1) : ℕ) : ℤ) := by
    have hM := sum_two_min_succ_erase K a
    have hM' : (M : ℤ) + ((a.1 + 1 : ℤ)) ^ 2 + (a.1 + 1 : ℤ) = 2 * (K : ℤ) * (a.1 + 1 : ℤ) := by
      exact_mod_cast hM
    push_cast
    linarith
  have hrew : ((rNode (RatFunc.X : RatFunc ℂ) a.1) ^ k /
        ((locUnit (0 : ℂ)) ^ M * algebraMap (Polynomial ℂ) (RatFunc ℂ) U)) *
        ((-1 : RatFunc ℂ) ^ a.1 / rNode (RatFunc.X : RatFunc ℂ) a.1) =
      (locUnit (0 : ℂ)) ^ (((2 * (a.1 + 1) * k : ℕ) : ℤ) - (M : ℤ) - ((2 * (a.1 + 1) : ℕ) : ℤ)) *
        ((-1 : RatFunc ℂ) ^ a.1 / algebraMap (Polynomial ℂ) (RatFunc ℂ) U) := by
    rw [hr, ← pow_mul, zpow_sub₀ hlu, zpow_sub₀ hlu, zpow_natCast, zpow_natCast, zpow_natCast]
    have h1 : (locUnit (0 : ℂ)) ^ M ≠ 0 := pow_ne_zero _ hlu
    have h2 : (locUnit (0 : ℂ)) ^ (2 * (a.1 + 1)) ≠ 0 := pow_ne_zero _ hlu
    field_simp [h1, h2, hUa]
  rw [hrew, hexp_eq]
  have hreg_tail : IsLocReg (0 : ℂ)
      ((-1 : RatFunc ℂ) ^ a.1 / algebraMap (Polynomial ℂ) (RatFunc ℂ) U) := by
    refine ⟨(-1 : Polynomial ℂ) ^ a.1, U, hUeval, ?_⟩
    simp only [map_pow, map_neg, map_one]
  simpa only [add_zero] using hasOrdGe_mul (hasOrdGe_locUnit_zpow 0 _)
    ((hasOrdGe_zero_iff 0 _).mpr hreg_tail)

private lemma wK_quad_bound (K k A : ℕ) (hA : 1 ≤ A) :
    -(((K - k) * (K - k + 1) : ℕ) : ℤ) ≤
      (A : ℤ) ^ 2 + (2 * (k : ℤ) - 2 * (K : ℤ) - 1) * (A : ℤ) := by
  by_cases hk : k < K
  · set d : ℕ := K - k
    have hd : (d : ℤ) = (K : ℤ) - (k : ℤ) := by omega
    have hident : (A : ℤ) ^ 2 + (2 * (k : ℤ) - 2 * (K : ℤ) - 1) * (A : ℤ) +
        (d : ℤ) * ((d : ℤ) + 1) = ((A : ℤ) - (d : ℤ)) * ((A : ℤ) - (d : ℤ) - 1) := by
      rw [hd]; ring
    have hnonneg : 0 ≤ ((A : ℤ) - (d : ℤ)) * ((A : ℤ) - (d : ℤ) - 1) := by
      rcases le_or_gt ((A : ℤ) - (d : ℤ)) 0 with h | h
      · nlinarith
      · have h1 : 1 ≤ (A : ℤ) - (d : ℤ) := by omega
        nlinarith
    have hcast : (((K - k) * (K - k + 1) : ℕ) : ℤ) = (d : ℤ) * ((d : ℤ) + 1) := by
      dsimp only [d]; push_cast; ring
    rw [hcast]
    linarith
  · have h0 : K - k = 0 := by omega
    rw [h0, zero_mul, Nat.cast_zero, neg_zero]
    have hkK : (K : ℤ) ≤ (k : ℤ) := by omega
    have hA1 : (1 : ℤ) ≤ (A : ℤ) := by omega
    nlinarith

private lemma wK_midpoint_convex (K x y : ℕ) :
    2 * ((K - (x + y)) * (K - (x + y) + 1)) ≤
      (K - 2 * x) * (K - 2 * x + 1) + (K - 2 * y) * (K - 2 * y + 1) := by
  set u := K - 2 * x
  set v := K - 2 * y
  set w := K - (x + y)
  have h2w : 2 * w ≤ u + v := by omega
  zify at h2w ⊢
  nlinarith [sq_nonneg ((u : ℤ) - (v : ℤ))]

private lemma polyHasOrdGe_zero_LPolyX_monomial (K k : ℕ) :
    PolyHasOrdGe (0 : ℂ) (-(((K - k) * (K - k + 1) : ℕ) : ℤ))
      (LPolyX K (Polynomial.X ^ k)) := by
  unfold LPolyX
  refine polyHasOrdGe_add ?_ ?_
  · have hqreg : PolyIsLocReg (0 : ℂ)
        (divByMonic (Polynomial.X ^ k) (FPoly (RatFunc.X : RatFunc ℂ) K)) :=
      polyIsLocReg_divByMonic _ _ (FPoly_monic _ K) (polyIsLocReg_FPoly 0 K) (polyIsLocReg_X_pow 0 k)
    have hsumreg : IsLocReg (0 : ℂ)
        ((divByMonic (Polynomial.X ^ k) (FPoly (RatFunc.X : RatFunc ℂ) K)).sum
          (fun j c => c * muVal (RatFunc.X : RatFunc ℂ) j)) := by
      rw [Polynomial.sum_def]
      refine isLocReg_sum _ _ fun j _ => isLocReg_mul (hqreg j) (isLocReg_zero_muVal j)
    exact polyHasOrdGe_mono (by omega : -(((K - k) * (K - k + 1) : ℕ) : ℤ) ≤ 0)
      (polyHasOrdGe_C ((hasOrdGe_zero_iff 0 _).mpr hsumreg))
  · refine polyHasOrdGe_sum Finset.univ _ fun a _ => ?_
    have heval : (Polynomial.X ^ k : Polynomial (RatFunc ℂ)).eval (rNode (RatFunc.X : RatFunc ℂ) a.1) =
        (rNode (RatFunc.X : RatFunc ℂ) a.1) ^ k := by simp
    rw [heval]
    have hord := hasOrdGe_mono (wK_quad_bound K k (a.1 + 1) (by omega))
      (hasOrdGe_zero_rNode_div_FPoly_deriv K a k)
    have hlin : PolyIsLocReg (0 : ℂ)
        (Polynomial.X - C (SVal (RatFunc.X : RatFunc ℂ) (a.1 + 1))) :=
      polyIsLocReg_sub (polyIsLocReg_X 0) (polyIsLocReg_C (isLocReg_zero_SVal (a.1 + 1)))
    simpa only [add_zero] using
      polyHasOrdGe_mul (polyHasOrdGe_C hord) ((polyHasOrdGe_zero_iff 0 _).mpr hlin)

/-- Main `t = 0` content theorem: every `X`-coefficient of `DeltaPolyC K` has order `≥ cK K` at `0`. -/
private lemma polyHasOrdGe_zero_DeltaPolyC (K : ℕ) :
    PolyHasOrdGe (0 : ℂ) (cK K : ℤ) (DeltaPolyC K) := by
  unfold DeltaPolyC
  have hdet_ord : PolyHasOrdGe (0 : ℂ)
      (-((∑ i ∈ range K, (K - 2 * i) * (K - 2 * i + 1) : ℕ) : ℤ))
      (Matrix.det (Matrix.of fun i j : Fin K => LPolyX K (X ^ (i.1 + j.1)))) := by
    rw [Matrix.det_apply]
    refine polyHasOrdGe_sum Finset.univ _ fun σ _ => ?_
    simp only [Matrix.of_apply]
    have hprod_ord : PolyHasOrdGe (0 : ℂ)
        (∑ i : Fin K, -(((K - ((σ i).1 + i.1)) * (K - ((σ i).1 + i.1) + 1) : ℕ) : ℤ))
        (∏ i : Fin K, LPolyX K (X ^ ((σ i).1 + i.1))) :=
      polyHasOrdGe_prod Finset.univ _ _ fun i _ =>
        polyHasOrdGe_zero_LPolyX_monomial K ((σ i).1 + i.1)
    have hsum_le : ∑ i : Fin K, (K - ((σ i).1 + i.1)) * (K - ((σ i).1 + i.1) + 1) ≤
        ∑ i ∈ range K, (K - 2 * i) * (K - 2 * i + 1) := by
      have h2 : 2 * ∑ i : Fin K, (K - ((σ i).1 + i.1)) * (K - ((σ i).1 + i.1) + 1) ≤
          2 * ∑ i : Fin K, (K - 2 * i.1) * (K - 2 * i.1 + 1) := by
        calc 2 * ∑ i : Fin K, (K - ((σ i).1 + i.1)) * (K - ((σ i).1 + i.1) + 1)
            = ∑ i : Fin K, 2 * ((K - ((σ i).1 + i.1)) * (K - ((σ i).1 + i.1) + 1)) := by
                rw [mul_sum]
          _ ≤ ∑ i : Fin K, ((K - 2 * (σ i).1) * (K - 2 * (σ i).1 + 1) +
                (K - 2 * i.1) * (K - 2 * i.1 + 1)) :=
              sum_le_sum fun i _ => wK_midpoint_convex K (σ i).1 i.1
          _ = (∑ i : Fin K, (K - 2 * (σ i).1) * (K - 2 * (σ i).1 + 1)) +
                ∑ i : Fin K, (K - 2 * i.1) * (K - 2 * i.1 + 1) := sum_add_distrib
          _ = (∑ i : Fin K, (K - 2 * i.1) * (K - 2 * i.1 + 1)) +
                ∑ i : Fin K, (K - 2 * i.1) * (K - 2 * i.1 + 1) := by
              rw [Equiv.sum_comp σ (fun j : Fin K => (K - 2 * j.1) * (K - 2 * j.1 + 1))]
          _ = 2 * ∑ i : Fin K, (K - 2 * i.1) * (K - 2 * i.1 + 1) := by ring
      have hfin : ∑ i : Fin K, (K - 2 * i.1) * (K - 2 * i.1 + 1) =
          ∑ i ∈ range K, (K - 2 * i) * (K - 2 * i + 1) :=
        Fin.sum_univ_eq_sum_range (fun i => (K - 2 * i) * (K - 2 * i + 1)) K
      omega
    have hmono : PolyHasOrdGe (0 : ℂ)
        (-((∑ i ∈ range K, (K - 2 * i) * (K - 2 * i + 1) : ℕ) : ℤ))
        (∏ i : Fin K, LPolyX K (X ^ ((σ i).1 + i.1))) := by
      refine polyHasOrdGe_mono ?_ hprod_ord
      rw [Finset.sum_neg_distrib, ← Nat.cast_sum]
      exact neg_le_neg (Nat.cast_le.mpr hsum_le)
    rw [Units.smul_def, zsmul_eq_mul]
    have hsign_reg : PolyIsLocReg (0 : ℂ) (((Equiv.Perm.sign σ : ℤ) : Polynomial (RatFunc ℂ))) := by
      rw [← C_eq_intCast]
      refine polyIsLocReg_C ?_
      have : ((Equiv.Perm.sign σ : ℤ) : RatFunc ℂ) =
          algebraMap (Polynomial ℂ) (RatFunc ℂ) (C ((Equiv.Perm.sign σ : ℤ) : ℂ)) := by
        rw [C_eq_intCast, map_intCast]
      rw [this]; exact isLocReg_algebraMap 0 _
    simpa only [zero_add] using
      polyHasOrdGe_mul ((polyHasOrdGe_zero_iff 0 _).mpr hsign_reg) hmono
  have hpre : HasOrdGe (0 : ℂ) ((K * K * (K + 1) : ℕ) : ℤ)
      ((-1 : RatFunc ℂ) ^ (K * K) * (RatFunc.X : RatFunc ℂ) ^ (K * K * (K + 1))) := by
    have hpow : (RatFunc.X : RatFunc ℂ) ^ (K * K * (K + 1)) =
        (locUnit (0 : ℂ)) ^ ((K * K * (K + 1) : ℕ) : ℤ) := by
      rw [locUnit_zero, zpow_natCast]
    rw [hpow]
    have hsign : IsLocReg (0 : ℂ) ((-1 : RatFunc ℂ) ^ (K * K)) := by
      refine isLocReg_pow (isLocReg_neg (isLocReg_one 0)) _
    simpa only [zero_add] using hasOrdGe_mul ((hasOrdGe_zero_iff 0 _).mpr hsign)
      (hasOrdGe_locUnit_zpow 0 _)
  have hmul := polyHasOrdGe_mul (polyHasOrdGe_C hpre) hdet_ord
  have hcK_eq : ((K * K * (K + 1) : ℕ) : ℤ) +
      (-((∑ i ∈ range K, (K - 2 * i) * (K - 2 * i + 1) : ℕ) : ℤ)) = (cK K : ℤ) := by
    have hle := sum_w_even_le K
    unfold cK
    have hsq : K ^ 2 * (K + 1) = K * K * (K + 1) := by ring
    rw [hsq] at hle ⊢
    zify [hle]
    ring
  rw [hcK_eq] at hmul
  exact hmul

/-! ### Section 3.4: Cyclotomic Pole Orders `rawE K d` at Primitive Roots of Unity -/

noncomputable def cCast (z : ℂ) : RatFunc ℂ :=
  algebraMap (Polynomial ℂ) (RatFunc ℂ) (C z)

private lemma isLocReg_cCast (ω z : ℂ) : IsLocReg ω (cCast z) :=
  isLocReg_algebraMap ω (C z)

private lemma locEval_cCast (ω z : ℂ) : locEval ω (cCast z) = z := by
  unfold cCast
  rw [locEval_algebraMap, eval_C]

private lemma locEval_ratFunc_X (ω : ℂ) : locEval ω (RatFunc.X : RatFunc ℂ) = ω := by
  rw [ratFunc_X_eq_algebraMap, locEval_algebraMap, eval_X]

private lemma locEval_one (ω : ℂ) : locEval ω (1 : RatFunc ℂ) = 1 := by
  have : (1 : RatFunc ℂ) = algebraMap (Polynomial ℂ) (RatFunc ℂ) 1 := by simp
  rw [this, locEval_algebraMap, eval_one]

private lemma locEval_zero (ω : ℂ) : locEval ω (0 : RatFunc ℂ) = 0 := by
  have : (0 : RatFunc ℂ) = algebraMap (Polynomial ℂ) (RatFunc ℂ) 0 := by simp
  rw [this, locEval_algebraMap, Polynomial.eval_zero]

private lemma locEval_rNode (ω : ℂ) (a : ℕ) :
    locEval ω (rNode (RatFunc.X : RatFunc ℂ) a) = ω ^ (2 * (a + 1)) := by
  unfold rNode
  rw [locEval_pow (isLocReg_ratFunc_X ω), locEval_ratFunc_X]

private lemma locEval_intCast (ω : ℂ) (n : ℤ) : locEval ω (n : RatFunc ℂ) = (n : ℂ) := by
  have : (n : RatFunc ℂ) = cCast (n : ℂ) := by
    unfold cCast; rw [C_eq_intCast, map_intCast]
  rw [this, locEval_cCast]

private lemma isLocReg_intCast (ω : ℂ) (n : ℤ) : IsLocReg ω (n : RatFunc ℂ) := by
  have : (n : RatFunc ℂ) = cCast (n : ℂ) := by
    unfold cCast; rw [C_eq_intCast, map_intCast]
  rw [this]; exact isLocReg_cCast ω _

private lemma locEval_det {K : ℕ} {ω : ℂ} (M : Matrix (Fin K) (Fin K) (RatFunc ℂ))
    (hM : ∀ i j, IsLocReg ω (M i j)) :
    IsLocReg ω M.det ∧ locEval ω M.det = (Matrix.of fun i j => locEval ω (M i j)).det := by
  have hterm : ∀ σ : Equiv.Perm (Fin K),
      IsLocReg ω (Equiv.Perm.sign σ • ∏ i : Fin K, M (σ i) i) ∧
      locEval ω (Equiv.Perm.sign σ • ∏ i : Fin K, M (σ i) i) =
        Equiv.Perm.sign σ • ∏ i : Fin K, locEval ω (M (σ i) i) := by
    intro σ
    rw [Units.smul_def, Units.smul_def, zsmul_eq_mul, zsmul_eq_mul]
    have hreg_p := isLocReg_prod Finset.univ (fun i => M (σ i) i) (fun i _ => hM (σ i) i)
    have hreg_s := isLocReg_intCast ω (Equiv.Perm.sign σ : ℤ)
    refine ⟨isLocReg_mul hreg_s hreg_p, ?_⟩
    rw [locEval_mul hreg_s hreg_p, locEval_intCast, locEval_prod Finset.univ _ (fun i _ => hM (σ i) i)]
  rw [Matrix.det_apply, Matrix.det_apply]
  refine ⟨isLocReg_sum Finset.univ _ (fun σ _ => (hterm σ).1), ?_⟩
  rw [locEval_sum Finset.univ _ (fun σ _ => (hterm σ).1)]
  refine sum_congr rfl fun σ _ => ?_
  simpa only [Matrix.of_apply] using (hterm σ).2

/-- Factorization `X^m - C (ω^m) = (X - C ω) * Q` with `Q.eval ω = m * ω^(m - 1)`. -/
private lemma poly_X_pow_sub_C_pow (ω : ℂ) (m : ℕ) (hm : 1 ≤ m) :
    ∃ Q : Polynomial ℂ,
      X ^ m - C (ω ^ m) = (X - C ω) * Q ∧
      Q.eval ω = (m : ℂ) * ω ^ (m - 1) := by
  refine ⟨∑ j ∈ range m, X ^ j * C (ω ^ (m - 1 - j)), ?_, ?_⟩
  · have hmul : (X - C ω) *
        ∑ j ∈ range m, X ^ j * C (ω ^ (m - 1 - j)) =
        X ^ m - C (ω ^ m) := by
      clear hm
      induction m with
      | zero => simp
      | succ n ih =>
        rw [sum_range_succ]
        have hshift : ∑ j ∈ range n, X ^ j * C (ω ^ (n - j)) =
            C ω * ∑ j ∈ range n, X ^ j * C (ω ^ (n - 1 - j)) := by
          rw [mul_sum]
          refine sum_congr rfl fun j hj => ?_
          have hj' : j < n := mem_range.mp hj
          have hexp : n - j = (n - 1 - j) + 1 := by omega
          rw [hexp, pow_succ, map_mul]
          ring
        have hsub0 : n + 1 - 1 - n = 0 := by omega
        have hsub : ∀ j ∈ range n, n + 1 - 1 - j = n - j := fun _ _ => rfl
        rw [sum_congr rfl (fun j hj => by rw [hsub j hj]), hsub0, pow_zero, map_one,
          mul_one, hshift, mul_add]
        have hrew : (X - C ω) *
            (C ω * ∑ j ∈ range n, X ^ j * C (ω ^ (n - 1 - j))) =
            C ω * ((X - C ω) *
              ∑ j ∈ range n, X ^ j * C (ω ^ (n - 1 - j))) := by ring
        rw [hrew, ih, pow_succ, pow_succ, map_mul]
        ring
    exact hmul.symm
  · rw [eval_finsetSum]
    calc ∑ j ∈ range m, (X ^ j * C (ω ^ (m - 1 - j))).eval ω
        = ∑ j ∈ range m, ω ^ (m - 1) := by
          refine sum_congr rfl fun j hj => ?_
          have hj' : j < m := mem_range.mp hj
          simp only [eval_mul, eval_pow, eval_X, eval_C,
            ← pow_add]
          have : j + (m - 1 - j) = m - 1 := by omega
          rw [this]
      _ = (m : ℂ) * ω ^ (m - 1) := by simp

private lemma hasOrdGe_neg_one_inv_X_pow_sub_C {ω : ℂ} (hω : ω ≠ 0) {m : ℕ} (hm : 1 ≤ m)
    (c : ℂ) : HasOrdGe ω (-1) (((RatFunc.X : RatFunc ℂ) ^ m - cCast c)⁻¹) := by
  by_cases hc : ω ^ m = c
  · rcases poly_X_pow_sub_C_pow ω m hm with ⟨Q, hQeq, hQeval⟩
    have hQne : Q.eval ω ≠ 0 := by
      rw [hQeval]
      exact mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (pow_ne_zero _ hω)
    have hfac : (RatFunc.X : RatFunc ℂ) ^ m - cCast c =
        locUnit ω * algebraMap (Polynomial ℂ) (RatFunc ℂ) Q := by
      rw [← hc]
      unfold cCast
      rw [ratFunc_X_eq_algebraMap, ← map_pow, ← map_sub, hQeq, map_mul, locUnit_eq_algebraMap]
    rw [hfac, mul_inv]
    have hlu : (locUnit ω)⁻¹ = (locUnit ω) ^ (-1 : ℤ) := by simp
    rw [hlu]
    simpa only [add_zero] using hasOrdGe_mul (hasOrdGe_locUnit_zpow ω (-1))
      ((hasOrdGe_zero_iff ω _).mpr (isLocReg_inv_algebraMap Q hQne))
  · have hreg : IsLocReg ω (((RatFunc.X : RatFunc ℂ) ^ m - cCast c)⁻¹) := by
      have hpoly : (RatFunc.X : RatFunc ℂ) ^ m - cCast c =
          algebraMap (Polynomial ℂ) (RatFunc ℂ) (X ^ m - C c) := by
        unfold cCast; rw [ratFunc_X_eq_algebraMap, ← map_pow, ← map_sub]
      rw [hpoly]
      refine isLocReg_inv_algebraMap _ ?_
      simp only [eval_sub, eval_pow, eval_X, eval_C]
      exact sub_ne_zero.mpr hc
    exact hasOrdGe_mono (by omega : (-1 : ℤ) ≤ 0) ((hasOrdGe_zero_iff ω _).mpr hreg)

private lemma primRoot_pow_two_eq_neg_one_imp {d j : ℕ} {ω : ℂ}
    (hω : IsPrimitiveRoot ω d) (h : ω ^ (2 * j) = -1) :
    d % 4 = 0 ∧ (d / 4) ∣ j := by
  have h4j : ω ^ (4 * j) = 1 := by
    have : 4 * j = (2 * j) * 2 := by ring
    rw [this, pow_mul, h]; norm_num
  have hd4 : d ∣ 4 * j := (hω.pow_eq_one_iff_dvd (4 * j)).mp h4j
  have hnd2 : ¬ d ∣ 2 * j := by
    intro hd2
    have h1 : ω ^ (2 * j) = 1 := (hω.pow_eq_one_iff_dvd (2 * j)).mpr hd2
    rw [h1] at h
    norm_num at h
  rcases hd4 with ⟨q, hq⟩
  have hqodd : q % 2 = 1 := by
    by_contra hqeven
    have hr : q = 2 * (q / 2) := by omega
    apply hnd2
    refine ⟨q / 2, ?_⟩
    nlinarith
  have hd4mod : d % 4 = 0 := by
    have hmod : (d * q) % 4 = 0 := by rw [← hq]; omega
    rw [Nat.mul_mod] at hmod
    have hq4 : q % 4 = 1 ∨ q % 4 = 3 := by omega
    have hd4lt : d % 4 < 4 := Nat.mod_lt d (by norm_num)
    rcases hq4 with hq1 | hq3
    · rw [hq1] at hmod; omega
    · rw [hq3] at hmod; omega
  have hd_eq : d = 4 * (d / 4) := by omega
  refine ⟨hd4mod, ⟨q, ?_⟩⟩
  nlinarith

private lemma isLocReg_primRoot_muVal_of_not_four_dvd {d : ℕ} (hd4 : d % 4 ≠ 0)
    {ω : ℂ} (hω : IsPrimitiveRoot ω d) (j : ℕ) :
    IsLocReg ω (muVal (RatFunc.X : RatFunc ℂ) j) := by
  unfold muVal
  split_ifs with hj
  · exact isLocReg_zero ω
  · refine ⟨C (j : ℂ) * X ^ j, 1 + X ^ (2 * j), ?_, ?_⟩
    · simp only [eval_add, eval_one, eval_pow, eval_X]
      intro h0
      have hneg : ω ^ (2 * j) = -1 := by linear_combination h0
      exact hd4 (primRoot_pow_two_eq_neg_one_imp hω hneg).1
    · simp only [map_add, map_mul, map_one, map_pow, ← ratFunc_X_eq_algebraMap]
      rw [C_eq_natCast, map_natCast]

private lemma isLocReg_primRoot_muVal_of_lt {d : ℕ} {ω : ℂ}
    (hω : IsPrimitiveRoot ω d) {j : ℕ} (hj : j < d / 4) :
    IsLocReg ω (muVal (RatFunc.X : RatFunc ℂ) j) := by
  unfold muVal
  split_ifs with hj0
  · exact isLocReg_zero ω
  · refine ⟨C (j : ℂ) * X ^ j, 1 + X ^ (2 * j), ?_, ?_⟩
    · simp only [eval_add, eval_one, eval_pow, eval_X]
      intro h0
      have hneg : ω ^ (2 * j) = -1 := by linear_combination h0
      have hdiv := (primRoot_pow_two_eq_neg_one_imp hω hneg).2
      have hle := Nat.le_of_dvd (by omega) hdiv
      omega
    · simp only [map_add, map_mul, map_one, map_pow, ← ratFunc_X_eq_algebraMap]
      rw [C_eq_natCast, map_natCast]

private lemma hasOrdGe_primRoot_muVal {d : ℕ} (hd : 1 ≤ d) {ω : ℂ}
    (hω : IsPrimitiveRoot ω d) (j : ℕ) :
    HasOrdGe ω (-1) (muVal (RatFunc.X : RatFunc ℂ) j) := by
  unfold muVal
  split_ifs with hj0
  · exact hasOrdGe_of_zero ω (-1)
  · have hω0 : ω ≠ 0 := hω.ne_zero (by omega)
    have hnum : IsLocReg ω ((j : RatFunc ℂ) * (RatFunc.X : RatFunc ℂ) ^ j) := by
      have hC : (j : RatFunc ℂ) = cCast (j : ℂ) := by
        unfold cCast; rw [C_eq_natCast, map_natCast]
      rw [hC]
      exact isLocReg_mul (isLocReg_cCast ω _) (isLocReg_pow (isLocReg_ratFunc_X ω) j)
    have hden : (1 + (RatFunc.X : RatFunc ℂ) ^ (2 * j)) =
        (RatFunc.X : RatFunc ℂ) ^ (2 * j) - cCast (-1 : ℂ) := by
      unfold cCast; simp; ring
    rw [div_eq_mul_inv, hden]
    simpa only [zero_add] using hasOrdGe_mul ((hasOrdGe_zero_iff ω _).mpr hnum)
      (hasOrdGe_neg_one_inv_X_pow_sub_C hω0 (by omega : 1 ≤ 2 * j) (-1 : ℂ))

private lemma isLocReg_primRoot_SVal_of_even {d : ℕ} (hdeven : d % 2 = 0)
    {ω : ℂ} (hω : IsPrimitiveRoot ω d) (N : ℕ) :
    IsLocReg ω (SVal (RatFunc.X : RatFunc ℂ) N) := by
  unfold SVal
  refine isLocReg_sum (range N) _ fun j _ => ?_
  refine ⟨(-1 : Polynomial ℂ) ^ j * X ^ (2 * j + 1),
    (X ^ (2 * j + 1) - 1) ^ 2, ?_, ?_⟩
  · simp only [eval_pow, eval_sub, eval_X, eval_one]
    refine pow_ne_zero 2 (sub_ne_zero.mpr ?_)
    intro h1
    have hdvd : d ∣ 2 * j + 1 := (hω.pow_eq_one_iff_dvd (2 * j + 1)).mp h1
    rcases hdvd with ⟨q, hq⟩
    have hd2 : d = 2 * (d / 2) := by omega
    have : 2 * j + 1 = 2 * ((d / 2) * q) := by nlinarith
    omega
  · simp only [map_mul, map_pow, map_sub, map_neg, map_one, ← ratFunc_X_eq_algebraMap]

private lemma isLocReg_primRoot_SVal_of_lt {d : ℕ} {ω : ℂ}
    (hω : IsPrimitiveRoot ω d) {N : ℕ} (hN : 2 * N < d) :
    IsLocReg ω (SVal (RatFunc.X : RatFunc ℂ) N) := by
  unfold SVal
  refine isLocReg_sum (range N) _ fun j hj => ?_
  have hj' : j < N := mem_range.mp hj
  refine ⟨(-1 : Polynomial ℂ) ^ j * X ^ (2 * j + 1),
    (X ^ (2 * j + 1) - 1) ^ 2, ?_, ?_⟩
  · simp only [eval_pow, eval_sub, eval_X, eval_one]
    refine pow_ne_zero 2 (sub_ne_zero.mpr ?_)
    intro h1
    have hdvd : d ∣ 2 * j + 1 := (hω.pow_eq_one_iff_dvd (2 * j + 1)).mp h1
    have hle := Nat.le_of_dvd (by omega) hdvd
    omega
  · simp only [map_mul, map_pow, map_sub, map_neg, map_one, ← ratFunc_X_eq_algebraMap]

private lemma hasOrdGe_primRoot_SVal {d : ℕ} (hd : 1 ≤ d) {ω : ℂ}
    (hω : IsPrimitiveRoot ω d) (N : ℕ) :
    HasOrdGe ω (-2) (SVal (RatFunc.X : RatFunc ℂ) N) := by
  unfold SVal
  have hω0 : ω ≠ 0 := hω.ne_zero (by omega)
  refine hasOrdGe_sum (range N) _ fun j _ => ?_
  have hnum : IsLocReg ω ((-1 : RatFunc ℂ) ^ j * (RatFunc.X : RatFunc ℂ) ^ (2 * j + 1)) :=
    isLocReg_mul (isLocReg_pow (isLocReg_neg (isLocReg_one ω)) j)
      (isLocReg_pow (isLocReg_ratFunc_X ω) _)
  have hinv : HasOrdGe ω (-1) (((RatFunc.X : RatFunc ℂ) ^ (2 * j + 1) - 1)⁻¹) := by
    have h1 : (1 : RatFunc ℂ) = cCast 1 := by unfold cCast; simp
    rw [h1]
    exact hasOrdGe_neg_one_inv_X_pow_sub_C hω0 (by omega) 1
  have hinv2 : HasOrdGe ω (-2) ((((RatFunc.X : RatFunc ℂ) ^ (2 * j + 1) - 1) ^ 2)⁻¹) := by
    rw [← inv_pow, sq]
    exact hasOrdGe_mul hinv hinv
  rw [div_eq_mul_inv]
  simpa only [zero_add] using hasOrdGe_mul ((hasOrdGe_zero_iff ω _).mpr hnum) hinv2

/-- Collision spacing `collH d = d / gcd d 2`: `d ∣ 2*m ↔ collH d ∣ m`. -/
def collH (d : ℕ) : ℕ := if d % 2 = 0 then d / 2 else d

private lemma collH_pos {d : ℕ} (hd : 1 ≤ d) : 1 ≤ collH d := by
  unfold collH; split_ifs <;> omega

private lemma dvd_two_mul_iff_collH_dvd {d : ℕ} (_hd : 1 ≤ d) (m : ℕ) :
    d ∣ 2 * m ↔ collH d ∣ m := by
  unfold collH
  split_ifs with heven
  · have hd2 : d = 2 * (d / 2) := by omega
    constructor
    · rintro ⟨q, hq⟩; refine ⟨q, ?_⟩; nlinarith
    · rintro ⟨q, hq⟩; refine ⟨q, ?_⟩; nlinarith
  · have hcop : Nat.Coprime d 2 := by
      rw [Nat.coprime_comm]
      exact Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
    exact hcop.dvd_mul_left

private lemma primRoot_rNode_eq_iff {d : ℕ} (hd : 1 ≤ d) {ω : ℂ} (hω : IsPrimitiveRoot ω d)
    (a b : ℕ) :
    ω ^ (2 * (a + 1)) = ω ^ (2 * (b + 1)) ↔ a % collH d = b % collH d := by
  have hω0 : ω ≠ 0 := hω.ne_zero (by omega)
  have hhh : 1 ≤ collH d := collH_pos hd
  have hcase : ∀ x y : ℕ, y ≤ x →
      (ω ^ (2 * (x + 1)) = ω ^ (2 * (y + 1)) ↔ x % collH d = y % collH d) := by
    intro x y hyx
    have hsplit : ω ^ (2 * (x + 1)) = ω ^ (2 * (y + 1)) * ω ^ (2 * (x - y)) := by
      rw [← pow_add]; congr 1; omega
    rw [hsplit]
    constructor
    · intro h
      have h1 : ω ^ (2 * (x - y)) = 1 :=
        mul_left_cancel₀ (pow_ne_zero _ hω0) (by simpa using h)
      have hdvd : collH d ∣ x - y :=
        (dvd_two_mul_iff_collH_dvd hd (x - y)).mp ((hω.pow_eq_one_iff_dvd _).mp h1)
      rcases hdvd with ⟨q, hq⟩
      have hx : x = y + collH d * q := by omega
      rw [hx, Nat.add_mul_mod_self_left]
    · intro hmod
      have hdvd : collH d ∣ x - y := by
        rw [Nat.dvd_iff_mod_eq_zero]
        have h1 : x = collH d * (x / collH d) + x % collH d := (Nat.div_add_mod x (collH d)).symm
        have h2 : y = collH d * (y / collH d) + y % collH d := (Nat.div_add_mod y (collH d)).symm
        have hdiv : y / collH d ≤ x / collH d := Nat.div_le_div_right hyx
        have hsub : x - y = collH d * (x / collH d - y / collH d) := by
          zify [hyx, hdiv] at h1 h2 ⊢; linarith
        rw [hsub, Nat.mul_mod_right]
      have hd2 : d ∣ 2 * (x - y) := (dvd_two_mul_iff_collH_dvd hd (x - y)).mpr hdvd
      have h1 : ω ^ (2 * (x - y)) = 1 := (hω.pow_eq_one_iff_dvd _).mpr hd2
      rw [h1, mul_one]
  rcases le_total b a with hba | hab
  · exact hcase a b hba
  · simpa only [eq_comm] using hcase b a hab

/-- Collision class and complement in `Fin K` modulo `h`. -/
def collClass (K h r : ℕ) : Finset (Fin K) :=
  Finset.univ.filter (fun b : Fin K => b.1 % h = r)

def collOther (K h r : ℕ) : Finset (Fin K) :=
  Finset.univ.filter (fun b : Fin K => b.1 % h ≠ r)

private lemma collClass_card_add_collOther_card (K h r : ℕ) :
    (collClass K h r).card + (collOther K h r).card = K := by
  have hdisj : Disjoint (collClass K h r) (collOther K h r) := by
    rw [disjoint_left]
    intro b hb1 hb2
    simp only [collClass, collOther, mem_filter] at hb1 hb2
    exact hb2.2 hb1.2
  have hunion : collClass K h r ∪ collOther K h r = Finset.univ := by
    ext b
    simp only [collClass, collOther, mem_union, mem_filter, mem_univ,
      true_and, iff_true]
    exact em _
  rw [← card_union_of_disjoint hdisj, hunion, card_univ, Fintype.card_fin]

private lemma collClass_card_eq (K h r : ℕ) (hh : 1 ≤ h) (hr : r < h) :
    (collClass K h r).card = if r < K % h then K / h + 1 else K / h := by
  let q := K / h
  let rem := K % h
  have hK : K = h * q + rem := (Nat.div_add_mod K h).symm
  have hrem : rem < h := Nat.mod_lt K (by omega)
  let m := if r < rem then q + 1 else q
  change (collClass K h r).card = m
  have hbij : (collClass K h r).card = (range m).card := by
    refine card_bij (fun b _ => b.1 / h) ?_ ?_ ?_
    · intro b hb
      simp only [collClass, mem_filter, mem_univ, true_and] at hb
      rw [mem_range]
      have hbK : b.1 < h * q + rem := hK ▸ b.2
      have hbmod : h * (b.1 / h) + r = b.1 := by
        have := Nat.div_add_mod b.1 h; omega
      dsimp only [m]
      split_ifs with hlt
      · by_contra hge
        push Not at hge
        have : h * (q + 1) ≤ h * (b.1 / h) := Nat.mul_le_mul_left h hge
        nlinarith
      · by_contra hge
        push Not at hge
        have : h * q ≤ h * (b.1 / h) := Nat.mul_le_mul_left h hge
        nlinarith
    · intro b₁ hb₁ b₂ hb₂ heq
      simp only [collClass, mem_filter, mem_univ, true_and] at hb₁ hb₂
      apply Fin.ext
      have h1 := Nat.div_add_mod b₁.1 h
      have h2 := Nat.div_add_mod b₂.1 h
      rw [hb₁, heq] at h1
      rw [hb₂] at h2
      omega
    · intro j hj
      rw [mem_range] at hj
      have hjK : h * j + r < K := by
        dsimp only [m] at hj
        split_ifs at hj with hlt
        · have : j ≤ q := by omega
          have : h * j ≤ h * q := Nat.mul_le_mul_left h this
          omega
        · have : j + 1 ≤ q := by omega
          have : h * (j + 1) ≤ h * q := Nat.mul_le_mul_left h this
          nlinarith
      refine ⟨⟨h * j + r, hjK⟩, ?_, ?_⟩
      · simp only [collClass, mem_filter, mem_univ, true_and]
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
      · simp only
        rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hr, add_zero]
  simpa using hbij

private lemma div_lt_collClass_card (K h : ℕ) (hh : 1 ≤ h) (i : Fin K) :
    i.1 / h < (collClass K h (i.1 % h)).card := by
  have hr : i.1 % h < h := Nat.mod_lt i.1 (by omega)
  rw [collClass_card_eq K h (i.1 % h) hh hr]
  have hi := Nat.div_add_mod i.1 h
  have hK := Nat.div_add_mod K h
  have hiK : i.1 < K := i.2
  split_ifs with hlt
  · by_contra hge
    push Not at hge
    have hmul : h * (K / h) + h ≤ h * (i.1 / h) := by
      have : h * (K / h + 1) ≤ h * (i.1 / h) := Nat.mul_le_mul_left h hge
      linarith
    have hrem : K % h < h := Nat.mod_lt K (by omega)
    omega
  · by_contra hge
    push Not at hge
    have hmul : h * (K / h) ≤ h * (i.1 / h) := Nat.mul_le_mul_left h hge
    omega

/-- Local collision basis polynomial `G_i` at root `ω` with spacing `h`. -/
noncomputable def collBasis (K h : ℕ) (ω : ℂ) (i : Fin K) : Polynomial (RatFunc ℂ) :=
  (∏ b ∈ collOther K h (i.1 % h), (X - C (rNode (RatFunc.X : RatFunc ℂ) b.1))) *
    (X - C (cCast (ω ^ (2 * (i.1 % h + 1))))) ^ (i.1 / h)

private lemma collBasis_natDegree (K h : ℕ) (ω : ℂ) (i : Fin K) :
    (collBasis K h ω i).natDegree = (collOther K h (i.1 % h)).card + i.1 / h := by
  unfold collBasis
  have h1 : (∏ b ∈ collOther K h (i.1 % h),
      (X - C (rNode (RatFunc.X : RatFunc ℂ) b.1))).Monic :=
    monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _
  have h2 : ((X - C (cCast (ω ^ (2 * (i.1 % h + 1))))) ^ (i.1 / h)).Monic :=
    (monic_X_sub_C _).pow _
  rw [natDegree_mul h1.ne_zero h2.ne_zero,
    natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _),
    Polynomial.natDegree_pow, natDegree_X_sub_C, mul_one]
  simp

private lemma collBasis_natDegree_lt (K h : ℕ) (hh : 1 ≤ h) (ω : ℂ) (i : Fin K) :
    (collBasis K h ω i).natDegree < K := by
  rw [collBasis_natDegree]
  have hsum := collClass_card_add_collOther_card K h (i.1 % h)
  have hlt := div_lt_collClass_card K h hh i
  omega

private lemma collBasis_polyIsLocReg (K h : ℕ) (ω : ℂ) (i : Fin K) :
    PolyIsLocReg ω (collBasis K h ω i) := by
  unfold collBasis
  refine polyIsLocReg_mul ?_ ?_
  · refine polyIsLocReg_prod _ _ fun b _ => ?_
    exact polyIsLocReg_sub (polyIsLocReg_X ω) (polyIsLocReg_C (isLocReg_rNode ω b.1))
  · exact polyIsLocReg_pow
      (polyIsLocReg_sub (polyIsLocReg_X ω) (polyIsLocReg_C (isLocReg_cCast ω _))) _

/-- Coefficientwise local evaluation of a locally regular `Polynomial (RatFunc ℂ)` into `Polynomial ℂ`. -/
noncomputable def polyLocEval (ω : ℂ) (P : Polynomial (RatFunc ℂ)) : Polynomial ℂ :=
  ∑ j ∈ range (P.natDegree + 1), C (locEval ω (P.coeff j)) * X ^ j

private lemma polyLocEval_coeff (ω : ℂ) (P : Polynomial (RatFunc ℂ)) (m : ℕ) :
    (polyLocEval ω P).coeff m = locEval ω (P.coeff m) := by
  unfold polyLocEval
  rw [finsetSum_coeff]
  by_cases hm : m < P.natDegree + 1
  · rw [sum_eq_single m]
    · simp
    · intro j _ hjm
      simp [coeff_C_mul, coeff_X_pow, Ne.symm hjm]
    · intro hm'; exact absurd (mem_range.mpr hm) hm'
  · rw [sum_eq_zero]
    · have h0 : P.coeff m = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
      rw [h0, locEval_zero]
    · intro j hj
      have hj' : j < P.natDegree + 1 := mem_range.mp hj
      have hne : m ≠ j := by omega
      simp [coeff_C_mul, coeff_X_pow, hne]

private lemma polyLocEval_eq_of_coeff {ω : ℂ} (P : Polynomial (RatFunc ℂ)) (Q : Polynomial ℂ)
    (h : ∀ m, Q.coeff m = locEval ω (P.coeff m)) :
    polyLocEval ω P = Q := by
  ext m; rw [polyLocEval_coeff, h m]

private lemma polyLocEval_X_sub_C {ω : ℂ} {c : RatFunc ℂ} (hc : IsLocReg ω c) :
    polyLocEval ω (X - C c) = X - C (locEval ω c) := by
  refine polyLocEval_eq_of_coeff _ _ fun m => ?_
  by_cases hm0 : m = 0
  · subst hm0
    simp only [coeff_sub, Polynomial.coeff_X_zero, Polynomial.coeff_C_zero, zero_sub]
    have hsub := locEval_sub (isLocReg_zero ω) hc
    simpa [locEval_zero] using hsub.symm
  · by_cases hm1 : m = 1
    · subst hm1
      simp only [coeff_sub, Polynomial.coeff_X_one, coeff_C, if_neg one_ne_zero,
        sub_zero, locEval_one]
    · simp only [coeff_sub, coeff_X, coeff_C,
        if_neg (Ne.symm hm1), if_neg hm0, sub_self, locEval_zero]

private lemma polyLocEval_mul {ω : ℂ} {P Q : Polynomial (RatFunc ℂ)}
    (hP : PolyIsLocReg ω P) (hQ : PolyIsLocReg ω Q) :
    polyLocEval ω (P * Q) = polyLocEval ω P * polyLocEval ω Q := by
  refine polyLocEval_eq_of_coeff _ _ fun m => ?_
  rw [coeff_mul, coeff_mul,
    locEval_sum _ _ fun p _ => isLocReg_mul (hP p.1) (hQ p.2)]
  refine sum_congr rfl fun p _ => ?_
  rw [polyLocEval_coeff, polyLocEval_coeff, locEval_mul (hP p.1) (hQ p.2)]

private lemma polyLocEval_pow {ω : ℂ} {P : Polynomial (RatFunc ℂ)} (hP : PolyIsLocReg ω P) (n : ℕ) :
    polyLocEval ω (P ^ n) = (polyLocEval ω P) ^ n := by
  induction n with
  | zero =>
    refine polyLocEval_eq_of_coeff _ _ fun m => ?_
    cases m with
    | zero => simp [locEval_one]
    | succ k => simp [coeff_one, locEval_zero]
  | succ n ih =>
    rw [pow_succ, pow_succ, polyLocEval_mul (polyIsLocReg_pow hP n) hP, ih]

private lemma polyLocEval_prod {ι : Type*} {ω : ℂ} (s : Finset ι)
    (f : ι → Polynomial (RatFunc ℂ)) (hf : ∀ i ∈ s, PolyIsLocReg ω (f i)) :
    polyLocEval ω (∏ i ∈ s, f i) = ∏ i ∈ s, polyLocEval ω (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine polyLocEval_eq_of_coeff _ _ fun m => ?_
    cases m with
    | zero => simp [locEval_one]
    | succ k => simp [coeff_one, locEval_zero]
  | insert i s hi ih =>
    rw [prod_insert hi, prod_insert hi,
      polyLocEval_mul (hf i (mem_insert_self i s))
        (polyIsLocReg_prod s f fun j hj => hf j (mem_insert_of_mem hj)),
      ih fun j hj => hf j (mem_insert_of_mem hj)]

private lemma polyLocEval_collBasis (K h : ℕ) (ω : ℂ) (i : Fin K) :
    polyLocEval ω (collBasis K h ω i) =
      (∏ b ∈ collOther K h (i.1 % h), (X - C (ω ^ (2 * (b.1 + 1))))) *
        (X - C (ω ^ (2 * (i.1 % h + 1)))) ^ (i.1 / h) := by
  unfold collBasis
  have hreg1 : PolyIsLocReg ω
      (∏ b ∈ collOther K h (i.1 % h), (X - C (rNode (RatFunc.X : RatFunc ℂ) b.1))) :=
    polyIsLocReg_prod _ _ fun b _ =>
      polyIsLocReg_sub (polyIsLocReg_X ω) (polyIsLocReg_C (isLocReg_rNode ω b.1))
  have hreg2 : PolyIsLocReg ω
      ((X - C (cCast (ω ^ (2 * (i.1 % h + 1))))) ^ (i.1 / h)) :=
    polyIsLocReg_pow (polyIsLocReg_sub (polyIsLocReg_X ω) (polyIsLocReg_C (isLocReg_cCast ω _))) _
  rw [polyLocEval_mul hreg1 hreg2,
    polyLocEval_prod _ _ (fun b _ =>
      polyIsLocReg_sub (polyIsLocReg_X ω) (polyIsLocReg_C (isLocReg_rNode ω b.1))),
    polyLocEval_pow (polyIsLocReg_sub (polyIsLocReg_X ω) (polyIsLocReg_C (isLocReg_cCast ω _)))]
  congr 1
  · refine prod_congr rfl fun b _ => ?_
    rw [polyLocEval_X_sub_C (isLocReg_rNode ω b.1), locEval_rNode]
  · rw [polyLocEval_X_sub_C (isLocReg_cCast ω _), locEval_cCast]

/-- Basis change matrix `collMatrix K h ω` for `collBasis K h ω`. -/
noncomputable def collMatrix (K h : ℕ) (ω : ℂ) : Matrix (Fin K) (Fin K) (RatFunc ℂ) :=
  Matrix.of fun i k => (collBasis K h ω i).coeff k.1

private lemma collBasis_eq_sum_collMatrix (K h : ℕ) (hh : 1 ≤ h) (ω : ℂ) (i : Fin K) :
    collBasis K h ω i =
      ∑ k : Fin K, C (collMatrix K h ω i k) * X ^ k.1 := by
  ext m
  rw [finsetSum_coeff]
  by_cases hm : m < K
  · rw [sum_eq_single (⟨m, hm⟩ : Fin K)]
    · simp [collMatrix]
    · intro k _ hk
      have hne : k.1 ≠ m := fun h => hk (Fin.ext h)
      simp [coeff_C_mul, coeff_X_pow, Ne.symm hne]
    · intro h'; exact absurd (mem_univ _) h'
  · rw [sum_eq_zero]
    · exact coeff_eq_zero_of_natDegree_lt
        (lt_of_lt_of_le (collBasis_natDegree_lt K h hh ω i) (Nat.le_of_not_lt hm))
    · intro k _
      have hne : m ≠ k.1 := by omega
      simp [coeff_C_mul, coeff_X_pow, hne]

/-- The collision basis determinant is a local unit at a primitive `d`-th root `ω` (`h = collH d`). -/
private lemma collMatrix_det_unit (K d : ℕ) (hd : 1 ≤ d) {ω : ℂ} (hω : IsPrimitiveRoot ω d) :
    IsLocReg ω (collMatrix K (collH d) ω).det ∧
      locEval ω (collMatrix K (collH d) ω).det ≠ 0 := by
  set h := collH d
  have hh : 1 ≤ h := collH_pos hd
  have hMreg : ∀ i k : Fin K, IsLocReg ω (collMatrix K h ω i k) :=
    fun i k => collBasis_polyIsLocReg K h ω i k.1
  have hdet := locEval_det (collMatrix K h ω) hMreg
  refine ⟨hdet.1, ?_⟩
  rw [hdet.2]
  let A : Matrix (Fin K) (Fin K) ℂ := Matrix.of fun i k => locEval ω (collMatrix K h ω i k)
  change A.det ≠ 0
  intro hdet0
  have hker : ∃ v : Fin K → ℂ, v ≠ 0 ∧ A.transpose.mulVec v = 0 :=
    Matrix.exists_mulVec_eq_zero_iff.mpr (by rw [Matrix.det_transpose]; exact hdet0)
  rcases hker with ⟨v, hv_ne, hv_mul⟩
  -- `∑ i, C (v i) * polyLocEval ω (collBasis i) = 0` in `Polynomial ℂ`.
  have hsum0 : ∑ i : Fin K, Polynomial.C (v i) * polyLocEval ω (collBasis K h ω i) = 0 := by
    ext m
    rw [finsetSum_coeff, coeff_zero]
    by_cases hm : m < K
    · have hrow := congrFun hv_mul ⟨m, hm⟩
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply] at hrow
      simpa only [coeff_C_mul, polyLocEval_coeff, A, Matrix.of_apply, collMatrix,
        mul_comm (v _)] using hrow
    · refine sum_eq_zero fun i _ => ?_
      rw [coeff_C_mul, polyLocEval_coeff]
      have hc0 : (collBasis K h ω i).coeff m = 0 :=
        coeff_eq_zero_of_natDegree_lt
          (lt_of_lt_of_le (collBasis_natDegree_lt K h hh ω i) (Nat.le_of_not_lt hm))
      rw [hc0, locEval_zero, mul_zero]
  -- Pick some `i₁` with `v i₁ ≠ 0`, fix its class `r = i₁.1 % h`, and pick `i₀ ∈ I r` minimizing `i.1 / h`.
  have hex : ∃ i : Fin K, v i ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hv_ne (funext hall)
  rcases hex with ⟨i₁, hi₁⟩
  set r := i₁.1 % h
  let S_r : Finset (Fin K) := (collClass K h r).filter (fun i => v i ≠ 0)
  have hSr_ne : S_r.Nonempty := ⟨i₁, by simp [S_r, collClass, r, hi₁]⟩
  obtain ⟨i₀, hi₀_mem, hi₀_min⟩ := Finset.exists_min_image S_r (fun i => i.1 / h) hSr_ne
  simp only [S_r, collClass, mem_filter, mem_univ, true_and] at hi₀_mem
  set ρ : ℂ := ω ^ (2 * (r + 1))
  set j₀ : ℕ := i₀.1 / h
  -- Every `i ≠ i₀` has `(X - C ρ)^(j₀ + 1) ∣ C (v i) * polyLocEval ω (collBasis K h ω i)`.
  have hdvd_other : ∀ i : Fin K, i ≠ i₀ →
      (Polynomial.X - Polynomial.C ρ) ^ (j₀ + 1) ∣
        Polynomial.C (v i) * polyLocEval ω (collBasis K h ω i) := by
    intro i hne
    rw [polyLocEval_collBasis]
    by_cases hsame : i.1 % h = r
    · by_cases hvi : v i = 0
      · simp [hvi]
      · have hi_mem : i ∈ S_r := by simp [S_r, collClass, hsame, hvi]
        have hle : j₀ ≤ i.1 / h := hi₀_min i hi_mem
        have hlt : j₀ < i.1 / h := by
          refine lt_of_le_of_ne hle ?_
          intro heq
          apply hne
          apply Fin.ext
          have h1 := Nat.div_add_mod i.1 h
          have h2 := Nat.div_add_mod i₀.1 h
          rw [← heq, hsame] at h1
          rw [hi₀_mem.1] at h2
          dsimp only [j₀] at h1
          omega
        have hpow : (Polynomial.X - Polynomial.C ρ) ^ (j₀ + 1) ∣
            (Polynomial.X - Polynomial.C (ω ^ (2 * (i.1 % h + 1)))) ^ (i.1 / h) := by
          rw [hsame]
          exact pow_dvd_pow _ hlt
        exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hpow _) _
    · -- `i.1 % h ≠ r`, so `collClass K h r ⊆ collOther K h (i.1 % h)`!
      have hsub : collClass K h r ⊆ collOther K h (i.1 % h) := by
        intro b hb
        simp only [collClass, collOther, mem_filter, mem_univ, true_and] at hb ⊢
        omega
      have hprod_dvd : (∏ b ∈ collClass K h r,
            (Polynomial.X - Polynomial.C (ω ^ (2 * (b.1 + 1))))) ∣
          ∏ b ∈ collOther K h (i.1 % h),
            (Polynomial.X - Polynomial.C (ω ^ (2 * (b.1 + 1)))) :=
        Finset.prod_dvd_prod_of_subset _ _ _ hsub
      have hconst : ∏ b ∈ collClass K h r, (Polynomial.X - Polynomial.C (ω ^ (2 * (b.1 + 1)))) =
          (Polynomial.X - Polynomial.C ρ) ^ (collClass K h r).card := by
        calc ∏ b ∈ collClass K h r, (Polynomial.X - Polynomial.C (ω ^ (2 * (b.1 + 1))))
            = ∏ _b ∈ collClass K h r, (Polynomial.X - Polynomial.C ρ) := by
              refine prod_congr rfl fun b hb => ?_
              simp only [collClass, mem_filter, mem_univ, true_and] at hb
              have heq : ω ^ (2 * (b.1 + 1)) = ω ^ (2 * (r + 1)) := by
                rw [primRoot_rNode_eq_iff hd hω, hb, Nat.mod_eq_of_lt (Nat.mod_lt i₁.1 (by omega))]
              rw [heq]
          _ = (Polynomial.X - Polynomial.C ρ) ^ (collClass K h r).card := prod_const _
      have hj0_lt : j₀ + 1 ≤ (collClass K h r).card := by
        have := div_lt_collClass_card K h hh i₀
        rw [hi₀_mem.1] at this
        omega
      have hpow : (Polynomial.X - Polynomial.C ρ) ^ (j₀ + 1) ∣
          ∏ b ∈ collOther K h (i.1 % h), (Polynomial.X - Polynomial.C (ω ^ (2 * (b.1 + 1)))) :=
        dvd_trans (pow_dvd_pow _ hj0_lt) (hconst ▸ hprod_dvd)
      exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hpow _) _
  -- Hence `(X - C ρ)^(j₀ + 1)` divides the `i₀` term as well!
  have hi₀_eq : Polynomial.C (v i₀) * polyLocEval ω (collBasis K h ω i₀) =
      -(∑ i ∈ Finset.univ.erase i₀, Polynomial.C (v i) * polyLocEval ω (collBasis K h ω i)) := by
    have hsplit := add_sum_erase Finset.univ
      (fun i : Fin K => Polynomial.C (v i) * polyLocEval ω (collBasis K h ω i)) (mem_univ i₀)
    rw [hsum0] at hsplit
    exact eq_neg_of_add_eq_zero_left hsplit
  have hdvd_i₀ : (Polynomial.X - Polynomial.C ρ) ^ (j₀ + 1) ∣
      Polynomial.C (v i₀) * polyLocEval ω (collBasis K h ω i₀) := by
    rw [hi₀_eq]
    exact dvd_neg.mpr (Finset.dvd_sum fun i hi => hdvd_other i (mem_erase.mp hi).1)
  rw [polyLocEval_collBasis, hi₀_mem.1] at hdvd_i₀
  have hdvd_cancel : (Polynomial.X - Polynomial.C ρ) ∣
      Polynomial.C (v i₀) *
        ∏ b ∈ collOther K h r, (Polynomial.X - Polynomial.C (ω ^ (2 * (b.1 + 1)))) := by
    rw [pow_succ, ← mul_assoc] at hdvd_i₀
    rcases hdvd_i₀ with ⟨q, hq⟩
    refine ⟨q, ?_⟩
    have hrew : (Polynomial.X - Polynomial.C ρ) ^ j₀ *
          (Polynomial.C (v i₀) *
            ∏ b ∈ collOther K h r, (Polynomial.X - Polynomial.C (ω ^ (2 * (b.1 + 1))))) =
        (Polynomial.X - Polynomial.C ρ) ^ j₀ * ((Polynomial.X - Polynomial.C ρ) * q) := by
      calc (Polynomial.X - Polynomial.C ρ) ^ j₀ *
            (Polynomial.C (v i₀) *
              ∏ b ∈ collOther K h r, (Polynomial.X - Polynomial.C (ω ^ (2 * (b.1 + 1)))))
          = Polynomial.C (v i₀) *
              (∏ b ∈ collOther K h r, (Polynomial.X - Polynomial.C (ω ^ (2 * (b.1 + 1))))) *
              (Polynomial.X - Polynomial.C ρ) ^ j₀ := by ring
        _ = (Polynomial.X - Polynomial.C ρ) ^ j₀ * (Polynomial.X - Polynomial.C ρ) * q := hq
        _ = (Polynomial.X - Polynomial.C ρ) ^ j₀ * ((Polynomial.X - Polynomial.C ρ) * q) := by ring
    exact mul_left_cancel₀ (pow_ne_zero j₀ (X_sub_C_ne_zero ρ)) hrew
  have heval0 : (Polynomial.C (v i₀) *
      ∏ b ∈ collOther K h r, (Polynomial.X - Polynomial.C (ω ^ (2 * (b.1 + 1))))).eval ρ = 0 := by
    rcases hdvd_cancel with ⟨q, hq⟩
    rw [hq, eval_mul, eval_sub, eval_X, eval_C,
      sub_self, zero_mul]
  rw [eval_mul, eval_C, eval_prod] at heval0
  have hprod_ne : ∏ b ∈ collOther K h r,
      (Polynomial.X - Polynomial.C (ω ^ (2 * (b.1 + 1)))).eval ρ ≠ 0 := by
    rw [prod_ne_zero_iff]
    intro b hb
    simp only [collOther, mem_filter, mem_univ, true_and] at hb
    simp only [eval_sub, eval_X, eval_C]
    refine sub_ne_zero.mpr ?_
    intro heq
    have hmod := (primRoot_rNode_eq_iff hd hω r b.1).mp heq
    rw [Nat.mod_eq_of_lt (Nat.mod_lt i₁.1 (by omega))] at hmod
    exact hb hmod.symm
  exact mul_ne_zero hi₀_mem.2 hprod_ne heval0

/-! ### Section 3.4b: Combinatorial Weight Sums and Main Cyclotomic Pole Order Bound -/

private lemma sum_odd_weights (m : ℕ) :
    ∑ j ∈ range m, (((m + 1) / 2 - j) + ((m + 2) / 2 - j)) = fExp m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    match m with
    | 0 => simp [fExp]
    | 1 => simp [fExp]
    | 2 => simp [fExp, sum_range_succ]
    | m + 3 =>
      rw [sum_range_succ']
      have hshift : ∑ j ∈ range (m + 2),
            (((m + 3 + 1) / 2 - (j + 1)) + ((m + 3 + 2) / 2 - (j + 1))) =
          ∑ j ∈ range (m + 2),
            (((m + 1 + 1) / 2 - j) + ((m + 1 + 2) / 2 - j)) := by
        refine sum_congr rfl fun j _ => ?_
        omega
      rw [hshift, sum_range_succ]
      have hlast : ((m + 1 + 1) / 2 - (m + 1)) + ((m + 1 + 2) / 2 - (m + 1)) = 0 := by omega
      rw [hlast, add_zero, ih (m + 1) (by omega)]
      unfold fExp
      have h1 : m + 3 ≠ 0 := by omega
      have h2 : m + 1 ≠ 0 := by omega
      simp only [h1, h2, ↓reduceIte]
      have hsq : (m + 3 + 2) ^ 2 = (m + 1 + 2) ^ 2 + 4 * (m + 4) := by ring
      omega

private lemma sum_even_weights (m : ℕ) :
    ∑ j ∈ range m, ((m / 2 - j) + ((m - 1) / 2 - j)) = m ^ 2 / 4 := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    match m with
    | 0 => simp
    | 1 => simp
    | m + 2 =>
      rw [sum_range_succ']
      have hshift : ∑ j ∈ range (m + 1),
            (((m + 2) / 2 - (j + 1)) + ((m + 2 - 1) / 2 - (j + 1))) =
          ∑ j ∈ range (m + 1),
            ((m / 2 - j) + ((m - 1) / 2 - j)) := by
        refine sum_congr rfl fun j _ => ?_
        omega
      rw [hshift, sum_range_succ]
      have hlast : (m / 2 - m) + ((m - 1) / 2 - m) = 0 := by omega
      rw [hlast, add_zero, ih m (by omega)]
      have hsq : (m + 2) ^ 2 = m ^ 2 + 4 * (m + 1) := by ring
      omega

private lemma sq_div_four_eq_sum_sub_odd_self (m : ℕ) :
    m ^ 2 / 4 = ∑ a ∈ range m, (m - (2 * a + 1)) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    match m with
    | 0 => simp
    | 1 => simp
    | m + 2 =>
      rw [sum_range_succ']
      have hshift : ∑ a ∈ range (m + 1), (m + 2 - (2 * (a + 1) + 1)) =
          ∑ a ∈ range (m + 1), (m - (2 * a + 1)) := by
        refine sum_congr rfl fun a _ => ?_
        omega
      rw [hshift, sum_range_succ]
      have hlast : m - (2 * m + 1) = 0 := by omega
      rw [hlast, add_zero, ← ih m (by omega)]
      have hsq : (m + 2) ^ 2 = m ^ 2 + 4 * (m + 1) := by ring
      omega

private lemma sq_div_four_eq_sum_sub_odd (m K : ℕ) (hm : m ≤ K) :
    m ^ 2 / 4 = ∑ a ∈ range K, (m - (2 * a + 1)) := by
  rw [sq_div_four_eq_sum_sub_odd_self m]
  refine sum_subset (range_mono hm) fun a _ ha => ?_
  rw [mem_range] at ha
  omega

private lemma sum_collClass_sub (K h t : ℕ) (hh : 1 ≤ h) :
    ∑ r ∈ range h, ((collClass K h r).card - t) = K - t * h := by
  have hrem_le : K % h ≤ h := le_of_lt (Nat.mod_lt K (by omega))
  have hrange : range h = range (K % h + (h - K % h)) := by
    congr 1; omega
  have hdiv := Nat.div_add_mod K h
  have hrew : ∑ r ∈ range h, ((collClass K h r).card - t) =
      (K % h) * (K / h + 1 - t) + (h - K % h) * (K / h - t) := by
    rw [hrange, sum_range_add]
    congr 1
    · calc ∑ r ∈ range (K % h), ((collClass K h r).card - t)
          = ∑ _r ∈ range (K % h), (K / h + 1 - t) := by
              refine sum_congr rfl fun r hr => ?_
              have hr' : r < K % h := mem_range.mp hr
              rw [collClass_card_eq K h r hh (lt_of_lt_of_le hr' hrem_le), if_pos hr']
        _ = (K % h) * (K / h + 1 - t) := by simp
    · calc ∑ x ∈ range (h - K % h), ((collClass K h (K % h + x)).card - t)
          = ∑ _x ∈ range (h - K % h), (K / h - t) := by
              refine sum_congr rfl fun x hx => ?_
              have hx' : x < h - K % h := mem_range.mp hx
              have hlt : K % h + x < h := by omega
              rw [collClass_card_eq K h (K % h + x) hh hlt, if_neg (by omega)]
        _ = (h - K % h) * (K / h - t) := by simp
  rw [hrew]
  by_cases ht : t ≤ K / h
  · have hmul : t * h ≤ K := by
      have : h * t ≤ h * (K / h) := Nat.mul_le_mul_left h ht
      rw [mul_comm t h]
      omega
    zify [ht, hrem_le, hmul, (by omega : t ≤ K / h + 1)] at hdiv ⊢
    nlinarith
  · have ht1 : K / h + 1 ≤ t := by omega
    have h0a : K / h + 1 - t = 0 := by omega
    have h0b : K / h - t = 0 := by omega
    have hgt : K ≤ t * h := by
      have h1 : h * (K / h + 1) ≤ h * t := Nat.mul_le_mul_left h ht1
      have hrem : K % h < h := Nat.mod_lt K (by omega)
      rw [mul_comm t h]
      nlinarith
    rw [h0a, h0b, mul_zero, mul_zero, add_zero]
    omega

private lemma sum_collClass_sq_div_four (K h : ℕ) (hh : 1 ≤ h) :
    ∑ r ∈ range h, (collClass K h r).card ^ 2 / 4 = R_odd K h := by
  calc ∑ r ∈ range h, (collClass K h r).card ^ 2 / 4
      = ∑ r ∈ range h, ∑ a ∈ range K, ((collClass K h r).card - (2 * a + 1)) := by
          refine sum_congr rfl fun r _ => ?_
          have hle : (collClass K h r).card ≤ K := by
            have := collClass_card_add_collOther_card K h r; omega
          exact sq_div_four_eq_sum_sub_odd _ K hle
    _ = ∑ a ∈ range K, ∑ r ∈ range h, ((collClass K h r).card - (2 * a + 1)) :=
          sum_comm
    _ = ∑ a ∈ range K, (K - (2 * a + 1) * h) := by
          refine sum_congr rfl fun a _ => sum_collClass_sub K h (2 * a + 1) hh
    _ = R_odd K h := rfl

private lemma sum_collClass_fExp (K h : ℕ) (hh : 1 ≤ h) :
    ∑ r ∈ range h, fExp (collClass K h r).card =
      (K % h) * fExp (K / h + 1) + (h - K % h) * fExp (K / h) := by
  have hrem_le : K % h ≤ h := le_of_lt (Nat.mod_lt K (by omega))
  have hrange : range h = range (K % h + (h - K % h)) := by
    congr 1; omega
  rw [hrange, sum_range_add]
  congr 1
  · calc ∑ r ∈ range (K % h), fExp (collClass K h r).card
        = ∑ _r ∈ range (K % h), fExp (K / h + 1) := by
            refine sum_congr rfl fun r hr => ?_
            have hr' : r < K % h := mem_range.mp hr
            rw [collClass_card_eq K h r hh (lt_of_lt_of_le hr' hrem_le), if_pos hr']
      _ = (K % h) * fExp (K / h + 1) := by simp
  · calc ∑ x ∈ range (h - K % h), fExp (collClass K h (K % h + x)).card
        = ∑ _x ∈ range (h - K % h), fExp (K / h) := by
            refine sum_congr rfl fun x hx => ?_
            have hx' : x < h - K % h := mem_range.mp hx
            have hlt : K % h + x < h := by omega
            rw [collClass_card_eq K h (K % h + x) hh hlt, if_neg (by omega)]
      _ = (h - K % h) * fExp (K / h) := by simp

private lemma sum_fin_by_collClass (K h : ℕ) (hh : 1 ≤ h) (g : ℕ → ℕ → ℕ) :
    ∑ i : Fin K, g (collClass K h (i.1 % h)).card (i.1 / h) =
      ∑ r ∈ range h, ∑ j ∈ range (collClass K h r).card,
        g (collClass K h r).card j := by
  have hpart := (Finset.sum_fiberwise_of_maps_to
    (s := (Finset.univ : Finset (Fin K))) (t := range h)
    (g := fun i : Fin K => i.1 % h)
    (f := fun i : Fin K => g (collClass K h (i.1 % h)).card (i.1 / h))
    (fun i _ => mem_range.mpr (Nat.mod_lt i.1 (by omega)))).symm
  rw [hpart]
  refine sum_congr rfl fun r hr => ?_
  have hr' : r < h := mem_range.mp hr
  have hfilt : (Finset.univ : Finset (Fin K)).filter (fun i => i.1 % h = r) = collClass K h r := rfl
  rw [hfilt]
  refine sum_bij (fun i _ => i.1 / h) ?_ ?_ ?_ ?_
  · intro i hi
    simp only [collClass, mem_filter, mem_univ, true_and] at hi
    rw [mem_range, ← hi]
    exact div_lt_collClass_card K h hh i
  · intro i₁ hi₁ i₂ hi₂ heq
    simp only [collClass, mem_filter, mem_univ, true_and] at hi₁ hi₂
    apply Fin.ext
    have h1 := Nat.div_add_mod i₁.1 h
    have h2 := Nat.div_add_mod i₂.1 h
    rw [hi₁, heq] at h1
    rw [hi₂] at h2
    omega
  · intro j hj
    rw [mem_range, collClass_card_eq K h r hh hr'] at hj
    have hK := Nat.div_add_mod K h
    have hjK : h * j + r < K := by
      split_ifs at hj with hlt
      · have : j ≤ K / h := by omega
        have : h * j ≤ h * (K / h) := Nat.mul_le_mul_left h this
        omega
      · have hmul : h * j + h ≤ h * (K / h) := by
          have : h * (j + 1) ≤ h * (K / h) := Nat.mul_le_mul_left h (by omega)
          linarith
        omega
    refine ⟨⟨h * j + r, hjK⟩, ?_, ?_⟩
    · simp only [collClass, mem_filter, mem_univ, true_and]
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr']
    · simp only
      rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hr', add_zero]
  · intro i hi
    simp only [collClass, mem_filter, mem_univ, true_and] at hi
    rw [hi]

/-- Split of `LPolyX` into its quotient (`muVal`) part and partial-fraction (`SVal`) part. -/
noncomputable def LPolyX_Q (K : ℕ) (P : Polynomial (RatFunc ℂ)) : Polynomial (RatFunc ℂ) :=
  C ((divByMonic P (FPoly (RatFunc.X : RatFunc ℂ) K)).sum
    (fun j c => c * muVal (RatFunc.X : RatFunc ℂ) j))

noncomputable def LPolyX_P (K : ℕ) (P : Polynomial (RatFunc ℂ)) : Polynomial (RatFunc ℂ) :=
  ∑ a : Fin K,
    C
      ((P.eval (rNode (RatFunc.X : RatFunc ℂ) a.1) /
        (FPoly (RatFunc.X : RatFunc ℂ) K).derivative.eval
          (rNode (RatFunc.X : RatFunc ℂ) a.1)) *
        ((-1 : RatFunc ℂ) ^ a.1 / rNode (RatFunc.X : RatFunc ℂ) a.1)) *
      (X - C (SVal (RatFunc.X : RatFunc ℂ) (a.1 + 1)))

private lemma LPolyX_eq_Q_add_P (K : ℕ) (P : Polynomial (RatFunc ℂ)) :
    LPolyX K P = LPolyX_Q K P + LPolyX_P K P := rfl

private lemma hasOrdGe_pow {ω : ℂ} {k : ℤ} {f : RatFunc ℂ} (hf : HasOrdGe ω k f) (n : ℕ) :
    HasOrdGe ω ((n : ℤ) * k) (f ^ n) := by
  induction n with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, pow_zero]
    exact (hasOrdGe_zero_iff ω 1).mpr (isLocReg_one ω)
  | succ n ih =>
    rw [pow_succ]
    have hmul := hasOrdGe_mul ih hf
    have hexp : ((n + 1 : ℕ) : ℤ) * k = (n : ℤ) * k + k := by push_cast; ring
    rwa [hexp]

private lemma polyHasOrdGe_sub {ω : ℂ} {k : ℤ} {P Q : Polynomial (RatFunc ℂ)}
    (hP : PolyHasOrdGe ω k P) (hQ : PolyHasOrdGe ω k Q) :
    PolyHasOrdGe ω k (P - Q) := by
  rw [sub_eq_add_neg]
  refine polyHasOrdGe_add hP ?_
  intro m
  rw [Polynomial.coeff_neg]
  have hneg := hasOrdGe_mul ((hasOrdGe_zero_iff ω (-1)).mpr (isLocReg_neg (isLocReg_one ω))) (hQ m)
  simpa using hneg

private lemma isLocReg_primRoot_rNode_sub_inv_of_mod_ne {d : ℕ} (hd : 1 ≤ d) {ω : ℂ}
    (hω : IsPrimitiveRoot ω d) {a b : ℕ} (hne : a % collH d ≠ b % collH d) :
    IsLocReg ω ((rNode (RatFunc.X : RatFunc ℂ) a - rNode (RatFunc.X : RatFunc ℂ) b)⁻¹) := by
  let P : Polynomial ℂ := X ^ (2 * (a + 1)) - X ^ (2 * (b + 1))
  have hPne : P.eval ω ≠ 0 := by
    simp only [P, eval_sub, eval_pow, eval_X]
    refine sub_ne_zero.mpr ?_
    intro heq
    exact hne ((primRoot_rNode_eq_iff hd hω a b).mp heq)
  have hmap : algebraMap (Polynomial ℂ) (RatFunc ℂ) P =
      rNode (RatFunc.X : RatFunc ℂ) a - rNode (RatFunc.X : RatFunc ℂ) b := by
    simp [P, rNode, map_sub, map_pow]
  rw [← hmap]
  exact isLocReg_inv_algebraMap P hPne

private lemma hasOrdGe_primRoot_rNode_sub_inv {d : ℕ} (hd : 1 ≤ d) {ω : ℂ}
    (hω : IsPrimitiveRoot ω d) {a b : ℕ} (hne : a ≠ b) :
    HasOrdGe ω (-1) ((rNode (RatFunc.X : RatFunc ℂ) a - rNode (RatFunc.X : RatFunc ℂ) b)⁻¹) := by
  let P : Polynomial ℂ := X ^ (2 * (a + 1)) - X ^ (2 * (b + 1))
  have hmap : algebraMap (Polynomial ℂ) (RatFunc ℂ) P =
      rNode (RatFunc.X : RatFunc ℂ) a - rNode (RatFunc.X : RatFunc ℂ) b := by
    simp [P, rNode, map_sub, map_pow]
  rw [← hmap]
  by_cases h0 : P.eval ω = 0
  · have hω0 : ω ≠ 0 := hω.ne_zero (by omega)
    have heq : ω ^ (2 * (a + 1)) = ω ^ (2 * (b + 1)) := by
      simp only [P, eval_sub, eval_pow, eval_X] at h0
      exact sub_eq_zero.mp h0
    have hder : P.derivative.eval ω ≠ 0 := by
      have hdP : P.derivative =
          C ((2 * (a + 1) : ℕ) : ℂ) * X ^ (2 * a + 1) -
            C ((2 * (b + 1) : ℕ) : ℂ) * X ^ (2 * b + 1) := by
        simp only [P, derivative_sub, derivative_X_pow]
        have ha : 2 * (a + 1) - 1 = 2 * a + 1 := by omega
        have hb : 2 * (b + 1) - 1 = 2 * b + 1 := by omega
        rw [ha, hb]
      rw [hdP]
      simp only [eval_sub, eval_mul, eval_C, eval_pow,
        eval_X]
      have hpow_eq : ω ^ (2 * a + 1) = ω ^ (2 * b + 1) := by
        refine mul_right_cancel₀ hω0 ?_
        have h1 : ω ^ (2 * a + 1) * ω = ω ^ (2 * (a + 1)) := by rw [← pow_succ]; congr 1
        have h2 : ω ^ (2 * b + 1) * ω = ω ^ (2 * (b + 1)) := by rw [← pow_succ]; congr 1
        rw [h1, h2, heq]
      rw [hpow_eq, ← sub_mul]
      refine mul_ne_zero ?_ (pow_ne_zero _ hω0)
      intro hsub
      have hnat : ((2 * (a + 1) : ℕ) : ℂ) = ((2 * (b + 1) : ℕ) : ℂ) := sub_eq_zero.mp hsub
      have hnat' : 2 * (a + 1) = 2 * (b + 1) := Nat.cast_injective hnat
      omega
    exact hasOrdGe_inv_of_deriv_ne_zero P hder
  · exact hasOrdGe_mono (by omega : (-1 : ℤ) ≤ 0)
      ((hasOrdGe_zero_iff ω _).mpr (isLocReg_inv_algebraMap P h0))

private lemma hasOrdGe_one_rNode_sub_cCast {d : ℕ} (hd : 1 ≤ d) {ω : ℂ}
    (hω : IsPrimitiveRoot ω d) {a r : ℕ} (hr : r < collH d) (ha : a % collH d = r) :
    HasOrdGe ω 1 (rNode (RatFunc.X : RatFunc ℂ) a - cCast (ω ^ (2 * (r + 1)))) := by
  let P : Polynomial ℂ := X ^ (2 * (a + 1)) - C (ω ^ (2 * (r + 1)))
  have hP0 : P.eval ω = 0 := by
    simp only [P, eval_sub, eval_pow, eval_X, eval_C]
    have heq : ω ^ (2 * (a + 1)) = ω ^ (2 * (r + 1)) := by
      rw [primRoot_rNode_eq_iff hd hω, ha, Nat.mod_eq_of_lt hr]
    rw [heq, sub_self]
  rcases dvd_iff_isRoot.mpr hP0 with ⟨Q, hQ⟩
  have hmap : rNode (RatFunc.X : RatFunc ℂ) a - cCast (ω ^ (2 * (r + 1))) =
      locUnit ω * algebraMap (Polynomial ℂ) (RatFunc ℂ) Q := by
    have hPmap : algebraMap (Polynomial ℂ) (RatFunc ℂ) P =
        rNode (RatFunc.X : RatFunc ℂ) a - cCast (ω ^ (2 * (r + 1))) := by
      simp [P, rNode, cCast, map_sub, map_pow]
    rw [← hPmap, hQ, map_mul, ← locUnit_eq_algebraMap]
  rw [hmap]
  simpa only [zpow_one, add_zero] using
    hasOrdGe_mul (hasOrdGe_locUnit_zpow ω 1) ((hasOrdGe_zero_iff ω _).mpr (isLocReg_algebraMap ω Q))

private lemma LPolyX_P_collBasis_eq_zero_of_ne (K h : ℕ) (ω : ℂ) {i k : Fin K}
    (hne : i.1 % h ≠ k.1 % h) :
    LPolyX_P K (collBasis K h ω i * collBasis K h ω k) = 0 := by
  unfold LPolyX_P
  refine sum_eq_zero fun a _ => ?_
  have heval0 : (collBasis K h ω i * collBasis K h ω k).eval
      (rNode (RatFunc.X : RatFunc ℂ) a.1) = 0 := by
    rw [eval_mul]
    by_cases hai : a.1 % h = i.1 % h
    · have hak : a ∈ collOther K h (k.1 % h) := by
        simp only [collOther, mem_filter, mem_univ, true_and]
        omega
      have hk0 : (collBasis K h ω k).eval (rNode (RatFunc.X : RatFunc ℂ) a.1) = 0 := by
        unfold collBasis
        rw [eval_mul, eval_prod]
        have : ∏ b ∈ collOther K h (k.1 % h),
            (X - C (rNode (RatFunc.X : RatFunc ℂ) b.1)).eval
              (rNode (RatFunc.X : RatFunc ℂ) a.1) = 0 := by
          refine prod_eq_zero hak ?_
          simp
        rw [this, zero_mul]
      rw [hk0, mul_zero]
    · have hai' : a ∈ collOther K h (i.1 % h) := by
        simp only [collOther, mem_filter, mem_univ, true_and]
        exact hai
      have hi0 : (collBasis K h ω i).eval (rNode (RatFunc.X : RatFunc ℂ) a.1) = 0 := by
        unfold collBasis
        rw [eval_mul, eval_prod]
        have : ∏ b ∈ collOther K h (i.1 % h),
            (X - C (rNode (RatFunc.X : RatFunc ℂ) b.1)).eval
              (rNode (RatFunc.X : RatFunc ℂ) a.1) = 0 := by
          refine prod_eq_zero hai' ?_
          simp
        rw [this, zero_mul]
      rw [hi0, zero_mul]
  simp [heval0]

private lemma polyHasOrdGe_primRoot_LPolyX_P_collBasis {K d : ℕ} (hd : 1 ≤ d) {ω : ℂ}
    (hω : IsPrimitiveRoot ω d) {i k : Fin K} (hsame : i.1 % collH d = k.1 % collH d)
    {sOrd : ℤ} (hsOrd_le : sOrd ≤ 0)
    (hS : ∀ a ∈ collClass K (collH d) (i.1 % collH d),
      HasOrdGe ω sOrd (SVal (RatFunc.X : RatFunc ℂ) (a.1 + 1))) :
    PolyHasOrdGe ω
      (((i.1 / collH d + k.1 / collH d : ℕ) : ℤ) -
        (((collClass K (collH d) (i.1 % collH d)).card - 1 : ℕ) : ℤ) + sOrd)
      (LPolyX_P K (collBasis K (collH d) ω i * collBasis K (collH d) ω k)) := by
  set h := collH d
  have hh : 1 ≤ h := collH_pos hd
  set r := i.1 % h
  have hr : r < h := Nat.mod_lt i.1 (by omega)
  have hω0 : ω ≠ 0 := hω.ne_zero (by omega)
  unfold LPolyX_P
  refine polyHasOrdGe_sum Finset.univ _ fun a _ => ?_
  by_cases ha : a.1 % h = r
  · have ha_mem : a ∈ collClass K h r := by
      simp only [collClass, mem_filter, mem_univ, true_and]; exact ha
    -- Evaluate `G_i(r_a) * G_k(r_a) / F'(r_a)`.
    have heval_num : (collBasis K h ω i * collBasis K h ω k).eval
        (rNode (RatFunc.X : RatFunc ℂ) a.1) =
        (∏ b ∈ collOther K h r,
          (rNode (RatFunc.X : RatFunc ℂ) a.1 - rNode (RatFunc.X : RatFunc ℂ) b.1)) ^ 2 *
        (rNode (RatFunc.X : RatFunc ℂ) a.1 - cCast (ω ^ (2 * (r + 1)))) ^
          (i.1 / h + k.1 / h) := by
      unfold collBasis
      rw [eval_mul, eval_mul, eval_mul,
        eval_prod, eval_prod, eval_pow, eval_pow]
      simp only [eval_sub, eval_X, eval_C]
      have hk_r : k.1 % h = r := hsame.symm
      change ((∏ b ∈ collOther K h r,
          (rNode (RatFunc.X : RatFunc ℂ) a.1 - rNode (RatFunc.X : RatFunc ℂ) b.1)) *
        (rNode (RatFunc.X : RatFunc ℂ) a.1 - cCast (ω ^ (2 * (r + 1)))) ^ (i.1 / h)) *
        ((∏ b ∈ collOther K h (k.1 % h),
          (rNode (RatFunc.X : RatFunc ℂ) a.1 - rNode (RatFunc.X : RatFunc ℂ) b.1)) *
        (rNode (RatFunc.X : RatFunc ℂ) a.1 - cCast (ω ^ (2 * (k.1 % h + 1)))) ^ (k.1 / h)) = _
      rw [hk_r, pow_add, sq]
      ring
    -- Split `F'(r_a)` into `collOther K h r` (local unit) and `(collClass K h r).erase a` (simple zeros).
    have hsplit_erase : (Finset.univ : Finset (Fin K)).erase a =
        collOther K h r ∪ (collClass K h r).erase a := by
      ext b
      simp only [mem_erase, mem_univ, and_true, mem_union,
        collOther, collClass, mem_filter, true_and]
      constructor
      · intro hba
        by_cases hb : b.1 % h = r
        · exact Or.inr ⟨hba, hb⟩
        · exact Or.inl hb
      · rintro (hb | ⟨hba, _⟩)
        · intro heq; subst heq; exact hb ha
        · exact hba
    have hdisj : Disjoint (collOther K h r) ((collClass K h r).erase a) := by
      rw [disjoint_left]
      intro b hb1 hb2
      simp only [collOther, collClass, mem_filter, mem_erase, mem_univ,
        true_and] at hb1 hb2
      exact hb1 hb2.2
    have hFder : (FPoly (RatFunc.X : RatFunc ℂ) K).derivative.eval
        (rNode (RatFunc.X : RatFunc ℂ) a.1) =
        (∏ b ∈ collOther K h r,
          (rNode (RatFunc.X : RatFunc ℂ) a.1 - rNode (RatFunc.X : RatFunc ℂ) b.1)) *
        (∏ b ∈ (collClass K h r).erase a,
          (rNode (RatFunc.X : RatFunc ℂ) a.1 - rNode (RatFunc.X : RatFunc ℂ) b.1)) := by
      rw [FPoly_derivative_eval_rNode, hsplit_erase, Finset.prod_union hdisj]
    have hord_other_num : IsLocReg ω
        ((∏ b ∈ collOther K h r,
          (rNode (RatFunc.X : RatFunc ℂ) a.1 - rNode (RatFunc.X : RatFunc ℂ) b.1)) ^ 2) :=
      isLocReg_pow (isLocReg_prod _ _ fun b _ =>
        isLocReg_sub (isLocReg_rNode ω a.1) (isLocReg_rNode ω b.1)) 2
    have hord_other_inv : IsLocReg ω
        ((∏ b ∈ collOther K h r,
          (rNode (RatFunc.X : RatFunc ℂ) a.1 - rNode (RatFunc.X : RatFunc ℂ) b.1))⁻¹) := by
      rw [← prod_inv_distrib]
      refine isLocReg_prod _ _ fun b hb => ?_
      simp only [collOther, mem_filter, mem_univ, true_and] at hb
      have hne_mod : a.1 % collH d ≠ b.1 % collH d := by
        dsimp only [h] at ha hb; omega
      exact isLocReg_primRoot_rNode_sub_inv_of_mod_ne hd hω hne_mod
    have hord_class_inv : HasOrdGe ω (-(((collClass K h r).card - 1 : ℕ) : ℤ))
        ((∏ b ∈ (collClass K h r).erase a,
          (rNode (RatFunc.X : RatFunc ℂ) a.1 - rNode (RatFunc.X : RatFunc ℂ) b.1))⁻¹) := by
      rw [← prod_inv_distrib]
      have hprod := hasOrdGe_prod ((collClass K h r).erase a) (fun _ => (-1 : ℤ))
        (fun b => (rNode (RatFunc.X : RatFunc ℂ) a.1 - rNode (RatFunc.X : RatFunc ℂ) b.1)⁻¹)
        (fun b hb => hasOrdGe_primRoot_rNode_sub_inv hd hω (fun heq => (mem_erase.mp hb).1 (Fin.ext heq.symm)))
      have hsum : ∑ _b ∈ (collClass K h r).erase a, (-1 : ℤ) =
          -(((collClass K h r).card - 1 : ℕ) : ℤ) := by
        rw [sum_const, card_erase_of_mem ha_mem, nsmul_eq_mul]
        ring
      rwa [hsum] at hprod
    have hord_pow : HasOrdGe ω (((i.1 / h + k.1 / h : ℕ) : ℤ))
        ((rNode (RatFunc.X : RatFunc ℂ) a.1 - cCast (ω ^ (2 * (r + 1)))) ^ (i.1 / h + k.1 / h)) := by
      have h1 := hasOrdGe_one_rNode_sub_cCast hd hω hr ha
      simpa only [mul_one] using hasOrdGe_pow h1 (i.1 / h + k.1 / h)
    have hord_tail : IsLocReg ω ((-1 : RatFunc ℂ) ^ a.1 / rNode (RatFunc.X : RatFunc ℂ) a.1) := by
      rw [div_eq_mul_inv]
      refine isLocReg_mul (isLocReg_pow (isLocReg_neg (isLocReg_one ω)) _) ?_
      have hmap : algebraMap (Polynomial ℂ) (RatFunc ℂ) (X ^ (2 * (a.1 + 1))) =
          rNode (RatFunc.X : RatFunc ℂ) a.1 := by
        simp [rNode, map_pow]
      rw [← hmap]
      exact isLocReg_inv_algebraMap _ (by simp [pow_ne_zero _ hω0])
    have hord_coeff : HasOrdGe ω
        (((i.1 / h + k.1 / h : ℕ) : ℤ) - (((collClass K h r).card - 1 : ℕ) : ℤ))
        (((collBasis K h ω i * collBasis K h ω k).eval (rNode (RatFunc.X : RatFunc ℂ) a.1) /
          (FPoly (RatFunc.X : RatFunc ℂ) K).derivative.eval (rNode (RatFunc.X : RatFunc ℂ) a.1)) *
          ((-1 : RatFunc ℂ) ^ a.1 / rNode (RatFunc.X : RatFunc ℂ) a.1)) := by
      rw [heval_num, hFder, div_eq_mul_inv, mul_inv]
      have hcomb1 := hasOrdGe_mul ((hasOrdGe_zero_iff ω _).mpr hord_other_num) hord_pow
      have hcomb2 := hasOrdGe_mul ((hasOrdGe_zero_iff ω _).mpr hord_other_inv) hord_class_inv
      have hcomb3 := hasOrdGe_mul hcomb1 hcomb2
      have hcomb4 := hasOrdGe_mul hcomb3 ((hasOrdGe_zero_iff ω _).mpr hord_tail)
      have hrew : ((i.1 / h + k.1 / h : ℕ) : ℤ) - (((collClass K h r).card - 1 : ℕ) : ℤ) =
          (0 + ((i.1 / h + k.1 / h : ℕ) : ℤ)) +
            (0 + -(((collClass K h r).card - 1 : ℕ) : ℤ)) + 0 := by ring
      rw [hrew]
      exact hcomb4
    have hord_lin : PolyHasOrdGe ω sOrd
        (X - C (SVal (RatFunc.X : RatFunc ℂ) (a.1 + 1))) :=
      polyHasOrdGe_sub
        (polyHasOrdGe_mono hsOrd_le ((polyHasOrdGe_zero_iff ω _).mpr (polyIsLocReg_X ω)))
        (polyHasOrdGe_C (hS a ha_mem))
    exact polyHasOrdGe_mul (polyHasOrdGe_C hord_coeff) hord_lin
  · have ha_other : a ∈ collOther K h r := by
      simp only [collOther, mem_filter, mem_univ, true_and]; exact ha
    have heval0 : (collBasis K h ω i * collBasis K h ω k).eval
        (rNode (RatFunc.X : RatFunc ℂ) a.1) = 0 := by
      rw [eval_mul]
      have hi0 : (collBasis K h ω i).eval (rNode (RatFunc.X : RatFunc ℂ) a.1) = 0 := by
        unfold collBasis
        rw [eval_mul, eval_prod]
        have : ∏ b ∈ collOther K h r,
            (X - C (rNode (RatFunc.X : RatFunc ℂ) b.1)).eval
              (rNode (RatFunc.X : RatFunc ℂ) a.1) = 0 := by
          refine prod_eq_zero ha_other ?_
          simp
        rw [this, zero_mul]
      rw [hi0, zero_mul]
    simp only [heval0, zero_div, zero_mul, map_zero]
    intro m; simp [hasOrdGe_of_zero]

private lemma polyIsLocReg_primRoot_LPolyX_Q_of_not_four_dvd {K d : ℕ} (hd4 : d % 4 ≠ 0)
    {ω : ℂ} (hω : IsPrimitiveRoot ω d) {P : Polynomial (RatFunc ℂ)} (hP : PolyIsLocReg ω P) :
    PolyIsLocReg ω (LPolyX_Q K P) := by
  unfold LPolyX_Q
  refine polyIsLocReg_C ?_
  have hqreg : PolyIsLocReg ω (divByMonic P (FPoly (RatFunc.X : RatFunc ℂ) K)) :=
    polyIsLocReg_divByMonic _ _ (FPoly_monic _ K) (polyIsLocReg_FPoly ω K) hP
  rw [Polynomial.sum_def]
  exact isLocReg_sum _ _ fun j _ =>
    isLocReg_mul (hqreg j) (isLocReg_primRoot_muVal_of_not_four_dvd hd4 hω j)

private lemma det_polyHasOrdGe_of_weights {K : ℕ} {ω : ℂ}
    (M : Matrix (Fin K) (Fin K) (Polynomial (RatFunc ℂ))) (rW cW : Fin K → ℕ)
    (hM : ∀ i k : Fin K, PolyHasOrdGe ω (-((rW i + cW k : ℕ) : ℤ)) (M i k)) :
    PolyHasOrdGe ω (-((∑ i : Fin K, (rW i + cW i) : ℕ) : ℤ)) M.det := by
  let α : Fin K → Polynomial (RatFunc ℂ) := fun i => C ((locUnit ω) ^ rW i)
  let β : Fin K → Polynomial (RatFunc ℂ) := fun k => C ((locUnit ω) ^ cW k)
  let Msc : Matrix (Fin K) (Fin K) (Polynomial (RatFunc ℂ)) :=
    Matrix.of fun i k => α i * β k * M i k
  have hMsc_reg : PolyIsLocReg ω Msc.det := by
    refine polyIsLocReg_det Msc fun i k => ?_
    rw [← polyHasOrdGe_zero_iff]
    have hα : PolyHasOrdGe ω (rW i : ℤ) (α i) := by
      refine polyHasOrdGe_C ?_
      simpa only [zpow_natCast] using hasOrdGe_locUnit_zpow ω (rW i : ℤ)
    have hβ : PolyHasOrdGe ω (cW k : ℤ) (β k) := by
      refine polyHasOrdGe_C ?_
      simpa only [zpow_natCast] using hasOrdGe_locUnit_zpow ω (cW k : ℤ)
    have hmul := polyHasOrdGe_mul (polyHasOrdGe_mul hα hβ) (hM i k)
    have h0 : (rW i : ℤ) + (cW k : ℤ) + -((rW i + cW k : ℕ) : ℤ) = 0 := by push_cast; ring
    rw [h0] at hmul
    exact hmul
  have hdet_eq : Msc.det =
      C ((locUnit ω) ^ (∑ i : Fin K, (rW i + cW i))) * M.det := by
    change (Matrix.of fun i k => α i * β k * M i k).det = _
    rw [det_scale_rows_cols]
    congr 1
    have h1 : ∏ i : Fin K, α i = C ((locUnit ω) ^ (∑ i : Fin K, rW i)) := by
      simp only [α, ← map_prod, prod_pow_eq_pow_sum]
    have h2 : ∏ k : Fin K, β k = C ((locUnit ω) ^ (∑ k : Fin K, cW k)) := by
      simp only [β, ← map_prod, prod_pow_eq_pow_sum]
    rw [h1, h2, ← Polynomial.C_mul, ← pow_add, ← sum_add_distrib]
  have hlu : locUnit ω ≠ 0 := locUnit_ne_zero ω
  set W : ℕ := ∑ i : Fin K, (rW i + cW i)
  have hM_eq : M.det = C ((locUnit ω) ^ (-(W : ℤ))) * Msc.det := by
    rw [hdet_eq, ← mul_assoc, ← Polynomial.C_mul]
    have hcancel : (locUnit ω) ^ (-(W : ℤ)) * (locUnit ω) ^ W = 1 := by
      rw [zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_ne_zero W hlu)]
    rw [hcancel, map_one, one_mul]
  rw [hM_eq]
  simpa only [add_zero] using
    polyHasOrdGe_mul (polyHasOrdGe_C (hasOrdGe_locUnit_zpow ω (-(W : ℤ))))
      ((polyHasOrdGe_zero_iff ω _).mpr hMsc_reg)

private lemma divByMonic_sum_left {F : Type*} [Field F] {ι : Type*} (s : Finset ι)
    (f : ι → Polynomial F) (D : Polynomial F) (hD : D.Monic) :
    divByMonic (∑ i ∈ s, f i) D = ∑ i ∈ s, divByMonic (f i) D := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [zero_divByMonic]
  | insert i s hi ih =>
    rw [sum_insert hi, divByMonic_add_left _ _ D hD, ih, sum_insert hi]

private lemma divByMonic_natDegree_le_sub {F : Type*} [Field F] (P D : Polynomial F)
    (hD : D.Monic) :
    (divByMonic P D).natDegree ≤ P.natDegree - D.natDegree := by
  by_cases h0 : divByMonic P D = 0
  · simp [h0]
  · have hdeg := Polynomial.natDegree_divByMonic P hD
    omega

/-- Main cyclotomic pole-order theorem: at any primitive `d`-th root `ω` (`1 ≤ d`),
every `X`-coefficient of `DeltaPolyC K` has order `≥ -(rawE K d : ℤ)` at `ω`. -/
private lemma polyHasOrdGe_primRoot_DeltaPolyC (K d : ℕ) (hd : 1 ≤ d) {ω : ℂ}
    (hω : IsPrimitiveRoot ω d) :
    PolyHasOrdGe ω (-(rawE K d : ℤ)) (DeltaPolyC K) := by
  unfold DeltaPolyC
  have hpre : PolyIsLocReg ω
      (Polynomial.C ((-1 : RatFunc ℂ) ^ (K * K) * (RatFunc.X : RatFunc ℂ) ^ (K * K * (K + 1)))) :=
    polyIsLocReg_C (isLocReg_mul (isLocReg_pow (isLocReg_neg (isLocReg_one ω)) _)
      (isLocReg_pow (isLocReg_ratFunc_X ω) _))
  suffices hdet : PolyHasOrdGe ω (-(rawE K d : ℤ))
      (Matrix.det (Matrix.of fun i j : Fin K => LPolyX K (Polynomial.X ^ (i.1 + j.1)))) by
    simpa only [zero_add] using polyHasOrdGe_mul ((polyHasOrdGe_zero_iff ω _).mpr hpre) hdet
  set h := collH d
  have hh : 1 ≤ h := collH_pos hd
  let B := collMatrix K h ω
  have hBunit := collMatrix_det_unit K d hd hω
  have hBdet2_unit : IsLocReg ω (B.det ^ 2) ∧ locEval ω (B.det ^ 2) ≠ 0 := by
    refine ⟨isLocReg_pow hBunit.1 2, ?_⟩
    rw [locEval_pow hBunit.1 2]
    exact pow_ne_zero 2 hBunit.2
  have hBdet2_ne : B.det ^ 2 ≠ 0 := by
    intro h0
    apply hBdet2_unit.2
    rw [h0, locEval_zero]
  have hBinv_reg : IsLocReg ω ((B.det ^ 2)⁻¹) := by
    have := locEval_div (isLocReg_one ω) hBdet2_unit.1 hBdet2_unit.2
    simpa [one_div] using this.1
  let MG : Matrix (Fin K) (Fin K) (Polynomial (RatFunc ℂ)) :=
    Matrix.of fun i k => LPolyX K (collBasis K h ω i * collBasis K h ω k)
  have hMG_eq : MG.det = Polynomial.C (B.det ^ 2) *
      Matrix.det (Matrix.of fun i j : Fin K => LPolyX K (Polynomial.X ^ (i.1 + j.1))) := by
    have hrew : MG = Matrix.of fun i j : Fin K =>
        LPolyX K
          ((∑ k : Fin K, Polynomial.C (B i k) * Polynomial.X ^ k.1) *
           (∑ l : Fin K, Polynomial.C (B j l) * Polynomial.X ^ l.1)) := by
      refine Matrix.ext fun i j => ?_
      simp only [MG, Matrix.of_apply]
      rw [← collBasis_eq_sum_collMatrix K h hh ω i, ← collBasis_eq_sum_collMatrix K h hh ω j]
    rw [hrew, LPolyX_basis_det K B]
  suffices hMG : PolyHasOrdGe ω (-(rawE K d : ℤ)) MG.det by
    have horig : Matrix.det (Matrix.of fun i j : Fin K => LPolyX K (Polynomial.X ^ (i.1 + j.1))) =
        Polynomial.C ((B.det ^ 2)⁻¹) * MG.det := by
      rw [hMG_eq, ← mul_assoc, ← Polynomial.C_mul, inv_mul_cancel₀ hBdet2_ne, map_one, one_mul]
    rw [horig]
    simpa only [zero_add] using
      polyHasOrdGe_mul ((polyHasOrdGe_zero_iff ω _).mpr (polyIsLocReg_C hBinv_reg)) hMG
  have hGreg : ∀ i k : Fin K, PolyIsLocReg ω (collBasis K h ω i * collBasis K h ω k) :=
    fun i k => polyIsLocReg_mul (collBasis_polyIsLocReg K h ω i) (collBasis_polyIsLocReg K h ω k)
  -- Case split matching the definition of `rawE K d`.
  have hd0 : d ≠ 0 := by omega
  by_cases hodd : d % 2 = 1
  · have hd4 : d % 4 ≠ 0 := by omega
    have hh_eq : h = d := by simp [h, collH, hodd]
    by_cases hdK : d ≤ K
    · -- Case 1: `d` odd, `d ≤ K`.
      have hraw : rawE K d = (K % d) * fExp (K / d + 1) + (d - K % d) * fExp (K / d) := by
        simp [rawE, hd0, hodd, hdK]
      rw [hraw]
      let rW : Fin K → ℕ := fun i => ((collClass K h (i.1 % h)).card + 1) / 2 - i.1 / h
      let cW : Fin K → ℕ := fun k => ((collClass K h (k.1 % h)).card + 2) / 2 - k.1 / h
      have hsumW : ∑ i : Fin K, (rW i + cW i) =
          (K % d) * fExp (K / d + 1) + (d - K % d) * fExp (K / d) := by
        have h1 := sum_fin_by_collClass K h hh
          (fun m j => ((m + 1) / 2 - j) + ((m + 2) / 2 - j))
        change ∑ i : Fin K,
            (((collClass K h (i.1 % h)).card + 1) / 2 - i.1 / h +
              (((collClass K h (i.1 % h)).card + 2) / 2 - i.1 / h)) = _
        rw [h1]
        have h2 : ∑ r ∈ range h,
              ∑ j ∈ range (collClass K h r).card,
                (((collClass K h r).card + 1) / 2 - j + (((collClass K h r).card + 2) / 2 - j)) =
            ∑ r ∈ range h, fExp (collClass K h r).card :=
          sum_congr rfl fun r _ => sum_odd_weights (collClass K h r).card
        rw [h2, sum_collClass_fExp K h hh, hh_eq]
      rw [← hsumW]
      refine det_polyHasOrdGe_of_weights MG rW cW fun i k => ?_
      simp only [MG, Matrix.of_apply, LPolyX_eq_Q_add_P]
      refine polyHasOrdGe_add ?_ ?_
      · exact polyHasOrdGe_mono (by omega : -((rW i + cW k : ℕ) : ℤ) ≤ 0)
          ((polyHasOrdGe_zero_iff ω _).mpr
            (polyIsLocReg_primRoot_LPolyX_Q_of_not_four_dvd hd4 hω (hGreg i k)))
      · by_cases hsame : i.1 % h = k.1 % h
        · have hP := polyHasOrdGe_primRoot_LPolyX_P_collBasis hd hω hsame
            (sOrd := -2) (by omega) (fun a _ => hasOrdGe_primRoot_SVal hd hω (a.1 + 1))
          refine polyHasOrdGe_mono ?_ hP
          set m := (collClass K h (i.1 % h)).card
          have hm1 : 1 ≤ m :=
            Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) (div_lt_collClass_card K h hh i))
          have hrW : rW i = (m + 1) / 2 - i.1 / h := rfl
          have hcW : cW k = (m + 2) / 2 - k.1 / h := by simp [cW, hsame, m]
          rw [hrW, hcW]
          dsimp only [h]
          omega
        · rw [LPolyX_P_collBasis_eq_zero_of_ne K h ω hsame]
          intro m; simp [hasOrdGe_of_zero]
    · by_cases hd2K : d ≤ 2 * K
      · -- Case 2: `d` odd, `K < d ≤ 2 * K`.
        have hraw : rawE K d = 2 * (K - (d - 1) / 2) := by
          simp [rawE, hd0, hodd, hdK, hd2K]
        rw [hraw]
        let w : Fin K → ℕ := fun i => if (d - 1) / 2 ≤ i.1 then 1 else 0
        have hsumW : ∑ i : Fin K, (w i + w i) = 2 * (K - (d - 1) / 2) := by
          have h1 : ∑ i : Fin K, (w i + w i) = 2 * ∑ i : Fin K, w i := by
            rw [mul_sum]; refine sum_congr rfl fun i _ => by omega
          rw [h1]
          congr 1
          calc ∑ i : Fin K, w i
              = (Finset.univ.filter (fun i : Fin K => (d - 1) / 2 ≤ i.1)).card := by
                  simp [w]
            _ = (Ico ((d - 1) / 2) K).card := by
                  refine card_bij (fun i _ => i.1) ?_ ?_ ?_
                  · intro i hi
                    simp only [mem_filter, mem_univ, true_and] at hi
                    exact mem_Ico.mpr ⟨hi, i.2⟩
                  · intro i₁ _ i₂ _ heq; exact Fin.ext heq
                  · intro j hj
                    rcases mem_Ico.mp hj with ⟨h1, h2⟩
                    exact ⟨⟨j, h2⟩, by simp [h1], rfl⟩
            _ = K - (d - 1) / 2 := Nat.card_Ico _ _
        rw [← hsumW]
        refine det_polyHasOrdGe_of_weights MG w w fun i k => ?_
        simp only [MG, Matrix.of_apply, LPolyX_eq_Q_add_P]
        refine polyHasOrdGe_add ?_ ?_
        · exact polyHasOrdGe_mono (by omega : -((w i + w k : ℕ) : ℤ) ≤ 0)
            ((polyHasOrdGe_zero_iff ω _).mpr
              (polyIsLocReg_primRoot_LPolyX_Q_of_not_four_dvd hd4 hω (hGreg i k)))
        · by_cases hsame : i.1 % h = k.1 % h
          · have hik : i = k := by
              apply Fin.ext
              rw [hh_eq, Nat.mod_eq_of_lt (by omega : i.1 < d),
                Nat.mod_eq_of_lt (by omega : k.1 < d)] at hsame
              exact hsame
            subst hik
            have hcard : (collClass K h (i.1 % h)).card = 1 := by
              rw [collClass_card_eq K h (i.1 % h) hh (Nat.mod_lt i.1 (by omega)), hh_eq]
              have hdiv0 : K / d = 0 := Nat.div_eq_of_lt (by omega)
              have hmodK : K % d = K := Nat.mod_eq_of_lt (by omega)
              have hi_mod : i.1 % d = i.1 := Nat.mod_eq_of_lt (by omega)
              rw [hdiv0, hmodK, hi_mod, if_pos i.2]
            by_cases hge : (d - 1) / 2 ≤ i.1
            · have hP := polyHasOrdGe_primRoot_LPolyX_P_collBasis (K := K) (i := i) (k := i) hd hω rfl
                (sOrd := -2) (by omega) (fun a _ => hasOrdGe_primRoot_SVal hd hω (a.1 + 1))
              refine polyHasOrdGe_mono ?_ hP
              rw [hcard]
              simp only [w, hge, ↓reduceIte]
              have hge0 : (0 : ℤ) ≤ ((i.1 / collH d + i.1 / collH d : ℕ) : ℤ) := Nat.cast_nonneg _
              omega
            · have hP := polyHasOrdGe_primRoot_LPolyX_P_collBasis (K := K) (i := i) (k := i) hd hω rfl
                (sOrd := 0) le_rfl (fun a ha => by
                  simp only [collClass, mem_filter, mem_univ, true_and] at ha
                  have ha_eq : a.1 = i.1 := by
                    change a.1 % h = i.1 % h at ha
                    rw [hh_eq, Nat.mod_eq_of_lt (by omega : a.1 < d),
                      Nat.mod_eq_of_lt (by omega : i.1 < d)] at ha
                    exact ha
                  rw [hasOrdGe_zero_iff]
                  exact isLocReg_primRoot_SVal_of_lt hω (by omega))
              refine polyHasOrdGe_mono ?_ hP
              rw [hcard]
              have hge0 : (0 : ℤ) ≤ ((i.1 / collH d + i.1 / collH d : ℕ) : ℤ) := Nat.cast_nonneg _
              omega
          · rw [LPolyX_P_collBasis_eq_zero_of_ne K h ω hsame]
            intro m; simp [hasOrdGe_of_zero]
      · -- Case 3: `d` odd, `2 * K < d`.
        have hraw : rawE K d = 0 := by simp [rawE, hd0, hodd, hdK, hd2K]
        rw [hraw, Nat.cast_zero, neg_zero]
        have hsum0 : (0 : ℤ) = -((∑ _i : Fin K, (0 + 0) : ℕ) : ℤ) := by simp
        rw [hsum0]
        refine det_polyHasOrdGe_of_weights MG (fun _ => 0) (fun _ => 0) fun i k => ?_
        simp only [MG, Matrix.of_apply, LPolyX_eq_Q_add_P, add_zero, Nat.cast_zero, neg_zero]
        refine polyHasOrdGe_add ?_ ?_
        · exact (polyHasOrdGe_zero_iff ω _).mpr
            (polyIsLocReg_primRoot_LPolyX_Q_of_not_four_dvd hd4 hω (hGreg i k))
        · by_cases hsame : i.1 % h = k.1 % h
          · have hcard : (collClass K h (i.1 % h)).card = 1 := by
              rw [collClass_card_eq K h (i.1 % h) hh (Nat.mod_lt i.1 (by omega)), hh_eq]
              have hdiv0 : K / d = 0 := Nat.div_eq_of_lt (by omega)
              have hmodK : K % d = K := Nat.mod_eq_of_lt (by omega)
              have hi_mod : i.1 % d = i.1 := Nat.mod_eq_of_lt (by omega)
              rw [hdiv0, hmodK, hi_mod, if_pos i.2]
            have hP := polyHasOrdGe_primRoot_LPolyX_P_collBasis hd hω hsame
              (sOrd := 0) le_rfl (fun a _ => by
                rw [hasOrdGe_zero_iff]
                exact isLocReg_primRoot_SVal_of_lt hω (by omega))
            refine polyHasOrdGe_mono ?_ hP
            rw [hcard]
            have hge0 : (0 : ℤ) ≤ ((i.1 / collH d + k.1 / collH d : ℕ) : ℤ) := Nat.cast_nonneg _
            omega
          · rw [LPolyX_P_collBasis_eq_zero_of_ne K h ω hsame]
            intro m; simp [hasOrdGe_of_zero]
  · -- `d` is even (`h = d / 2`).
    have hdeven : d % 2 = 0 := by omega
    have hh_eq : h = d / 2 := by simp [h, collH, hdeven]
    let rW : Fin K → ℕ := fun i => (collClass K h (i.1 % h)).card / 2 - i.1 / h
    let cW : Fin K → ℕ := fun k => ((collClass K h (k.1 % h)).card - 1) / 2 - k.1 / h
    have hsumW : ∑ i : Fin K, (rW i + cW i) = R_odd K (d / 2) := by
      have h1 := sum_fin_by_collClass K h hh
        (fun m j => (m / 2 - j) + ((m - 1) / 2 - j))
      change ∑ i : Fin K,
          ((collClass K h (i.1 % h)).card / 2 - i.1 / h +
            (((collClass K h (i.1 % h)).card - 1) / 2 - i.1 / h)) = _
      rw [h1]
      have h2 : ∑ r ∈ range h,
            ∑ j ∈ range (collClass K h r).card,
              ((collClass K h r).card / 2 - j + (((collClass K h r).card - 1) / 2 - j)) =
          ∑ r ∈ range h, (collClass K h r).card ^ 2 / 4 :=
        sum_congr rfl fun r _ => sum_even_weights (collClass K h r).card
      rw [h2, sum_collClass_sq_div_four K h hh, hh_eq]
    have hP_ord : ∀ i k : Fin K,
        PolyHasOrdGe ω (-((rW i + cW k : ℕ) : ℤ))
          (LPolyX_P K (collBasis K h ω i * collBasis K h ω k)) := by
      intro i k
      by_cases hsame : i.1 % h = k.1 % h
      · have hP := polyHasOrdGe_primRoot_LPolyX_P_collBasis hd hω hsame
          (sOrd := 0) le_rfl (fun a _ => by
            rw [hasOrdGe_zero_iff]
            exact isLocReg_primRoot_SVal_of_even hdeven hω (a.1 + 1))
        refine polyHasOrdGe_mono ?_ hP
        set m := (collClass K h (i.1 % h)).card
        have hm1 : 1 ≤ m :=
          Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) (div_lt_collClass_card K h hh i))
        have hrW : rW i = m / 2 - i.1 / h := rfl
        have hcW : cW k = (m - 1) / 2 - k.1 / h := by simp [cW, hsame, m]
        rw [hrW, hcW]
        dsimp only [h]
        omega
      · rw [LPolyX_P_collBasis_eq_zero_of_ne K h ω hsame]
        intro m; simp [hasOrdGe_of_zero]
    by_cases hd42 : d % 4 = 2
    · -- Case 4: `d % 4 = 2`.
      have hraw : rawE K d = R_odd K (d / 2) := by
        simp [rawE, hd0, hodd, hd42]
      rw [hraw, ← hsumW]
      refine det_polyHasOrdGe_of_weights MG rW cW fun i k => ?_
      simp only [MG, Matrix.of_apply, LPolyX_eq_Q_add_P]
      refine polyHasOrdGe_add ?_ (hP_ord i k)
      exact polyHasOrdGe_mono (by omega : -((rW i + cW k : ℕ) : ℤ) ≤ 0)
        ((polyHasOrdGe_zero_iff ω _).mpr
          (polyIsLocReg_primRoot_LPolyX_Q_of_not_four_dvd (by omega) hω (hGreg i k)))
    · -- Case 5: `d % 4 = 0`, rank-`(K - u - 1)` pole decomposition via `polyHasOrdGe_det_add_low_rank`.
      have hd40 : d % 4 = 0 := by omega
      have hraw : rawE K d = R_odd K (d / 2) + (K - d / 4 - 1) := by
        simp [rawE, hd0, hodd, hd42]
      set u : ℕ := d / 4
      have hu1 : 1 ≤ u := by omega
      let S : Finset (Fin K) := Finset.univ.filter (fun s : Fin K => u + 1 ≤ s.1)
      have hScard : S.card = K - u - 1 := by
        calc S.card
            = (Ico (u + 1) K).card := by
                refine card_bij (fun s _ => s.1) ?_ ?_ ?_
                · intro s hs
                  simp only [S, mem_filter, mem_univ, true_and] at hs
                  exact mem_Ico.mpr ⟨hs, s.2⟩
                · intro s₁ _ s₂ _ heq; exact Fin.ext heq
                · intro j hj
                  rcases mem_Ico.mp hj with ⟨h1, h2⟩
                  exact ⟨⟨j, h2⟩, by simp [S]; omega, rfl⟩
          _ = K - (u + 1) := Nat.card_Ico _ _
          _ = K - u - 1 := by omega
      let α : Fin K → Polynomial (RatFunc ℂ) := fun i => Polynomial.C ((locUnit ω) ^ rW i)
      let β : Fin K → Polynomial (RatFunc ℂ) := fun k => Polynomial.C ((locUnit ω) ^ cW k)
      let Msc : Matrix (Fin K) (Fin K) (Polynomial (RatFunc ℂ)) :=
        Matrix.of fun i k => α i * β k * MG i k
      -- Low-frequency (`j < u`) and partial-fraction parts are locally regular after scaling.
      let Qlow : Fin K → Fin K → Polynomial (RatFunc ℂ) := fun i k =>
        Polynomial.C (∑ j ∈ range (min u K),
          ((divByMonic (collBasis K h ω i * collBasis K h ω k)
              (FPoly (RatFunc.X : RatFunc ℂ) K)).coeff j) *
            muVal (RatFunc.X : RatFunc ℂ) j)
      let Nreg : Matrix (Fin K) (Fin K) (Polynomial (RatFunc ℂ)) :=
        Matrix.of fun i k =>
          α i * β k * (Qlow i k + LPolyX_P K (collBasis K h ω i * collBasis K h ω k))
      let U : Fin K → Fin K → Polynomial (RatFunc ℂ) := fun s i =>
        Polynomial.C ((locUnit ω) ^ rW i * B i s)
      let V : Fin K → Fin K → Polynomial (RatFunc ℂ) := fun s k =>
        Polynomial.C ((locUnit ω) ^ cW k *
          ∑ j ∈ Ico u K,
            ((divByMonic (Polynomial.X ^ s.1 * collBasis K h ω k)
                (FPoly (RatFunc.X : RatFunc ℂ) K)).coeff j) *
              (locUnit ω * muVal (RatFunc.X : RatFunc ℂ) j))
      -- Helper: `(G_i * G_k) /ₘ F_K` has `natDegree < K` (when `K ≥ 1`), so its support lies in `range K`.
      have hQ_range : ∀ i k : Fin K,
          LPolyX_Q K (collBasis K h ω i * collBasis K h ω k) =
            Polynomial.C (∑ j ∈ range K,
              ((divByMonic (collBasis K h ω i * collBasis K h ω k)
                  (FPoly (RatFunc.X : RatFunc ℂ) K)).coeff j) *
                muVal (RatFunc.X : RatFunc ℂ) j) := by
        intro i k
        unfold LPolyX_Q
        congr 1
        rw [Polynomial.sum_def]
        have hsub : (divByMonic (collBasis K h ω i * collBasis K h ω k)
            (FPoly (RatFunc.X : RatFunc ℂ) K)).support ⊆ range K := by
          intro j hj
          rw [mem_range]
          have hle : j ≤ (divByMonic (collBasis K h ω i * collBasis K h ω k)
              (FPoly (RatFunc.X : RatFunc ℂ) K)).natDegree :=
            le_natDegree_of_mem_supp j hj
          have hdeg_q := divByMonic_natDegree_le_sub
            (collBasis K h ω i * collBasis K h ω k) (FPoly (RatFunc.X : RatFunc ℂ) K)
            (FPoly_monic _ K)
          have hdeg_i := collBasis_natDegree_lt K h hh ω i
          have hdeg_k := collBasis_natDegree_lt K h hh ω k
          have hdeg_mul := natDegree_mul_le (p := collBasis K h ω i) (q := collBasis K h ω k)
          have hdeg_F := FPoly_natDegree (RatFunc.X : RatFunc ℂ) K
          have hKpos : 1 ≤ K := by have := i.2; omega
          omega
        refine sum_subset hsub fun j _ hj => ?_
        rw [mem_support_iff, not_not] at hj
        rw [hj, zero_mul]
      -- Helper: for `s.1 ≤ u` and `u ≤ j`, `((X^s * G_k) /ₘ F_K).coeff j = 0`.
      have hcoeff_zero_of_le : ∀ (s k : Fin K) (j : ℕ), s.1 ≤ u → u ≤ j →
          (divByMonic (Polynomial.X ^ s.1 * collBasis K h ω k)
              (FPoly (RatFunc.X : RatFunc ℂ) K)).coeff j = 0 := by
        intro s k j hsu huj
        by_cases hq0 : divByMonic (Polynomial.X ^ s.1 * collBasis K h ω k)
            (FPoly (RatFunc.X : RatFunc ℂ) K) = 0
        · rw [hq0, coeff_zero]
        · refine coeff_eq_zero_of_natDegree_lt ?_
          have hdeg_q := divByMonic_natDegree_le_sub
            (Polynomial.X ^ s.1 * collBasis K h ω k) (FPoly (RatFunc.X : RatFunc ℂ) K)
            (FPoly_monic _ K)
          have hdeg_k := collBasis_natDegree_lt K h hh ω k
          have hdeg_mul : (Polynomial.X ^ s.1 * collBasis K h ω k).natDegree ≤
              s.1 + (collBasis K h ω k).natDegree := by
            calc (Polynomial.X ^ s.1 * collBasis K h ω k).natDegree
                ≤ (Polynomial.X ^ s.1 : Polynomial (RatFunc ℂ)).natDegree +
                    (collBasis K h ω k).natDegree := natDegree_mul_le
              _ ≤ s.1 + (collBasis K h ω k).natDegree := by simp
          have hdeg_F := FPoly_natDegree (RatFunc.X : RatFunc ℂ) K
          have hKpos : 1 ≤ K := by have := k.2; omega
          omega
      -- Entrywise decomposition `Msc i k = Nreg i k + C ((locUnit ω)⁻¹) * ∑ s ∈ S, U s i * V s k`.
      have hMsc_eq : Msc = Matrix.of fun i k : Fin K =>
          Nreg i k + Polynomial.C ((locUnit ω)⁻¹) * ∑ s ∈ S, U s i * V s k := by
        refine Matrix.ext fun i k => ?_
        simp only [Msc, Nreg, MG, Matrix.of_apply, LPolyX_eq_Q_add_P]
        have hsplit_sum : LPolyX_Q K (collBasis K h ω i * collBasis K h ω k) =
            Qlow i k + Polynomial.C (∑ j ∈ Ico u K,
              ((divByMonic (collBasis K h ω i * collBasis K h ω k)
                  (FPoly (RatFunc.X : RatFunc ℂ) K)).coeff j) *
                muVal (RatFunc.X : RatFunc ℂ) j) := by
          rw [hQ_range i k]
          dsimp only [Qlow]
          rw [← Polynomial.C_add]
          congr 1
          have hunion : range K = range (min u K) ∪ Ico u K := by
            ext j; simp only [mem_range, mem_union, mem_Ico]; omega
          have hdisj : Disjoint (range (min u K)) (Ico u K) := by
            rw [disjoint_left]
            intro j hj1 hj2
            simp only [mem_range, mem_Ico] at hj1 hj2
            omega
          rw [hunion, sum_union hdisj]
        rw [hsplit_sum]
        have htail : α i * β k * Polynomial.C (∑ j ∈ Ico u K,
              ((divByMonic (collBasis K h ω i * collBasis K h ω k)
                  (FPoly (RatFunc.X : RatFunc ℂ) K)).coeff j) *
                muVal (RatFunc.X : RatFunc ℂ) j) =
            Polynomial.C ((locUnit ω)⁻¹) * ∑ s ∈ S, U s i * V s k := by
          have hdiv_exp : divByMonic (collBasis K h ω i * collBasis K h ω k)
              (FPoly (RatFunc.X : RatFunc ℂ) K) =
              ∑ s : Fin K, Polynomial.C (B i s) *
                divByMonic (Polynomial.X ^ s.1 * collBasis K h ω k)
                  (FPoly (RatFunc.X : RatFunc ℂ) K) := by
            conv_lhs => rw [collBasis_eq_sum_collMatrix K h hh ω i]
            rw [sum_mul, divByMonic_sum_left _ _ _ (FPoly_monic _ K)]
            refine sum_congr rfl fun s _ => ?_
            rw [mul_assoc, divByMonic_C_mul_left _ _ _ (FPoly_monic _ K)]
          have hcoeff_S : ∀ j ∈ Ico u K,
              (divByMonic (collBasis K h ω i * collBasis K h ω k)
                  (FPoly (RatFunc.X : RatFunc ℂ) K)).coeff j =
              ∑ s ∈ S, B i s *
                (divByMonic (Polynomial.X ^ s.1 * collBasis K h ω k)
                  (FPoly (RatFunc.X : RatFunc ℂ) K)).coeff j := by
            intro j hj
            have huj : u ≤ j := (mem_Ico.mp hj).1
            rw [hdiv_exp, finsetSum_coeff]
            simp_rw [coeff_C_mul]
            symm
            refine sum_subset (filter_subset _ _) fun s _ hs => ?_
            simp only [S, mem_filter, mem_univ, true_and, not_le] at hs
            rw [hcoeff_zero_of_le s k j (by omega) huj, mul_zero]
          have hlu : locUnit ω ≠ 0 := locUnit_ne_zero ω
          simp only [α, β, U, V, ← Polynomial.C_mul, ← map_sum]
          congr 1
          calc (locUnit ω) ^ rW i * (locUnit ω) ^ cW k *
                ∑ j ∈ Ico u K,
                  ((divByMonic (collBasis K h ω i * collBasis K h ω k)
                      (FPoly (RatFunc.X : RatFunc ℂ) K)).coeff j) *
                    muVal (RatFunc.X : RatFunc ℂ) j
              = (locUnit ω) ^ rW i * (locUnit ω) ^ cW k *
                  ∑ j ∈ Ico u K,
                    (∑ s ∈ S, B i s *
                      ((divByMonic (Polynomial.X ^ s.1 * collBasis K h ω k)
                          (FPoly (RatFunc.X : RatFunc ℂ) K)).coeff j)) *
                    muVal (RatFunc.X : RatFunc ℂ) j := by
                congr 1
                refine sum_congr rfl fun j hj => by rw [hcoeff_S j hj]
            _ = (locUnit ω) ^ rW i * (locUnit ω) ^ cW k *
                  ∑ s ∈ S, B i s *
                    ∑ j ∈ Ico u K,
                      ((divByMonic (Polynomial.X ^ s.1 * collBasis K h ω k)
                          (FPoly (RatFunc.X : RatFunc ℂ) K)).coeff j) *
                        muVal (RatFunc.X : RatFunc ℂ) j := by
                congr 1
                trans (∑ j ∈ Ico u K, ∑ s ∈ S, B i s *
                    ((divByMonic (Polynomial.X ^ s.1 * collBasis K h ω k)
                        (FPoly (RatFunc.X : RatFunc ℂ) K)).coeff j) *
                      muVal (RatFunc.X : RatFunc ℂ) j)
                · refine sum_congr rfl fun j _ => sum_mul _ _ _
                · rw [sum_comm]
                  refine sum_congr rfl fun s _ => ?_
                  rw [mul_sum]
                  refine sum_congr rfl fun j _ => by ring
            _ = (locUnit ω)⁻¹ * ∑ s ∈ S,
                  ((locUnit ω) ^ rW i * B i s) *
                  ((locUnit ω) ^ cW k *
                    ∑ j ∈ Ico u K,
                      ((divByMonic (Polynomial.X ^ s.1 * collBasis K h ω k)
                          (FPoly (RatFunc.X : RatFunc ℂ) K)).coeff j) *
                        (locUnit ω * muVal (RatFunc.X : RatFunc ℂ) j)) := by
                rw [mul_sum, mul_sum]
                refine sum_congr rfl fun s _ => ?_
                have hinner : ∑ j ∈ Ico u K,
                      ((divByMonic (Polynomial.X ^ s.1 * collBasis K h ω k)
                          (FPoly (RatFunc.X : RatFunc ℂ) K)).coeff j) *
                        (locUnit ω * muVal (RatFunc.X : RatFunc ℂ) j) =
                    locUnit ω * ∑ j ∈ Ico u K,
                      ((divByMonic (Polynomial.X ^ s.1 * collBasis K h ω k)
                          (FPoly (RatFunc.X : RatFunc ℂ) K)).coeff j) *
                        muVal (RatFunc.X : RatFunc ℂ) j := by
                  rw [mul_sum]
                  refine sum_congr rfl fun j _ => by ring
                rw [hinner]
                field_simp [hlu]
        linear_combination htail
      -- Regularity of `Nreg`, `U`, `V`.
      have hNreg : ∀ i k : Fin K, PolyIsLocReg ω (Nreg i k) := by
        intro i k
        simp only [Nreg, Matrix.of_apply]
        rw [mul_add]
        refine polyIsLocReg_add ?_ ?_
        · refine polyIsLocReg_mul (polyIsLocReg_mul
            (polyIsLocReg_C (isLocReg_pow (isLocReg_locUnit ω) _))
            (polyIsLocReg_C (isLocReg_pow (isLocReg_locUnit ω) _))) ?_
          refine polyIsLocReg_C ?_
          have hqreg : PolyIsLocReg ω
              (divByMonic (collBasis K h ω i * collBasis K h ω k)
                (FPoly (RatFunc.X : RatFunc ℂ) K)) :=
            polyIsLocReg_divByMonic _ _ (FPoly_monic _ K) (polyIsLocReg_FPoly ω K) (hGreg i k)
          refine isLocReg_sum _ _ fun j hj => ?_
          have hju : j < d / 4 := by
            have := mem_range.mp hj; omega
          exact isLocReg_mul (hqreg j) (isLocReg_primRoot_muVal_of_lt hω hju)
        · rw [← polyHasOrdGe_zero_iff]
          have hα : PolyHasOrdGe ω (rW i : ℤ) (α i) := by
            refine polyHasOrdGe_C ?_
            simpa only [zpow_natCast] using hasOrdGe_locUnit_zpow ω (rW i : ℤ)
          have hβ : PolyHasOrdGe ω (cW k : ℤ) (β k) := by
            refine polyHasOrdGe_C ?_
            simpa only [zpow_natCast] using hasOrdGe_locUnit_zpow ω (cW k : ℤ)
          have hmul := polyHasOrdGe_mul (polyHasOrdGe_mul hα hβ) (hP_ord i k)
          have h0 : (rW i : ℤ) + (cW k : ℤ) + -((rW i + cW k : ℕ) : ℤ) = 0 := by push_cast; ring
          rwa [h0] at hmul
      have hUreg : ∀ s ∈ S, ∀ i : Fin K, PolyIsLocReg ω (U s i) := by
        intro s _ i
        refine polyIsLocReg_C (isLocReg_mul (isLocReg_pow (isLocReg_locUnit ω) _) ?_)
        exact collBasis_polyIsLocReg K h ω i s.1
      have hVreg : ∀ s ∈ S, ∀ k : Fin K, PolyIsLocReg ω (V s k) := by
        intro s _ k
        refine polyIsLocReg_C (isLocReg_mul (isLocReg_pow (isLocReg_locUnit ω) _) ?_)
        have hqreg : PolyIsLocReg ω
            (divByMonic (Polynomial.X ^ s.1 * collBasis K h ω k)
              (FPoly (RatFunc.X : RatFunc ℂ) K)) :=
          polyIsLocReg_divByMonic _ _ (FPoly_monic _ K) (polyIsLocReg_FPoly ω K)
            (polyIsLocReg_mul (polyIsLocReg_X_pow ω s.1) (collBasis_polyIsLocReg K h ω k))
        refine isLocReg_sum _ _ fun j _ => ?_
        have hmu : IsLocReg ω (locUnit ω * muVal (RatFunc.X : RatFunc ℂ) j) := by
          have := hasOrdGe_primRoot_muVal hd hω j
          unfold HasOrdGe at this
          simpa [mul_comm] using this
        exact isLocReg_mul (hqreg j) hmu
      have hMsc_ord : PolyHasOrdGe ω (-(S.card : ℤ)) Msc.det := by
        rw [hMsc_eq]
        exact polyHasOrdGe_det_add_low_rank Nreg hNreg S U V hUreg hVreg
      -- Unscale `Msc.det = C ((locUnit ω) ^ R_odd K (d / 2)) * MG.det`.
      have hdet_eq : Msc.det = Polynomial.C ((locUnit ω) ^ R_odd K (d / 2)) * MG.det := by
        change (Matrix.of fun i k => α i * β k * MG i k).det = _
        rw [det_scale_rows_cols]
        congr 1
        have h1 : ∏ i : Fin K, α i = Polynomial.C ((locUnit ω) ^ (∑ i : Fin K, rW i)) := by
          simp only [α, ← map_prod, prod_pow_eq_pow_sum]
        have h2 : ∏ k : Fin K, β k = Polynomial.C ((locUnit ω) ^ (∑ k : Fin K, cW k)) := by
          simp only [β, ← map_prod, prod_pow_eq_pow_sum]
        rw [h1, h2, ← Polynomial.C_mul, ← pow_add, ← sum_add_distrib, hsumW]
      have hlu : locUnit ω ≠ 0 := locUnit_ne_zero ω
      have hMG_unsc : MG.det =
          Polynomial.C ((locUnit ω) ^ (-(R_odd K (d / 2) : ℤ))) * Msc.det := by
        rw [hdet_eq, ← mul_assoc, ← Polynomial.C_mul]
        have hcancel : (locUnit ω) ^ (-(R_odd K (d / 2) : ℤ)) * (locUnit ω) ^ R_odd K (d / 2) = 1 := by
          rw [zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_ne_zero _ hlu)]
        rw [hcancel, map_one, one_mul]
      rw [hraw, hMG_unsc]
      have hmul := polyHasOrdGe_mul (polyHasOrdGe_C (hasOrdGe_locUnit_zpow ω (-(R_odd K (d / 2) : ℤ))))
        hMsc_ord
      have hexp : -(R_odd K (d / 2) : ℤ) + -(S.card : ℤ) =
          -((R_odd K (d / 2) + (K - d / 4 - 1) : ℕ) : ℤ) := by
        rw [hScard]; push_cast; ring
      rwa [hexp] at hmul

/-! ### Section 3.5: Integer Polynomial Construction `PK K ∈ ℤ[t][X]` and Specialization Bridge -/

noncomputable def zCast : Polynomial ℤ →+* RatFunc ℂ :=
  (algebraMap (Polynomial ℂ) (RatFunc ℂ)).comp (Polynomial.mapRingHom (Int.castRingHom ℂ))

private lemma zCast_apply (P : Polynomial ℤ) :
    zCast P = algebraMap (Polynomial ℂ) (RatFunc ℂ) (P.map (Int.castRingHom ℂ)) := rfl

private lemma zCast_X : zCast X = (RatFunc.X : RatFunc ℂ) := by
  simp [zCast_apply]

private lemma zCast_injective : Function.Injective zCast :=
  ratFunc_algebraMap_injective.comp (map_injective _ Int.cast_injective)

private lemma zCast_ne_zero {P : Polynomial ℤ} (hP : P ≠ 0) : zCast P ≠ 0 := by
  intro h0
  exact hP (zCast_injective (h0.trans (map_zero zCast).symm))

private lemma isLocReg_zCast (ω : ℂ) (P : Polynomial ℤ) : IsLocReg ω (zCast P) :=
  isLocReg_algebraMap ω (P.map (Int.castRingHom ℂ))

private lemma locEval_zCast (ω : ℂ) (P : Polynomial ℤ) :
    locEval ω (zCast P) = P.eval₂ (Int.castRingHom ℂ) ω := by
  rw [zCast_apply, locEval_algebraMap, eval_map]

/-- Predicate asserting that `f ∈ RatFunc ℂ` has integer numerator and denominator of the form
`X^M * ∏_{d=1}^{4K} Φ_d^(A d)` in `ℤ[X]`. -/
def HasIntCycloDenom (K : ℕ) (f : RatFunc ℂ) : Prop :=
  ∃ (N : Polynomial ℤ) (M : ℕ) (A : ℕ → ℕ),
    f = zCast N / zCast (X ^ M * ∏ d ∈ Icc 1 (4 * K), Polynomial.cyclotomic d ℤ ^ A d)

private lemma cycloDenom_monic (K M : ℕ) (A : ℕ → ℕ) :
    (X ^ M * ∏ d ∈ Icc 1 (4 * K), Polynomial.cyclotomic d ℤ ^ A d).Monic :=
  (monic_X_pow M).mul
    (monic_prod_of_monic _ _ fun d _ => (Polynomial.cyclotomic.monic d ℤ).pow (A d))

private lemma cycloDenom_ne_zero (K M : ℕ) (A : ℕ → ℕ) :
    (X ^ M * ∏ d ∈ Icc 1 (4 * K), Polynomial.cyclotomic d ℤ ^ A d) ≠ 0 :=
  (cycloDenom_monic K M A).ne_zero

private lemma hasIntCycloDenom_zCast (K : ℕ) (N : Polynomial ℤ) :
    HasIntCycloDenom K (zCast N) := by
  refine ⟨N, 0, fun _ => 0, ?_⟩
  simp

private lemma hasIntCycloDenom_zero (K : ℕ) : HasIntCycloDenom K 0 := by
  simpa using hasIntCycloDenom_zCast K 0

private lemma hasIntCycloDenom_one (K : ℕ) : HasIntCycloDenom K 1 := by
  simpa using hasIntCycloDenom_zCast K 1

private lemma hasIntCycloDenom_neg {K : ℕ} {f : RatFunc ℂ} (hf : HasIntCycloDenom K f) :
    HasIntCycloDenom K (-f) := by
  rcases hf with ⟨N, M, A, rfl⟩
  refine ⟨-N, M, A, ?_⟩
  rw [map_neg]; ring

private lemma hasIntCycloDenom_add {K : ℕ} {f g : RatFunc ℂ}
    (hf : HasIntCycloDenom K f) (hg : HasIntCycloDenom K g) :
    HasIntCycloDenom K (f + g) := by
  rcases hf with ⟨N₁, M₁, A₁, rfl⟩
  rcases hg with ⟨N₂, M₂, A₂, rfl⟩
  set D₁ := X ^ M₁ * ∏ d ∈ Icc 1 (4 * K), Polynomial.cyclotomic d ℤ ^ A₁ d
  set D₂ := X ^ M₂ * ∏ d ∈ Icc 1 (4 * K), Polynomial.cyclotomic d ℤ ^ A₂ d
  have hD₁ : zCast D₁ ≠ 0 := zCast_ne_zero (cycloDenom_ne_zero K M₁ A₁)
  have hD₂ : zCast D₂ ≠ 0 := zCast_ne_zero (cycloDenom_ne_zero K M₂ A₂)
  refine ⟨N₁ * D₂ + N₂ * D₁, M₁ + M₂, fun d => A₁ d + A₂ d, ?_⟩
  have hDmul : D₁ * D₂ = X ^ (M₁ + M₂) *
      ∏ d ∈ Icc 1 (4 * K), Polynomial.cyclotomic d ℤ ^ (A₁ d + A₂ d) := by
    dsimp only [D₁, D₂]
    have hprod : (∏ d ∈ Icc 1 (4 * K), Polynomial.cyclotomic d ℤ ^ A₁ d) *
        (∏ d ∈ Icc 1 (4 * K), Polynomial.cyclotomic d ℤ ^ A₂ d) =
        ∏ d ∈ Icc 1 (4 * K), Polynomial.cyclotomic d ℤ ^ (A₁ d + A₂ d) := by
      rw [← prod_mul_distrib]
      refine prod_congr rfl fun d _ => (pow_add _ _ _).symm
    rw [pow_add, ← hprod]; ring
  have hadd : zCast (N₁ * D₂ + N₂ * D₁) = zCast N₁ * zCast D₂ + zCast N₂ * zCast D₁ := by
    rw [map_add, map_mul zCast N₁ D₂, map_mul zCast N₂ D₁]
  have hmul : zCast (D₁ * D₂) = zCast D₁ * zCast D₂ := map_mul zCast D₁ D₂
  rw [← hDmul, hadd, hmul]
  change zCast N₁ / zCast D₁ + zCast N₂ / zCast D₂ =
    (zCast N₁ * zCast D₂ + zCast N₂ * zCast D₁) / (zCast D₁ * zCast D₂)
  field_simp [hD₁, hD₂]

private lemma hasIntCycloDenom_sub {K : ℕ} {f g : RatFunc ℂ}
    (hf : HasIntCycloDenom K f) (hg : HasIntCycloDenom K g) :
    HasIntCycloDenom K (f - g) := by
  rw [sub_eq_add_neg]; exact hasIntCycloDenom_add hf (hasIntCycloDenom_neg hg)

private lemma hasIntCycloDenom_mul {K : ℕ} {f g : RatFunc ℂ}
    (hf : HasIntCycloDenom K f) (hg : HasIntCycloDenom K g) :
    HasIntCycloDenom K (f * g) := by
  rcases hf with ⟨N₁, M₁, A₁, rfl⟩
  rcases hg with ⟨N₂, M₂, A₂, rfl⟩
  set D₁ := X ^ M₁ * ∏ d ∈ Icc 1 (4 * K), Polynomial.cyclotomic d ℤ ^ A₁ d
  set D₂ := X ^ M₂ * ∏ d ∈ Icc 1 (4 * K), Polynomial.cyclotomic d ℤ ^ A₂ d
  refine ⟨N₁ * N₂, M₁ + M₂, fun d => A₁ d + A₂ d, ?_⟩
  have hDmul : D₁ * D₂ = X ^ (M₁ + M₂) *
      ∏ d ∈ Icc 1 (4 * K), Polynomial.cyclotomic d ℤ ^ (A₁ d + A₂ d) := by
    dsimp only [D₁, D₂]
    have hprod : (∏ d ∈ Icc 1 (4 * K), Polynomial.cyclotomic d ℤ ^ A₁ d) *
        (∏ d ∈ Icc 1 (4 * K), Polynomial.cyclotomic d ℤ ^ A₂ d) =
        ∏ d ∈ Icc 1 (4 * K), Polynomial.cyclotomic d ℤ ^ (A₁ d + A₂ d) := by
      rw [← prod_mul_distrib]
      refine prod_congr rfl fun d _ => (pow_add _ _ _).symm
    rw [pow_add, ← hprod]; ring
  rw [← hDmul, map_mul zCast N₁ N₂, map_mul zCast D₁ D₂]
  change (zCast N₁ / zCast D₁) * (zCast N₂ / zCast D₂) =
    (zCast N₁ * zCast N₂) / (zCast D₁ * zCast D₂)
  ring

private lemma hasIntCycloDenom_pow {K : ℕ} {f : RatFunc ℂ} (hf : HasIntCycloDenom K f) (n : ℕ) :
    HasIntCycloDenom K (f ^ n) := by
  induction n with
  | zero => simpa using hasIntCycloDenom_one K
  | succ n ih => rw [pow_succ]; exact hasIntCycloDenom_mul ih hf

private lemma hasIntCycloDenom_sum {ι : Type*} {K : ℕ} (s : Finset ι) (f : ι → RatFunc ℂ)
    (hf : ∀ i ∈ s, HasIntCycloDenom K (f i)) : HasIntCycloDenom K (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasIntCycloDenom_zero K
  | insert i s hi ih =>
    rw [sum_insert hi]
    exact hasIntCycloDenom_add (hf i (mem_insert_self i s))
      (ih fun j hj => hf j (mem_insert_of_mem hj))

private lemma hasIntCycloDenom_prod {ι : Type*} {K : ℕ} (s : Finset ι) (f : ι → RatFunc ℂ)
    (hf : ∀ i ∈ s, HasIntCycloDenom K (f i)) : HasIntCycloDenom K (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasIntCycloDenom_one K
  | insert i s hi ih =>
    rw [prod_insert hi]
    exact hasIntCycloDenom_mul (hf i (mem_insert_self i s))
      (ih fun j hj => hf j (mem_insert_of_mem hj))

private lemma hasIntCycloDenom_inv_X_pow_sub_one (K m : ℕ) (hm1 : 1 ≤ m) (hm4K : m ≤ 4 * K) :
    HasIntCycloDenom K (((RatFunc.X : RatFunc ℂ) ^ m - 1)⁻¹) := by
  classical
  let A : ℕ → ℕ := fun d => if d ∈ m.divisors then 1 else 0
  have hprod : ∏ d ∈ Icc 1 (4 * K), Polynomial.cyclotomic d ℤ ^ A d =
      X ^ m - 1 := by
    have hsub : m.divisors ⊆ Icc 1 (4 * K) := by
      intro d hd
      have hdvd : d ∣ m := Nat.dvd_of_mem_divisors hd
      have hdpos : 0 < d := Nat.pos_of_mem_divisors hd
      have hdle : d ≤ m := Nat.le_of_dvd (by omega) hdvd
      exact mem_Icc.mpr ⟨hdpos, le_trans hdle hm4K⟩
    have hsplit : ∏ d ∈ Icc 1 (4 * K), Polynomial.cyclotomic d ℤ ^ A d =
        ∏ d ∈ m.divisors, Polynomial.cyclotomic d ℤ ^ A d := by
      symm
      refine Finset.prod_subset hsub fun d _ hd => ?_
      simp only [A, if_neg hd, pow_zero]
    rw [hsplit]
    calc ∏ d ∈ m.divisors, Polynomial.cyclotomic d ℤ ^ A d
        = ∏ d ∈ m.divisors, Polynomial.cyclotomic d ℤ := by
            refine prod_congr rfl fun d hd => by simp only [A, if_pos hd, pow_one]
      _ = X ^ m - 1 := prod_cyclotomic_eq_X_pow_sub_one (by omega) ℤ
  refine ⟨1, 0, A, ?_⟩
  rw [pow_zero, one_mul, hprod, map_one, map_sub, map_pow, zCast_X, map_one, one_div]

private lemma hasIntCycloDenom_inv_X_pow (K m : ℕ) :
    HasIntCycloDenom K (((RatFunc.X : RatFunc ℂ) ^ m)⁻¹) := by
  refine ⟨1, m, fun _ => 0, ?_⟩
  simp [zCast_X, one_div]

private lemma hasIntCycloDenom_muVal (K j : ℕ) (hj : j < K) :
    HasIntCycloDenom K (muVal (RatFunc.X : RatFunc ℂ) j) := by
  unfold muVal
  split_ifs with hj0
  · exact hasIntCycloDenom_zero K
  · have h4j1 : 1 ≤ 4 * j := by omega
    have h4jK : 4 * j ≤ 4 * K := by omega
    have hnum_ne : (RatFunc.X : RatFunc ℂ) ^ (2 * j) - 1 ≠ 0 := by
      have hpoly : (X ^ (2 * j) - 1 : Polynomial ℤ) ≠ 0 := by
        intro h0
        have he := congrArg (Polynomial.eval (0 : ℤ)) h0
        have h2j : 2 * j ≠ 0 := by omega
        simp [zero_pow h2j] at he
      have := zCast_ne_zero hpoly
      simpa [zCast_X] using this
    have h1_ne : 1 + (RatFunc.X : RatFunc ℂ) ^ (2 * j) ≠ 0 := by
      have hpoly : (1 + X ^ (2 * j) : Polynomial ℤ) ≠ 0 := by
        intro h0
        have he := congrArg (Polynomial.eval (0 : ℤ)) h0
        have h2j : 2 * j ≠ 0 := by omega
        simp [zero_pow h2j] at he
      have := zCast_ne_zero hpoly
      simpa [zCast_X] using this
    have hrew : (j : RatFunc ℂ) * (RatFunc.X : RatFunc ℂ) ^ j / (1 + (RatFunc.X : RatFunc ℂ) ^ (2 * j)) =
        zCast (C (j : ℤ) * X ^ j * (X ^ (2 * j) - 1)) *
          ((RatFunc.X : RatFunc ℂ) ^ (4 * j) - 1)⁻¹ := by
      have hfac : (1 + (RatFunc.X : RatFunc ℂ) ^ (2 * j)) * ((RatFunc.X : RatFunc ℂ) ^ (2 * j) - 1) =
          (RatFunc.X : RatFunc ℂ) ^ (4 * j) - 1 := by
        have h4 : (RatFunc.X : RatFunc ℂ) ^ (4 * j) = ((RatFunc.X : RatFunc ℂ) ^ (2 * j)) ^ 2 := by
          rw [← pow_mul]; congr 1; ring
        rw [h4]; ring
      have hCj : zCast (C (j : ℤ)) = (j : RatFunc ℂ) := by
        simp [zCast]
      rw [map_mul, map_mul, map_sub, map_pow, map_pow, map_one, zCast_X, hCj, ← hfac]
      field_simp [h1_ne, hnum_ne]
    rw [hrew]
    exact hasIntCycloDenom_mul (hasIntCycloDenom_zCast K _)
      (hasIntCycloDenom_inv_X_pow_sub_one K (4 * j) h4j1 h4jK)

private lemma hasIntCycloDenom_SVal (K a : ℕ) (ha : a < K) :
    HasIntCycloDenom K (SVal (RatFunc.X : RatFunc ℂ) (a + 1)) := by
  unfold SVal
  refine hasIntCycloDenom_sum (range (a + 1)) _ fun j hj => ?_
  have hj' : j < a + 1 := mem_range.mp hj
  rw [div_eq_mul_inv, ← inv_pow]
  have hnum : HasIntCycloDenom K ((-1 : RatFunc ℂ) ^ j * (RatFunc.X : RatFunc ℂ) ^ (2 * j + 1)) := by
    have : (-1 : RatFunc ℂ) ^ j * (RatFunc.X : RatFunc ℂ) ^ (2 * j + 1) =
        zCast ((-1 : Polynomial ℤ) ^ j * X ^ (2 * j + 1)) := by
      simp [zCast_X]
    rw [this]; exact hasIntCycloDenom_zCast K _
  exact hasIntCycloDenom_mul hnum
    (hasIntCycloDenom_pow (hasIntCycloDenom_inv_X_pow_sub_one K (2 * j + 1) (by omega) (by omega)) 2)

private lemma hasIntCycloDenom_rNode_sub_inv (K : ℕ) (a b : Fin K) (hne : a ≠ b) :
    HasIntCycloDenom K ((rNode (RatFunc.X : RatFunc ℂ) a.1 - rNode (RatFunc.X : RatFunc ℂ) b.1)⁻¹) := by
  have hne' : a.1 ≠ b.1 := fun h => hne (Fin.ext h)
  rcases lt_or_gt_of_ne hne' with hlt | hgt
  · have hrew : rNode (RatFunc.X : RatFunc ℂ) a.1 - rNode (RatFunc.X : RatFunc ℂ) b.1 =
        -((RatFunc.X : RatFunc ℂ) ^ (2 * (a.1 + 1)) *
          ((RatFunc.X : RatFunc ℂ) ^ (2 * (b.1 - a.1)) - 1)) := by
      unfold rNode
      have hexp : 2 * (a.1 + 1) + 2 * (b.1 - a.1) = 2 * (b.1 + 1) := by omega
      rw [mul_sub, mul_one, ← pow_add, hexp]; ring
    have hinv : (rNode (RatFunc.X : RatFunc ℂ) a.1 - rNode (RatFunc.X : RatFunc ℂ) b.1)⁻¹ =
        -(((RatFunc.X : RatFunc ℂ) ^ (2 * (a.1 + 1)))⁻¹ *
          ((RatFunc.X : RatFunc ℂ) ^ (2 * (b.1 - a.1)) - 1)⁻¹) := by
      rw [hrew]
      have h1 : (RatFunc.X : RatFunc ℂ) ^ (2 * (a.1 + 1)) ≠ 0 := by
        simpa [zCast_X] using zCast_ne_zero (pow_ne_zero (2 * (a.1 + 1)) (Polynomial.X_ne_zero (R := ℤ)))
      have h2 : (RatFunc.X : RatFunc ℂ) ^ (2 * (b.1 - a.1)) - 1 ≠ 0 := by
        have hpoly : (X ^ (2 * (b.1 - a.1)) - 1 : Polynomial ℤ) ≠ 0 := by
          intro h0
          have he := congrArg (Polynomial.eval (0 : ℤ)) h0
          simp [zero_pow (by omega : 2 * (b.1 - a.1) ≠ 0)] at he
        simpa [zCast_X] using zCast_ne_zero hpoly
      field_simp [h1, h2]
    rw [hinv]
    exact hasIntCycloDenom_neg (hasIntCycloDenom_mul (hasIntCycloDenom_inv_X_pow K _)
      (hasIntCycloDenom_inv_X_pow_sub_one K (2 * (b.1 - a.1)) (by omega) (by omega)))
  · have hrew : rNode (RatFunc.X : RatFunc ℂ) a.1 - rNode (RatFunc.X : RatFunc ℂ) b.1 =
        (RatFunc.X : RatFunc ℂ) ^ (2 * (b.1 + 1)) *
          ((RatFunc.X : RatFunc ℂ) ^ (2 * (a.1 - b.1)) - 1) := by
      unfold rNode
      have hexp : 2 * (b.1 + 1) + 2 * (a.1 - b.1) = 2 * (a.1 + 1) := by omega
      rw [mul_sub, mul_one, ← pow_add, hexp]
    rw [hrew, mul_inv]
    exact hasIntCycloDenom_mul (hasIntCycloDenom_inv_X_pow K _)
      (hasIntCycloDenom_inv_X_pow_sub_one K (2 * (a.1 - b.1)) (by omega) (by omega))

private lemma coeff_divByMonic_X_pow_FPoly_mem_zCast (K k j : ℕ) :
    ∃ P : Polynomial ℤ,
      (divByMonic (X ^ k) (FPoly (RatFunc.X : RatFunc ℂ) K)).coeff j =
        zCast P := by
  let FZ : Polynomial (Polynomial ℤ) :=
    ∏ a : Fin K, (X - C (X ^ (2 * (a.1 + 1))))
  have hFZ_monic : FZ.Monic :=
    monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _
  have hFZ_map : FZ.map zCast = FPoly (RatFunc.X : RatFunc ℂ) K := by
    simp only [FZ, FPoly, rNode, Polynomial.map_prod, Polynomial.map_sub, map_X]
    refine prod_congr rfl fun a _ => ?_
    simp [map_C, zCast_X]
  let QZ := divByMonic (X ^ k) FZ
  let RZ := modByMonic (X ^ k) FZ
  have hdiv : RZ.map zCast + FPoly (RatFunc.X : RatFunc ℂ) K * QZ.map zCast = X ^ k := by
    rw [← hFZ_map, ← Polynomial.map_mul, ← Polynomial.map_add,
      modByMonic_add_div (X ^ k) FZ, Polynomial.map_pow, map_X]
  have hdeg : (RZ.map zCast).degree < (FPoly (RatFunc.X : RatFunc ℂ) K).degree := by
    calc (RZ.map zCast).degree
        ≤ RZ.degree := degree_map_le
      _ < FZ.degree := degree_modByMonic_lt _ hFZ_monic
      _ = (FPoly (RatFunc.X : RatFunc ℂ) K).degree := by
          rw [← hFZ_map, degree_map_eq_of_leadingCoeff_ne_zero]
          rw [hFZ_monic.leadingCoeff, map_one]; exact one_ne_zero
  have huniq := div_modByMonic_unique (QZ.map zCast) (RZ.map zCast)
    (FPoly_monic _ K) ⟨hdiv, hdeg⟩
  refine ⟨QZ.coeff j, ?_⟩
  rw [huniq.1, coeff_map]

private lemma hasIntCycloDenom_LPolyX_monomial (K k : ℕ) (hk : k < 2 * K) (m : ℕ) :
    HasIntCycloDenom K ((LPolyX K (X ^ k)).coeff m) := by
  unfold LPolyX
  rw [coeff_add, finsetSum_coeff]
  refine hasIntCycloDenom_add ?_ (hasIntCycloDenom_sum Finset.univ _ fun a _ => ?_)
  · rw [coeff_C]
    split_ifs
    · rw [Polynomial.sum_def]
      refine hasIntCycloDenom_sum _ _ fun j hj => ?_
      have hjK : j < K := by
        have hle := le_natDegree_of_mem_supp j hj
        have hdeg_q := divByMonic_natDegree_le_sub (X ^ k : Polynomial (RatFunc ℂ))
          (FPoly (RatFunc.X : RatFunc ℂ) K) (FPoly_monic _ K)
        have hdeg_F := FPoly_natDegree (RatFunc.X : RatFunc ℂ) K
        have hdeg_X : (X ^ k : Polynomial (RatFunc ℂ)).natDegree ≤ k := by simp
        omega
      rcases coeff_divByMonic_X_pow_FPoly_mem_zCast K k j with ⟨P, hP⟩
      rw [hP]
      exact hasIntCycloDenom_mul (hasIntCycloDenom_zCast K P) (hasIntCycloDenom_muVal K j hjK)
    · exact hasIntCycloDenom_zero K
  · rw [coeff_C_mul]
    have hcoeff : HasIntCycloDenom K
        (((X ^ k : Polynomial (RatFunc ℂ)).eval (rNode (RatFunc.X : RatFunc ℂ) a.1) /
          (FPoly (RatFunc.X : RatFunc ℂ) K).derivative.eval (rNode (RatFunc.X : RatFunc ℂ) a.1)) *
          ((-1 : RatFunc ℂ) ^ a.1 / rNode (RatFunc.X : RatFunc ℂ) a.1)) := by
      rw [eval_pow, eval_X, FPoly_derivative_eval_rNode,
        div_eq_mul_inv, div_eq_mul_inv, ← prod_inv_distrib]
      have hrk : HasIntCycloDenom K ((rNode (RatFunc.X : RatFunc ℂ) a.1) ^ k) := by
        have : (rNode (RatFunc.X : RatFunc ℂ) a.1) ^ k = zCast ((X ^ (2 * (a.1 + 1))) ^ k) := by
          simp [rNode, zCast_X]
        rw [this]; exact hasIntCycloDenom_zCast K _
      have hder : HasIntCycloDenom K
          (∏ b ∈ (Finset.univ : Finset (Fin K)).erase a,
            (rNode (RatFunc.X : RatFunc ℂ) a.1 - rNode (RatFunc.X : RatFunc ℂ) b.1)⁻¹) :=
        hasIntCycloDenom_prod _ _ fun b hb =>
          hasIntCycloDenom_rNode_sub_inv K a b (mem_erase.mp hb).1.symm
      have hsign : HasIntCycloDenom K ((-1 : RatFunc ℂ) ^ a.1) := by
        have : (-1 : RatFunc ℂ) ^ a.1 = zCast ((-1 : Polynomial ℤ) ^ a.1) := by simp
        rw [this]; exact hasIntCycloDenom_zCast K _
      have hrinv : HasIntCycloDenom K ((rNode (RatFunc.X : RatFunc ℂ) a.1)⁻¹) :=
        hasIntCycloDenom_inv_X_pow K (2 * (a.1 + 1))
      exact hasIntCycloDenom_mul (hasIntCycloDenom_mul hrk hder) (hasIntCycloDenom_mul hsign hrinv)
    have hlin : HasIntCycloDenom K
        ((X - C (SVal (RatFunc.X : RatFunc ℂ) (a.1 + 1))).coeff m) := by
      rw [coeff_sub, coeff_X, coeff_C]
      refine hasIntCycloDenom_sub ?_ ?_
      · split_ifs
        · exact hasIntCycloDenom_one K
        · exact hasIntCycloDenom_zero K
      · split_ifs
        · exact hasIntCycloDenom_SVal K a.1 a.2
        · exact hasIntCycloDenom_zero K
    exact hasIntCycloDenom_mul hcoeff hlin

private lemma hasIntCycloDenom_poly_mul {K : ℕ} {P Q : Polynomial (RatFunc ℂ)}
    (hP : ∀ m, HasIntCycloDenom K (P.coeff m)) (hQ : ∀ m, HasIntCycloDenom K (Q.coeff m)) (m : ℕ) :
    HasIntCycloDenom K ((P * Q).coeff m) := by
  rw [coeff_mul]
  exact hasIntCycloDenom_sum _ _ fun p _ => hasIntCycloDenom_mul (hP p.1) (hQ p.2)

private lemma hasIntCycloDenom_poly_prod {ι : Type*} {K : ℕ} (s : Finset ι)
    (f : ι → Polynomial (RatFunc ℂ)) (hf : ∀ i ∈ s, ∀ m, HasIntCycloDenom K ((f i).coeff m))
    (m : ℕ) : HasIntCycloDenom K ((∏ i ∈ s, f i).coeff m) := by
  classical
  induction s using Finset.induction_on generalizing m with
  | empty =>
    rw [prod_empty, coeff_one]
    split_ifs
    · exact hasIntCycloDenom_one K
    · exact hasIntCycloDenom_zero K
  | insert i s hi ih =>
    rw [prod_insert hi]
    exact hasIntCycloDenom_poly_mul (hf i (mem_insert_self i s))
      (fun k => ih (fun j hj => hf j (mem_insert_of_mem hj)) k) m

private lemma hasIntCycloDenom_DeltaPolyC (K m : ℕ) :
    HasIntCycloDenom K ((DeltaPolyC K).coeff m) := by
  unfold DeltaPolyC
  rw [coeff_C_mul]
  have hpre : HasIntCycloDenom K
      ((-1 : RatFunc ℂ) ^ (K * K) * (RatFunc.X : RatFunc ℂ) ^ (K * K * (K + 1))) := by
    have : (-1 : RatFunc ℂ) ^ (K * K) * (RatFunc.X : RatFunc ℂ) ^ (K * K * (K + 1)) =
        zCast ((-1 : Polynomial ℤ) ^ (K * K) * X ^ (K * K * (K + 1))) := by
      simp [zCast_X]
    rw [this]; exact hasIntCycloDenom_zCast K _
  refine hasIntCycloDenom_mul hpre ?_
  rw [Matrix.det_apply, finsetSum_coeff]
  refine hasIntCycloDenom_sum Finset.univ _ fun σ _ => ?_
  rw [Units.smul_def, zsmul_eq_mul, ← C_eq_intCast, coeff_C_mul]
  have hsign : HasIntCycloDenom K (((Equiv.Perm.sign σ : ℤ) : RatFunc ℂ)) := by
    have : ((Equiv.Perm.sign σ : ℤ) : RatFunc ℂ) =
        zCast (C (Equiv.Perm.sign σ : ℤ)) := by
      simp
    rw [this]; exact hasIntCycloDenom_zCast K _
  refine hasIntCycloDenom_mul hsign ?_
  refine hasIntCycloDenom_poly_prod Finset.univ _ (fun i _ r => ?_) m
  simp only [Matrix.of_apply]
  exact hasIntCycloDenom_LPolyX_monomial K ((σ i).1 + i.1) (by omega) r

private lemma dvd_of_rootMultiplicity_le_complex {G H : Polynomial ℂ} (hG : G ≠ 0) (hH : H ≠ 0)
    (h : ∀ ω : ℂ, Polynomial.rootMultiplicity ω G ≤ Polynomial.rootMultiplicity ω H) :
    G ∣ H := by
  suffices hmain : ∀ n : ℕ, ∀ G H : Polynomial ℂ, G.natDegree ≤ n → G ≠ 0 → H ≠ 0 →
      (∀ ω : ℂ, Polynomial.rootMultiplicity ω G ≤ Polynomial.rootMultiplicity ω H) → G ∣ H from
    hmain G.natDegree G H le_rfl hG hH h
  intro n
  induction n with
  | zero =>
    intro G H hdeg hG0 _ _
    rw [Polynomial.eq_C_of_natDegree_eq_zero (Nat.le_zero.mp hdeg)] at hG0 ⊢
    have hc : G.coeff 0 ≠ 0 := fun h0 => hG0 (by simp [h0])
    refine ⟨C (G.coeff 0)⁻¹ * H, ?_⟩
    rw [← mul_assoc, ← Polynomial.C_mul, mul_inv_cancel₀ hc, map_one, one_mul]
  | succ n ih =>
    intro G H hdeg hG0 hH0 hmult
    by_cases h0 : G.natDegree = 0
    · exact ih G H (by omega) hG0 hH0 hmult
    · have hpos : 0 < G.degree := by
        rw [degree_eq_natDegree hG0]
        exact_mod_cast Nat.pos_of_ne_zero h0
      obtain ⟨ω, hω⟩ := Complex.exists_root hpos
      have hGrm : 1 ≤ Polynomial.rootMultiplicity ω G :=
        Nat.succ_le_of_lt ((rootMultiplicity_pos hG0).mpr hω)
      have hHrm : 1 ≤ Polynomial.rootMultiplicity ω H := le_trans hGrm (hmult ω)
      have hHroot : H.IsRoot ω := (rootMultiplicity_pos hH0).mp (by omega)
      rcases dvd_iff_isRoot.mpr hω with ⟨G', hG'⟩
      rcases dvd_iff_isRoot.mpr hHroot with ⟨H', hH'⟩
      have hG'0 : G' ≠ 0 := fun h => hG0 (by rw [hG', h, mul_zero])
      have hH'0 : H' ≠ 0 := fun h => hH0 (by rw [hH', h, mul_zero])
      have hG'deg : G'.natDegree ≤ n := by
        have hnd := congrArg Polynomial.natDegree hG'
        rw [natDegree_mul (X_sub_C_ne_zero ω) hG'0,
          natDegree_X_sub_C] at hnd
        omega
      have hmult' : ∀ z : ℂ, Polynomial.rootMultiplicity z G' ≤ Polynomial.rootMultiplicity z H' := by
        intro z
        have h1 := hmult z
        rw [hG', hH',
          rootMultiplicity_mul (mul_ne_zero (X_sub_C_ne_zero ω) hG'0),
          rootMultiplicity_mul (mul_ne_zero (X_sub_C_ne_zero ω) hH'0)] at h1
        omega
      rcases ih G' H' hG'deg hG'0 hH'0 hmult' with ⟨Q, hQ⟩
      refine ⟨Q, ?_⟩
      rw [hH', hG', hQ]; ring

private lemma dvd_of_map_complex_dvd_of_monic {Q P : Polynomial ℤ} (hQ : Q.Monic)
    (hdvd : Q.map (Int.castRingHom ℂ) ∣ P.map (Int.castRingHom ℂ)) :
    Q ∣ P := by
  let r := modByMonic P Q
  let q := divByMonic P Q
  have hdiv : r + Q * q = P := modByMonic_add_div P Q
  have hr_dvd : Q.map (Int.castRingHom ℂ) ∣ r.map (Int.castRingHom ℂ) := by
    have hmap : r.map (Int.castRingHom ℂ) =
        P.map (Int.castRingHom ℂ) - Q.map (Int.castRingHom ℂ) * q.map (Int.castRingHom ℂ) := by
      have := congrArg (Polynomial.map (Int.castRingHom ℂ)) hdiv
      rw [Polynomial.map_add, Polynomial.map_mul] at this
      exact eq_sub_of_add_eq this
    rw [hmap]
    exact dvd_sub hdvd (dvd_mul_right _ _)
  have hr_deg : (r.map (Int.castRingHom ℂ)).degree < (Q.map (Int.castRingHom ℂ)).degree := by
    calc (r.map (Int.castRingHom ℂ)).degree
        ≤ r.degree := degree_map_le
      _ < Q.degree := degree_modByMonic_lt P hQ
      _ = (Q.map (Int.castRingHom ℂ)).degree := by
          rw [degree_map_eq_of_leadingCoeff_ne_zero]
          rw [hQ.leadingCoeff, map_one]; exact one_ne_zero
  have hr_map0 : r.map (Int.castRingHom ℂ) = 0 := by
    by_contra hne
    have hle := degree_le_of_dvd hr_dvd hne
    exact not_lt_of_ge hle hr_deg
  have hr0 : r = 0 := map_injective _ Int.cast_injective (by simpa using hr_map0)
  refine ⟨q, ?_⟩
  rw [← hdiv, hr0, zero_add]

private lemma rootMultiplicity_cyclotomic_complex_of_prim {d : ℕ} (hd : 1 ≤ d) {ω : ℂ}
    (hprim : IsPrimitiveRoot ω d) :
    Polynomial.rootMultiplicity ω (Polynomial.cyclotomic d ℂ) = 1 := by
  have hd0 : d ≠ 0 := by omega
  have hne : Polynomial.cyclotomic d ℂ ≠ 0 := (Polynomial.cyclotomic.monic d ℂ).ne_zero
  have hiff : (Polynomial.cyclotomic d ℂ).IsRoot ω ↔ IsPrimitiveRoot ω d := by
    have : NeZero (d : ℂ) := ⟨Nat.cast_ne_zero.mpr hd0⟩
    exact isRoot_cyclotomic_iff
  have hge1 : 1 ≤ Polynomial.rootMultiplicity ω (Polynomial.cyclotomic d ℂ) :=
    Nat.succ_le_of_lt ((rootMultiplicity_pos hne).mpr (hiff.mpr hprim))
  have hXne : (X ^ d - 1 : Polynomial ℂ) ≠ 0 := by
    intro h0
    have he := congrArg (Polynomial.eval (0 : ℂ)) h0
    simp [zero_pow hd0] at he
  have hdvd : Polynomial.cyclotomic d ℂ ∣ X ^ d - 1 :=
    Polynomial.cyclotomic.dvd_X_pow_sub_one d ℂ
  have hleX : Polynomial.rootMultiplicity ω (Polynomial.cyclotomic d ℂ) ≤
      Polynomial.rootMultiplicity ω (X ^ d - 1) :=
    Polynomial.rootMultiplicity_le_rootMultiplicity_of_dvd hXne hdvd ω
  have hXle1 : Polynomial.rootMultiplicity ω (X ^ d - 1) ≤ 1 := by
    by_contra hgt
    have h2 : 2 ≤ Polynomial.rootMultiplicity ω (X ^ d - 1) := by omega
    have hdvd2 : (X - C ω) ^ 2 ∣ X ^ d - 1 :=
      dvd_trans (pow_dvd_pow _ h2) (Polynomial.pow_rootMultiplicity_dvd _ ω)
    rcases hdvd2 with ⟨R, hR⟩
    have hder := congrArg (fun p => p.derivative.eval ω) hR
    simp only [derivative_sub, derivative_one,
      sub_zero, derivative_mul, Polynomial.derivative_pow,
      derivative_X, derivative_C, Nat.cast_ofNat, mul_one,
      eval_mul, eval_add, eval_pow, eval_sub,
      eval_X, eval_C, sub_self, zero_pow (by norm_num : 2 ≠ 0),
      zero_mul, add_zero] at hder
    have hpow0 : (0 : ℂ) ^ (2 - 1) = 0 := by norm_num
    rw [hpow0, mul_zero, zero_mul] at hder
    have hω0 : ω ≠ 0 := hprim.ne_zero hd0
    have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd0
    exact mul_ne_zero hd_ne (pow_ne_zero (d - 1) hω0) hder
  omega

private lemma rootMultiplicity_cyclotomic_complex_of_not_prim {d : ℕ} (hd : 1 ≤ d) {ω : ℂ}
    (hprim : ¬IsPrimitiveRoot ω d) :
    Polynomial.rootMultiplicity ω (Polynomial.cyclotomic d ℂ) = 0 := by
  have hd0 : d ≠ 0 := by omega
  have hiff : (Polynomial.cyclotomic d ℂ).IsRoot ω ↔ IsPrimitiveRoot ω d := by
    have : NeZero (d : ℂ) := ⟨Nat.cast_ne_zero.mpr hd0⟩
    exact isRoot_cyclotomic_iff
  exact rootMultiplicity_eq_zero (mt hiff.mp hprim)

private lemma rootMultiplicity_prod {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℂ) (ω : ℂ)
    (hf : ∀ i ∈ s, f i ≠ 0) :
    Polynomial.rootMultiplicity ω (∏ i ∈ s, f i) = ∑ i ∈ s, Polynomial.rootMultiplicity ω (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [prod_insert hi, sum_insert hi]
    have hprod_ne : ∏ j ∈ s, f j ≠ 0 :=
      prod_ne_zero_iff.mpr fun j hj => hf j (mem_insert_of_mem hj)
    rw [rootMultiplicity_mul (mul_ne_zero (hf i (mem_insert_self i s)) hprod_ne),
      ih fun j hj => hf j (mem_insert_of_mem hj)]

private lemma rootMultiplicity_pow_eq (P : Polynomial ℂ) (hP : P ≠ 0) (n : ℕ) (ω : ℂ) :
    Polynomial.rootMultiplicity ω (P ^ n) = n * Polynomial.rootMultiplicity ω P := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, rootMultiplicity_mul (mul_ne_zero (pow_ne_zero n hP) hP), ih]
    ring

/-- Every `X`-coefficient of `DeltaPolyC K`, after clearing `rawCK K` and dividing by `X^(cK K)`,
is an integer polynomial in `t`. -/
private lemma exists_int_poly_coeff_DeltaPolyC (K m : ℕ) :
    ∃ Q : Polynomial ℤ,
      zCast (Polynomial.X ^ cK K) * zCast Q = zCast (rawCK K) * (DeltaPolyC K).coeff m := by
  rcases hasIntCycloDenom_DeltaPolyC K m with ⟨N, M, A, hEq⟩
  set D₀ : Polynomial ℤ :=
    Polynomial.X ^ M * ∏ d ∈ Icc 1 (4 * K), Polynomial.cyclotomic d ℤ ^ A d
  have hD₀_monic : D₀.Monic := cycloDenom_monic K M A
  have hD₀_ne : D₀ ≠ 0 := hD₀_monic.ne_zero
  by_cases hN0 : N = 0
  · refine ⟨0, ?_⟩
    rw [hEq, hN0, map_zero, zero_div, mul_zero, mul_zero]
  · set G : Polynomial ℤ := Polynomial.X ^ cK K * D₀
    set H : Polynomial ℤ := rawCK K * N
    have hG_monic : G.Monic := (monic_X_pow (cK K)).mul hD₀_monic
    have hrawCK_monic : (rawCK K).Monic :=
      monic_prod_of_monic _ _ fun d _ => (Polynomial.cyclotomic.monic d ℤ).pow _
    have hGC : G.map (Int.castRingHom ℂ) ≠ 0 :=
      (hG_monic.map (Int.castRingHom ℂ)).ne_zero
    have hHC : H.map (Int.castRingHom ℂ) ≠ 0 := by
      rw [Polynomial.map_mul]
      exact mul_ne_zero (hrawCK_monic.map (Int.castRingHom ℂ)).ne_zero
        (fun h => hN0 (map_injective _ Int.cast_injective (by simpa using h)))
    have hNC : N.map (Int.castRingHom ℂ) ≠ 0 :=
      fun h => hN0 (map_injective _ Int.cast_injective (by simpa using h))
    have hD₀C : D₀.map (Int.castRingHom ℂ) ≠ 0 :=
      (hD₀_monic.map (Int.castRingHom ℂ)).ne_zero
    have hrawCKC : (rawCK K).map (Int.castRingHom ℂ) ≠ 0 :=
      (hrawCK_monic.map (Int.castRingHom ℂ)).ne_zero
    have hrm_le : ∀ ω : ℂ,
        Polynomial.rootMultiplicity ω (G.map (Int.castRingHom ℂ)) ≤
          Polynomial.rootMultiplicity ω (H.map (Int.castRingHom ℂ)) := by
      intro ω
      -- Expand `rootMultiplicity` of `G`, `D₀`, `rawCK`, `H` at `ω`.
      have hG_rm : Polynomial.rootMultiplicity ω (G.map (Int.castRingHom ℂ)) =
          Polynomial.rootMultiplicity ω (Polynomial.X ^ cK K : Polynomial ℂ) +
            Polynomial.rootMultiplicity ω (D₀.map (Int.castRingHom ℂ)) := by
        dsimp only [G]
        rw [Polynomial.map_mul, Polynomial.map_pow, map_X,
          rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero) hD₀C)]
      have hD₀_rm : Polynomial.rootMultiplicity ω (D₀.map (Int.castRingHom ℂ)) =
          Polynomial.rootMultiplicity ω (Polynomial.X ^ M : Polynomial ℂ) +
            ∑ d ∈ Icc 1 (4 * K), A d *
              Polynomial.rootMultiplicity ω (Polynomial.cyclotomic d ℂ) := by
        dsimp only [D₀]
        rw [Polynomial.map_mul, Polynomial.map_pow, map_X, Polynomial.map_prod]
        have hprod_ne : ∏ d ∈ Icc 1 (4 * K),
            (Polynomial.cyclotomic d ℤ ^ A d).map (Int.castRingHom ℂ) ≠ 0 :=
          prod_ne_zero_iff.mpr fun d _ => by
            rw [Polynomial.map_pow, map_cyclotomic_int]
            exact pow_ne_zero _ (Polynomial.cyclotomic.monic d ℂ).ne_zero
        rw [rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero) hprod_ne),
          rootMultiplicity_prod _ _ ω (fun d _ => by
            rw [Polynomial.map_pow, map_cyclotomic_int]
            exact pow_ne_zero _ (Polynomial.cyclotomic.monic d ℂ).ne_zero)]
        congr 1
        refine sum_congr rfl fun d _ => ?_
        rw [Polynomial.map_pow, map_cyclotomic_int,
          rootMultiplicity_pow_eq _ (Polynomial.cyclotomic.monic d ℂ).ne_zero]
      have hrawCK_rm : Polynomial.rootMultiplicity ω ((rawCK K).map (Int.castRingHom ℂ)) =
          ∑ d ∈ Icc 1 (4 * K), rawE K d *
            Polynomial.rootMultiplicity ω (Polynomial.cyclotomic d ℂ) := by
        unfold rawCK
        rw [Polynomial.map_prod, rootMultiplicity_prod _ _ ω (fun d _ => by
          rw [Polynomial.map_pow, map_cyclotomic_int]
          exact pow_ne_zero _ (Polynomial.cyclotomic.monic d ℂ).ne_zero)]
        refine sum_congr rfl fun d _ => ?_
        rw [Polynomial.map_pow, map_cyclotomic_int,
          rootMultiplicity_pow_eq _ (Polynomial.cyclotomic.monic d ℂ).ne_zero]
      have hH_rm : Polynomial.rootMultiplicity ω (H.map (Int.castRingHom ℂ)) =
          Polynomial.rootMultiplicity ω ((rawCK K).map (Int.castRingHom ℂ)) +
            Polynomial.rootMultiplicity ω (N.map (Int.castRingHom ℂ)) := by
        dsimp only [H]
        rw [Polynomial.map_mul, rootMultiplicity_mul (mul_ne_zero hrawCKC hNC)]
      have hX_rm : ∀ n : ℕ, Polynomial.rootMultiplicity ω (Polynomial.X ^ n : Polynomial ℂ) =
          if ω = 0 then n else 0 := by
        intro n
        rw [rootMultiplicity_pow_eq _ Polynomial.X_ne_zero]
        have hX1 : Polynomial.rootMultiplicity ω (Polynomial.X : Polynomial ℂ) =
            if ω = 0 then 1 else 0 := by
          have : (Polynomial.X : Polynomial ℂ) = Polynomial.X - C 0 := by simp
          rw [this, rootMultiplicity_X_sub_C]
        rw [hX1]; split_ifs <;> simp
      by_cases hω0 : ω = 0
      · subst hω0
        have hord0 := polyHasOrdGe_zero_DeltaPolyC K m
        rw [hEq, zCast_apply, zCast_apply] at hord0
        have hrm0 := rootMultiplicity_ge_of_hasOrdGe hNC hD₀C hord0
        rw [hG_rm, hH_rm, hX_rm (cK K), if_pos rfl]
        omega
      · by_cases hprim : ∃ d ∈ Icc 1 (4 * K), IsPrimitiveRoot ω d
        · rcases hprim with ⟨d, hd, hωd⟩
          have hd1 : 1 ≤ d := (mem_Icc.mp hd).1
          have hord := polyHasOrdGe_primRoot_DeltaPolyC K d hd1 hωd m
          rw [hEq, zCast_apply, zCast_apply] at hord
          have hrmd := rootMultiplicity_ge_of_hasOrdGe hNC hD₀C hord
          have hsum_raw : ∑ d' ∈ Icc 1 (4 * K), rawE K d' *
              Polynomial.rootMultiplicity ω (Polynomial.cyclotomic d' ℂ) = rawE K d := by
            rw [sum_eq_single d]
            · rw [rootMultiplicity_cyclotomic_complex_of_prim hd1 hωd, mul_one]
            · intro d' hd' hne
              rw [rootMultiplicity_cyclotomic_complex_of_not_prim (mem_Icc.mp hd').1
                (fun hωd' => hne (hωd'.unique hωd)), mul_zero]
            · intro hnot; exact absurd hd hnot
          rw [hG_rm, hH_rm, hrawCK_rm, hsum_raw, hX_rm (cK K), if_neg hω0, zero_add]
          omega
        · push Not at hprim
          have hsumA : ∑ d ∈ Icc 1 (4 * K), A d *
              Polynomial.rootMultiplicity ω (Polynomial.cyclotomic d ℂ) = 0 := by
            refine sum_eq_zero fun d hd => ?_
            rw [rootMultiplicity_cyclotomic_complex_of_not_prim (mem_Icc.mp hd).1
              (hprim d hd), mul_zero]
          rw [hG_rm, hD₀_rm, hX_rm (cK K), hX_rm M, if_neg hω0, if_neg hω0, hsumA]
          simp
    have hdvdC : G.map (Int.castRingHom ℂ) ∣ H.map (Int.castRingHom ℂ) :=
      dvd_of_rootMultiplicity_le_complex hGC hHC hrm_le
    have hdvdZ : G ∣ H := dvd_of_map_complex_dvd_of_monic hG_monic hdvdC
    rcases hdvdZ with ⟨Q, hQ⟩
    refine ⟨Q, ?_⟩
    have hD₀z : zCast D₀ ≠ 0 := zCast_ne_zero hD₀_ne
    have hmap := congrArg zCast hQ
    simp only [G, H, map_mul] at hmap
    rw [hEq]
    field_simp [hD₀z]
    linear_combination -hmap

/-- The cleared bivariate integer polynomial `P_K(t, X) ∈ ℤ[t][X]` satisfying
`t^(cK K) * P_K(t, X) = rawCK K(t) * DeltaPolyC K(t, X)` and `deg_X P_K ≤ K`. -/
noncomputable def PK (K : ℕ) : Polynomial (Polynomial ℤ) :=
  ∑ m ∈ range (K + 1),
    C (Classical.choose (exists_int_poly_coeff_DeltaPolyC K m)) * X ^ m

private lemma PK_natDegree_le (K : ℕ) : (PK K).natDegree ≤ K := by
  unfold PK
  refine le_trans (natDegree_sum_le _ _) ?_
  rw [fold_max_le]
  refine ⟨Nat.zero_le K, fun m hm => ?_⟩
  have hm' : m ≤ K := Nat.lt_succ_iff.mp (mem_range.mp hm)
  refine le_trans natDegree_mul_le ?_
  rw [natDegree_C, zero_add]
  exact le_trans (Polynomial.natDegree_X_pow_le m) hm'

private lemma PK_coeff_spec (K m : ℕ) :
    zCast (Polynomial.X ^ cK K) * zCast ((PK K).coeff m) =
      zCast (rawCK K) * (DeltaPolyC K).coeff m := by
  by_cases hm : m < K + 1
  · have hcoeff : (PK K).coeff m = Classical.choose (exists_int_poly_coeff_DeltaPolyC K m) := by
      unfold PK
      rw [finsetSum_coeff, sum_eq_single m]
      · simp
      · intro j _ hjm
        simp [coeff_C_mul, coeff_X_pow, Ne.symm hjm]
      · intro hnot; exact absurd (mem_range.mpr hm) hnot
    rw [hcoeff]
    exact Classical.choose_spec (exists_int_poly_coeff_DeltaPolyC K m)
  · have hP0 : (PK K).coeff m = 0 :=
      coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (PK_natDegree_le K) (by omega))
    have hD0 : (DeltaPolyC K).coeff m = 0 :=
      coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (DeltaPolyC_natDegree_le K) (by omega))
    rw [hP0, hD0, map_zero, mul_zero, mul_zero]

/-- Evaluate a bivariate polynomial `P ∈ ℤ[t][X]` at `(t, X)` in any commutative ring `R`. -/
noncomputable def evalBivar {R : Type*} [CommRing R]
    (P : Polynomial (Polynomial ℤ)) (t X : R) : R :=
  (P.map (Polynomial.eval₂RingHom (Int.castRingHom R) t)).eval X

private lemma evalBivar_eq_sum {R : Type*} [CommRing R]
    (P : Polynomial (Polynomial ℤ)) (t X : R) :
    evalBivar P t X =
      ∑ m ∈ range (P.natDegree + 1),
        (P.coeff m).eval₂ (Int.castRingHom R) t * X ^ m := by
  unfold evalBivar
  rw [Polynomial.eval_eq_sum_range' (lt_of_le_of_lt Polynomial.natDegree_map_le (Nat.lt_succ_self _))]
  refine sum_congr rfl fun m _ => ?_
  rw [coeff_map]; rfl

private lemma evalBivar_ofReal (P : Polynomial (Polynomial ℤ)) (t X : ℝ) :
    ((evalBivar P t X : ℝ) : ℂ) = evalBivar P (t : ℂ) (X : ℂ) := by
  rw [evalBivar_eq_sum, evalBivar_eq_sum, Complex.ofReal_sum]
  refine sum_congr rfl fun m _ => ?_
  rw [Complex.ofReal_mul, Complex.ofReal_pow]
  congr 1
  have hhom : Int.castRingHom ℂ = Complex.ofRealHom.comp (Int.castRingHom ℝ) := by
    ext; simp
  have hev := hom_eval₂ (P.coeff m) (Int.castRingHom ℝ) Complex.ofRealHom t
  rw [hhom]
  exact hev

/-! Local evaluation of `DeltaPolyC K` at any complex `t` with `1 < ‖t‖`. -/

private lemma locEval_muVal_of_one_lt_norm {t : ℂ} (ht : 1 < ‖t‖) (j : ℕ) :
    IsLocReg t (muVal (RatFunc.X : RatFunc ℂ) j) ∧
      locEval t (muVal (RatFunc.X : RatFunc ℂ) j) = muVal t j := by
  unfold muVal
  split_ifs with hj0
  · exact ⟨isLocReg_zero t, locEval_zero t⟩
  · have hden_ne : (1 + X ^ (2 * j) : Polynomial ℂ).eval t ≠ 0 := by
      simp only [eval_add, eval_one, eval_pow, eval_X]
      intro h0
      have h1 : t ^ (2 * j) = -1 := by linear_combination h0
      have hnorm : ‖t ^ (2 * j)‖ = 1 := by rw [h1]; simp
      rw [norm_pow] at hnorm
      have hgt : 1 < ‖t‖ ^ (2 * j) := one_lt_pow₀ ht (by omega)
      linarith
    have hrepr : (j : RatFunc ℂ) * (RatFunc.X : RatFunc ℂ) ^ j /
          (1 + (RatFunc.X : RatFunc ℂ) ^ (2 * j)) =
        algebraMap (Polynomial ℂ) (RatFunc ℂ) (C (j : ℂ) * X ^ j) /
          algebraMap (Polynomial ℂ) (RatFunc ℂ) (1 + X ^ (2 * j)) := by
      simp
    refine ⟨⟨_, _, hden_ne, hrepr⟩, ?_⟩
    rw [locEval_eq _ _ hden_ne hrepr]
    simp

private lemma locEval_SVal_of_one_lt_norm {t : ℂ} (ht : 1 < ‖t‖) (N : ℕ) :
    IsLocReg t (SVal (RatFunc.X : RatFunc ℂ) N) ∧
      locEval t (SVal (RatFunc.X : RatFunc ℂ) N) = SVal t N := by
  unfold SVal
  have hterm : ∀ j ∈ range N,
      IsLocReg t ((-1 : RatFunc ℂ) ^ j * (RatFunc.X : RatFunc ℂ) ^ (2 * j + 1) /
        ((RatFunc.X : RatFunc ℂ) ^ (2 * j + 1) - 1) ^ 2) ∧
      locEval t ((-1 : RatFunc ℂ) ^ j * (RatFunc.X : RatFunc ℂ) ^ (2 * j + 1) /
        ((RatFunc.X : RatFunc ℂ) ^ (2 * j + 1) - 1) ^ 2) =
        (-1 : ℂ) ^ j * t ^ (2 * j + 1) / (t ^ (2 * j + 1) - 1) ^ 2 := by
    intro j _
    have hden_ne : ((X ^ (2 * j + 1) - 1) ^ 2 : Polynomial ℂ).eval t ≠ 0 := by
      simp only [eval_pow, eval_sub, eval_X, eval_one]
      refine pow_ne_zero 2 (sub_ne_zero.mpr ?_)
      intro h1
      have hnorm : ‖t ^ (2 * j + 1)‖ = 1 := by rw [h1]; simp
      rw [norm_pow] at hnorm
      have hgt : 1 < ‖t‖ ^ (2 * j + 1) := one_lt_pow₀ ht (by omega)
      linarith
    have hrepr : (-1 : RatFunc ℂ) ^ j * (RatFunc.X : RatFunc ℂ) ^ (2 * j + 1) /
          ((RatFunc.X : RatFunc ℂ) ^ (2 * j + 1) - 1) ^ 2 =
        algebraMap (Polynomial ℂ) (RatFunc ℂ) ((-1 : Polynomial ℂ) ^ j * X ^ (2 * j + 1)) /
          algebraMap (Polynomial ℂ) (RatFunc ℂ) ((X ^ (2 * j + 1) - 1) ^ 2) := by
      simp
    refine ⟨⟨_, _, hden_ne, hrepr⟩, ?_⟩
    rw [locEval_eq _ _ hden_ne hrepr]
    simp
  refine ⟨isLocReg_sum _ _ fun j hj => (hterm j hj).1, ?_⟩
  rw [locEval_sum _ _ fun j hj => (hterm j hj).1]
  exact sum_congr rfl fun j hj => (hterm j hj).2

private lemma polyLocEval_FPoly (t : ℂ) (K : ℕ) :
    polyLocEval t (FPoly (RatFunc.X : RatFunc ℂ) K) = FPoly t K := by
  unfold FPoly
  rw [polyLocEval_prod _ _ fun a _ =>
    polyIsLocReg_sub (polyIsLocReg_X t) (polyIsLocReg_C (isLocReg_rNode t a.1))]
  refine prod_congr rfl fun a _ => ?_
  rw [polyLocEval_X_sub_C (isLocReg_rNode t a.1), locEval_rNode]
  rfl

private lemma polyLocEval_divByMonic_FPoly (t : ℂ) (K k : ℕ) :
    polyLocEval t (divByMonic (X ^ k) (FPoly (RatFunc.X : RatFunc ℂ) K)) =
      divByMonic (X ^ k) (FPoly t K) := by
  set Q := divByMonic (X ^ k) (FPoly (RatFunc.X : RatFunc ℂ) K)
  set R := modByMonic (X ^ k) (FPoly (RatFunc.X : RatFunc ℂ) K)
  have hQR := polyIsLocReg_divByMonic_and_mod (FPoly (RatFunc.X : RatFunc ℂ) K)
    (FPoly_monic _ K) (polyIsLocReg_FPoly t K) (X ^ k) (polyIsLocReg_X_pow t k)
  have hdiv : polyLocEval t R + FPoly t K * polyLocEval t Q = X ^ k := by
    have hadd_poly : PolyIsLocReg t (FPoly (RatFunc.X : RatFunc ℂ) K * Q) :=
      polyIsLocReg_mul (polyIsLocReg_FPoly t K) hQR.1
    rw [← polyLocEval_FPoly t K, ← polyLocEval_mul (polyIsLocReg_FPoly t K) hQR.1]
    have hsum : polyLocEval t R + polyLocEval t (FPoly (RatFunc.X : RatFunc ℂ) K * Q) =
        polyLocEval t (R + FPoly (RatFunc.X : RatFunc ℂ) K * Q) := by
      symm
      refine polyLocEval_eq_of_coeff _ _ fun m => ?_
      rw [coeff_add, polyLocEval_coeff, polyLocEval_coeff,
        coeff_add, locEval_add (hQR.2 m) (hadd_poly m)]
    rw [hsum, modByMonic_add_div]
    refine polyLocEval_eq_of_coeff _ _ fun m => ?_
    rw [coeff_X_pow, coeff_X_pow]
    split_ifs
    · exact (locEval_one t).symm
    · exact (locEval_zero t).symm
  have hdeg : (polyLocEval t R).degree < (FPoly t K).degree := by
    have hRlt : R.degree < (FPoly (RatFunc.X : RatFunc ℂ) K).degree :=
      degree_modByMonic_lt _ (FPoly_monic _ K)
    by_cases h0 : polyLocEval t R = 0
    · rw [h0, degree_zero]
      exact lt_of_le_of_lt bot_le (by
        have hpos : (FPoly t K).degree = (K : WithBot ℕ) := by
          rw [degree_eq_natDegree (FPoly_monic t K).ne_zero, FPoly_natDegree]
        rw [hpos]; exact WithBot.bot_lt_coe K)
    · rw [degree_eq_natDegree h0,
        degree_eq_natDegree (FPoly_monic t K).ne_zero, FPoly_natDegree]
      have hlt : (polyLocEval t R).natDegree < K := by
        by_contra hge
        push Not at hge
        have hlc : (polyLocEval t R).coeff (polyLocEval t R).natDegree ≠ 0 :=
          leadingCoeff_ne_zero.mpr h0
        rw [polyLocEval_coeff] at hlc
        have hR0 : R.coeff (polyLocEval t R).natDegree = 0 := by
          refine Polynomial.coeff_eq_zero_of_degree_lt ?_
          have hFd : (FPoly (RatFunc.X : RatFunc ℂ) K).degree = (K : WithBot ℕ) := by
            rw [degree_eq_natDegree (FPoly_monic _ K).ne_zero, FPoly_natDegree]
          rw [hFd] at hRlt
          exact lt_of_lt_of_le hRlt (WithBot.coe_le_coe.mpr hge)
        rw [hR0, locEval_zero] at hlc
        exact hlc rfl
      exact WithBot.coe_lt_coe.mpr hlt
  exact (div_modByMonic_unique (polyLocEval t Q) (polyLocEval t R)
    (FPoly_monic t K) ⟨hdiv, hdeg⟩).1.symm

private lemma polyLocEval_LPolyX_monomial {t : ℂ} (ht : 1 < ‖t‖) (K k : ℕ) (X : ℂ) :
    PolyIsLocReg t (LPolyX K (Polynomial.X ^ k)) ∧
      (polyLocEval t (LPolyX K (Polynomial.X ^ k))).eval X = LPoly t X K (Polynomial.X ^ k) := by
  have ht0 : t ≠ 0 := by
    intro h0; rw [h0, norm_zero] at ht; linarith
  have hQreg : PolyIsLocReg t
      (divByMonic (Polynomial.X ^ k) (FPoly (RatFunc.X : RatFunc ℂ) K)) :=
    polyIsLocReg_divByMonic _ _ (FPoly_monic _ K) (polyIsLocReg_FPoly t K) (polyIsLocReg_X_pow t k)
  have hmu_part : IsLocReg t
        ((divByMonic (Polynomial.X ^ k) (FPoly (RatFunc.X : RatFunc ℂ) K)).sum
          (fun j c => c * muVal (RatFunc.X : RatFunc ℂ) j)) ∧
      locEval t
        ((divByMonic (Polynomial.X ^ k) (FPoly (RatFunc.X : RatFunc ℂ) K)).sum
          (fun j c => c * muVal (RatFunc.X : RatFunc ℂ) j)) =
        (divByMonic (Polynomial.X ^ k) (FPoly t K)).sum (fun j c => c * muVal t j) := by
    set Q := divByMonic (Polynomial.X ^ k) (FPoly (RatFunc.X : RatFunc ℂ) K)
    set Qt := divByMonic (Polynomial.X ^ k) (FPoly t K)
    have hQt_eq : polyLocEval t Q = Qt := polyLocEval_divByMonic_FPoly t K k
    rw [Polynomial.sum_def, Polynomial.sum_def]
    refine ⟨isLocReg_sum _ _ fun j _ =>
      isLocReg_mul (hQreg j) (locEval_muVal_of_one_lt_norm ht j).1, ?_⟩
    rw [locEval_sum _ _ fun j _ =>
      isLocReg_mul (hQreg j) (locEval_muVal_of_one_lt_norm ht j).1]
    have hsub : Qt.support ⊆ Q.support := by
      intro j hj
      rw [mem_support_iff] at hj ⊢
      rw [← hQt_eq, polyLocEval_coeff] at hj
      intro h0; rw [h0, locEval_zero] at hj; exact hj rfl
    have h1 : ∑ j ∈ Qt.support, Qt.coeff j * muVal t j =
        ∑ j ∈ Q.support, Qt.coeff j * muVal t j := by
      refine sum_subset hsub fun j _ hj => ?_
      rw [mem_support_iff, not_not] at hj
      rw [hj, zero_mul]
    rw [h1]
    refine sum_congr rfl fun j _ => ?_
    rw [locEval_mul (hQreg j) (locEval_muVal_of_one_lt_norm ht j).1,
      (locEval_muVal_of_one_lt_norm ht j).2, ← hQt_eq, polyLocEval_coeff]
  have hterm : ∀ a : Fin K,
      PolyIsLocReg t (C
        (((Polynomial.X ^ k : Polynomial (RatFunc ℂ)).eval (rNode (RatFunc.X : RatFunc ℂ) a.1) /
          (FPoly (RatFunc.X : RatFunc ℂ) K).derivative.eval (rNode (RatFunc.X : RatFunc ℂ) a.1)) *
          ((-1 : RatFunc ℂ) ^ a.1 / rNode (RatFunc.X : RatFunc ℂ) a.1)) *
        (Polynomial.X - C (SVal (RatFunc.X : RatFunc ℂ) (a.1 + 1)))) ∧
      (polyLocEval t (C
        (((Polynomial.X ^ k : Polynomial (RatFunc ℂ)).eval (rNode (RatFunc.X : RatFunc ℂ) a.1) /
          (FPoly (RatFunc.X : RatFunc ℂ) K).derivative.eval (rNode (RatFunc.X : RatFunc ℂ) a.1)) *
          ((-1 : RatFunc ℂ) ^ a.1 / rNode (RatFunc.X : RatFunc ℂ) a.1)) *
        (Polynomial.X - C (SVal (RatFunc.X : RatFunc ℂ) (a.1 + 1))))).eval X =
        (((Polynomial.X ^ k : Polynomial ℂ).eval (rNode t a.1) /
          (FPoly t K).derivative.eval (rNode t a.1)) *
          ((-1 : ℂ) ^ a.1 / rNode t a.1) * (X - SVal t (a.1 + 1))) := by
    intro a
    have hnum_reg : IsLocReg t ((rNode (RatFunc.X : RatFunc ℂ) a.1) ^ k) :=
      isLocReg_pow (isLocReg_rNode t a.1) k
    have hnum_ev : locEval t ((rNode (RatFunc.X : RatFunc ℂ) a.1) ^ k) = (rNode t a.1) ^ k := by
      rw [locEval_pow (isLocReg_rNode t a.1) k, locEval_rNode]; rfl
    have hder_reg : IsLocReg t
        ((FPoly (RatFunc.X : RatFunc ℂ) K).derivative.eval (rNode (RatFunc.X : RatFunc ℂ) a.1)) := by
      rw [FPoly_derivative_eval_rNode]
      exact isLocReg_prod _ _ fun b _ => isLocReg_sub (isLocReg_rNode t a.1) (isLocReg_rNode t b.1)
    have hder_ev : locEval t
        ((FPoly (RatFunc.X : RatFunc ℂ) K).derivative.eval (rNode (RatFunc.X : RatFunc ℂ) a.1)) =
        (FPoly t K).derivative.eval (rNode t a.1) := by
      rw [FPoly_derivative_eval_rNode, FPoly_derivative_eval_rNode,
        locEval_prod _ _ fun b _ => isLocReg_sub (isLocReg_rNode t a.1) (isLocReg_rNode t b.1)]
      refine prod_congr rfl fun b _ => ?_
      rw [locEval_sub (isLocReg_rNode t a.1) (isLocReg_rNode t b.1), locEval_rNode, locEval_rNode]
      rfl
    have hder_ne : (FPoly t K).derivative.eval (rNode t a.1) ≠ 0 := by
      rw [FPoly_derivative_eval_rNode, prod_ne_zero_iff]
      intro b hb
      have hne : a.1 ≠ b.1 := fun h => (mem_erase.mp hb).1 (Fin.ext h.symm)
      refine sub_ne_zero.mpr ?_
      intro heq
      have hnorm : ‖t ^ (2 * (a.1 + 1))‖ = ‖t ^ (2 * (b.1 + 1))‖ := congrArg norm heq
      rw [norm_pow, norm_pow] at hnorm
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact ne_of_lt (pow_lt_pow_right₀ ht (by omega : 2 * (a.1 + 1) < 2 * (b.1 + 1))) hnorm
      · exact ne_of_gt (pow_lt_pow_right₀ ht (by omega : 2 * (b.1 + 1) < 2 * (a.1 + 1))) hnorm
    have hdiv1 := locEval_div hnum_reg hder_reg (hder_ev ▸ hder_ne)
    have hsign_reg : IsLocReg t ((-1 : RatFunc ℂ) ^ a.1) :=
      isLocReg_pow (isLocReg_neg (isLocReg_one t)) a.1
    have hsign_ev : locEval t ((-1 : RatFunc ℂ) ^ a.1) = (-1 : ℂ) ^ a.1 := by
      have : (-1 : RatFunc ℂ) ^ a.1 = cCast ((-1 : ℂ) ^ a.1) := by simp [cCast]
      rw [this, locEval_cCast]
    have hra_ne : locEval t (rNode (RatFunc.X : RatFunc ℂ) a.1) ≠ 0 := by
      rw [locEval_rNode]; exact pow_ne_zero _ ht0
    have hdiv2 := locEval_div hsign_reg (isLocReg_rNode t a.1) hra_ne
    have hS := locEval_SVal_of_one_lt_norm ht (a.1 + 1)
    have hcoeff_reg : IsLocReg t
        (((Polynomial.X ^ k : Polynomial (RatFunc ℂ)).eval (rNode (RatFunc.X : RatFunc ℂ) a.1) /
          (FPoly (RatFunc.X : RatFunc ℂ) K).derivative.eval (rNode (RatFunc.X : RatFunc ℂ) a.1)) *
          ((-1 : RatFunc ℂ) ^ a.1 / rNode (RatFunc.X : RatFunc ℂ) a.1)) := by
      simpa only [eval_pow, eval_X] using isLocReg_mul hdiv1.1 hdiv2.1
    have hlin_reg : PolyIsLocReg t
        (Polynomial.X - C (SVal (RatFunc.X : RatFunc ℂ) (a.1 + 1))) :=
      polyIsLocReg_sub (polyIsLocReg_X t) (polyIsLocReg_C hS.1)
    refine ⟨polyIsLocReg_mul (polyIsLocReg_C hcoeff_reg) hlin_reg, ?_⟩
    rw [polyLocEval_mul (polyIsLocReg_C hcoeff_reg) hlin_reg,
      polyLocEval_X_sub_C hS.1, hS.2]
    have hC_ev : polyLocEval t (C
        (((Polynomial.X ^ k : Polynomial (RatFunc ℂ)).eval (rNode (RatFunc.X : RatFunc ℂ) a.1) /
          (FPoly (RatFunc.X : RatFunc ℂ) K).derivative.eval (rNode (RatFunc.X : RatFunc ℂ) a.1)) *
          ((-1 : RatFunc ℂ) ^ a.1 / rNode (RatFunc.X : RatFunc ℂ) a.1))) =
        C (((rNode t a.1) ^ k / (FPoly t K).derivative.eval (rNode t a.1)) *
          ((-1 : ℂ) ^ a.1 / rNode t a.1)) := by
      refine polyLocEval_eq_of_coeff _ _ fun m => ?_
      rw [coeff_C, coeff_C]
      split_ifs
      · simp only [eval_pow, eval_X]
        rw [locEval_mul hdiv1.1 hdiv2.1, hdiv1.2, hdiv2.2, hnum_ev, hder_ev, hsign_ev, locEval_rNode]
        rfl
      · exact (locEval_zero t).symm
    rw [hC_ev, eval_mul, eval_C, eval_sub, eval_X,
      eval_C, eval_pow, eval_X]
  have hsum_reg : PolyIsLocReg t (∑ a : Fin K,
      C
        (((Polynomial.X ^ k : Polynomial (RatFunc ℂ)).eval (rNode (RatFunc.X : RatFunc ℂ) a.1) /
          (FPoly (RatFunc.X : RatFunc ℂ) K).derivative.eval (rNode (RatFunc.X : RatFunc ℂ) a.1)) *
          ((-1 : RatFunc ℂ) ^ a.1 / rNode (RatFunc.X : RatFunc ℂ) a.1)) *
        (Polynomial.X - C (SVal (RatFunc.X : RatFunc ℂ) (a.1 + 1)))) :=
    polyIsLocReg_sum Finset.univ _ fun a _ => (hterm a).1
  refine ⟨polyIsLocReg_add (polyIsLocReg_C hmu_part.1) hsum_reg, ?_⟩
  unfold LPolyX LPoly
  have hpoly_add : polyLocEval t (C
        ((divByMonic (Polynomial.X ^ k) (FPoly (RatFunc.X : RatFunc ℂ) K)).sum
          (fun j c => c * muVal (RatFunc.X : RatFunc ℂ) j)) +
      ∑ a : Fin K,
        C
          (((Polynomial.X ^ k : Polynomial (RatFunc ℂ)).eval (rNode (RatFunc.X : RatFunc ℂ) a.1) /
            (FPoly (RatFunc.X : RatFunc ℂ) K).derivative.eval (rNode (RatFunc.X : RatFunc ℂ) a.1)) *
            ((-1 : RatFunc ℂ) ^ a.1 / rNode (RatFunc.X : RatFunc ℂ) a.1)) *
          (Polynomial.X - C (SVal (RatFunc.X : RatFunc ℂ) (a.1 + 1)))) =
      C ((divByMonic (Polynomial.X ^ k) (FPoly t K)).sum
        (fun j c => c * muVal t j)) +
      ∑ a : Fin K, polyLocEval t (C
        (((Polynomial.X ^ k : Polynomial (RatFunc ℂ)).eval (rNode (RatFunc.X : RatFunc ℂ) a.1) /
          (FPoly (RatFunc.X : RatFunc ℂ) K).derivative.eval (rNode (RatFunc.X : RatFunc ℂ) a.1)) *
          ((-1 : RatFunc ℂ) ^ a.1 / rNode (RatFunc.X : RatFunc ℂ) a.1)) *
        (Polynomial.X - C (SVal (RatFunc.X : RatFunc ℂ) (a.1 + 1)))) := by
    refine polyLocEval_eq_of_coeff _ _ fun m => ?_
    rw [coeff_add, coeff_add,
      locEval_add (polyIsLocReg_C hmu_part.1 m) (hsum_reg m),
      finsetSum_coeff, finsetSum_coeff,
      locEval_sum Finset.univ _ fun a _ => (hterm a).1 m]
    congr 1
    · rw [coeff_C, coeff_C]
      split_ifs
      · exact hmu_part.2.symm
      · exact (locEval_zero t).symm
    · refine sum_congr rfl fun a _ => polyLocEval_coeff t _ m
  rw [hpoly_add, eval_add, eval_C, eval_finsetSum]
  congr 1
  refine sum_congr rfl fun a _ => ?_
  rw [(hterm a).2]; ring

private lemma polyLocEval_DeltaPolyC {t : ℂ} (ht : 1 < ‖t‖) (K : ℕ) (X : ℂ) :
    PolyIsLocReg t (DeltaPolyC K) ∧ (polyLocEval t (DeltaPolyC K)).eval X = DeltaVal t X K := by
  unfold DeltaPolyC DeltaVal
  have hpre_reg : IsLocReg t
      ((-1 : RatFunc ℂ) ^ (K * K) * (RatFunc.X : RatFunc ℂ) ^ (K * K * (K + 1))) :=
    isLocReg_mul (isLocReg_pow (isLocReg_neg (isLocReg_one t)) _)
      (isLocReg_pow (isLocReg_ratFunc_X t) _)
  have hpre_ev : locEval t
      ((-1 : RatFunc ℂ) ^ (K * K) * (RatFunc.X : RatFunc ℂ) ^ (K * K * (K + 1))) =
      (-1 : ℂ) ^ (K * K) * t ^ (K * K * (K + 1)) := by
    have : (-1 : RatFunc ℂ) ^ (K * K) * (RatFunc.X : RatFunc ℂ) ^ (K * K * (K + 1)) =
        zCast ((-1 : Polynomial ℤ) ^ (K * K) * Polynomial.X ^ (K * K * (K + 1))) := by
      simp [zCast_X]
    rw [this, locEval_zCast]
    simp [Polynomial.eval₂_mul, eval₂_pow]
  let M : Matrix (Fin K) (Fin K) (Polynomial (RatFunc ℂ)) :=
    Matrix.of fun i j => LPolyX K (Polynomial.X ^ (i.1 + j.1))
  have hMreg : ∀ i j : Fin K, PolyIsLocReg t (M i j) :=
    fun i j => (polyLocEval_LPolyX_monomial ht K (i.1 + j.1) X).1
  have hdet_reg : PolyIsLocReg t M.det := polyIsLocReg_det M hMreg
  refine ⟨polyIsLocReg_mul (polyIsLocReg_C hpre_reg) hdet_reg, ?_⟩
  rw [polyLocEval_mul (polyIsLocReg_C hpre_reg) hdet_reg, eval_mul]
  have hpre_poly : (polyLocEval t (C
      ((-1 : RatFunc ℂ) ^ (K * K) * (RatFunc.X : RatFunc ℂ) ^ (K * K * (K + 1))))).eval X =
      (-1 : ℂ) ^ (K * K) * t ^ (K * K * (K + 1)) := by
    have hC : polyLocEval t (C
        ((-1 : RatFunc ℂ) ^ (K * K) * (RatFunc.X : RatFunc ℂ) ^ (K * K * (K + 1)))) =
        C ((-1 : ℂ) ^ (K * K) * t ^ (K * K * (K + 1))) := by
      refine polyLocEval_eq_of_coeff _ _ fun m => ?_
      rw [coeff_C, coeff_C]
      split_ifs
      · exact hpre_ev.symm
      · exact (locEval_zero t).symm
    rw [hC, eval_C]
  rw [hpre_poly]
  congr 1
  have hdet_poly : polyLocEval t M.det =
      Matrix.det (Matrix.of fun i j : Fin K => polyLocEval t (M i j)) := by
    rw [Matrix.det_apply, Matrix.det_apply]
    refine polyLocEval_eq_of_coeff _ _ fun m => ?_
    rw [finsetSum_coeff, finsetSum_coeff,
      locEval_sum Finset.univ _ fun σ _ => ?_]
    · refine sum_congr rfl fun σ _ => ?_
      rw [Units.smul_def, Units.smul_def, zsmul_eq_mul, zsmul_eq_mul,
        ← C_eq_intCast, ← C_eq_intCast,
        coeff_C_mul, coeff_C_mul]
      have hsign_reg : IsLocReg t (((Equiv.Perm.sign σ : ℤ) : RatFunc ℂ)) := by
        have : ((Equiv.Perm.sign σ : ℤ) : RatFunc ℂ) = cCast ((Equiv.Perm.sign σ : ℤ) : ℂ) := by
          simp [cCast]
        rw [this]; exact isLocReg_cCast t _
      have hprod_reg : PolyIsLocReg t (∏ i : Fin K, M (σ i) i) :=
        polyIsLocReg_prod Finset.univ _ fun i _ => hMreg (σ i) i
      rw [locEval_mul hsign_reg (hprod_reg m), ← polyLocEval_coeff t (∏ i : Fin K, M (σ i) i) m,
        polyLocEval_prod Finset.univ _ fun i _ => hMreg (σ i) i]
      have hsign_ev : locEval t (((Equiv.Perm.sign σ : ℤ) : RatFunc ℂ)) =
          ((Equiv.Perm.sign σ : ℤ) : ℂ) := by
        have : ((Equiv.Perm.sign σ : ℤ) : RatFunc ℂ) = cCast ((Equiv.Perm.sign σ : ℤ) : ℂ) := by
          simp [cCast]
        rw [this, locEval_cCast]
      rw [hsign_ev]; rfl
    · have hsign_reg : PolyIsLocReg t (((Equiv.Perm.sign σ : ℤ) : Polynomial (RatFunc ℂ))) := by
        rw [← C_eq_intCast]
        refine polyIsLocReg_C ?_
        have : ((Equiv.Perm.sign σ : ℤ) : RatFunc ℂ) = cCast ((Equiv.Perm.sign σ : ℤ) : ℂ) := by
          simp [cCast]
        rw [this]; exact isLocReg_cCast t _
      rw [Units.smul_def, zsmul_eq_mul]
      exact polyIsLocReg_mul hsign_reg (polyIsLocReg_prod Finset.univ _ fun i _ => hMreg (σ i) i) m
  rw [hdet_poly]
  have hev_det : (Matrix.det (Matrix.of fun i j : Fin K => polyLocEval t (M i j))).eval X =
      Matrix.det (Matrix.of fun i j : Fin K => (polyLocEval t (M i j)).eval X) := by
    let evHom : Polynomial ℂ →+* ℂ := Polynomial.evalRingHom X
    change evHom (Matrix.det (Matrix.of fun i j : Fin K => polyLocEval t (M i j))) = _
    rw [RingHom.map_det]
    rfl
  rw [hev_det]
  congr 1
  refine Matrix.ext fun i j => ?_
  simp only [Matrix.of_apply]
  exact (polyLocEval_LPolyX_monomial ht K (i.1 + j.1) X).2

/-- Specialization identity for `PK K` at any complex `t` with `1 < ‖t‖`. -/
private lemma evalBivar_PK_of_one_lt_norm (K : ℕ) {t : ℂ} (ht : 1 < ‖t‖) (X : ℂ) :
    t ^ cK K * evalBivar (PK K) t X =
      (rawCK K).eval₂ (Int.castRingHom ℂ) t * DeltaVal t X K := by
  have hD := polyLocEval_DeltaPolyC ht K X
  have hpoly_eq : C (t ^ cK K) *
        (PK K).map (Polynomial.eval₂RingHom (Int.castRingHom ℂ) t) =
      C ((rawCK K).eval₂ (Int.castRingHom ℂ) t) * polyLocEval t (DeltaPolyC K) := by
    ext m
    rw [coeff_C_mul, coeff_C_mul, coeff_map, polyLocEval_coeff]
    have hspec := PK_coeff_spec K m
    have h1 := congrArg (locEval t) hspec
    rw [locEval_mul (isLocReg_zCast t _) (isLocReg_zCast t _),
      locEval_mul (isLocReg_zCast t _) (hD.1 m),
      locEval_zCast, locEval_zCast, locEval_zCast] at h1
    simpa [eval₂_pow, eval₂_X] using h1
  have hev := congrArg (Polynomial.eval X) hpoly_eq
  simp only [eval_mul, eval_C] at hev
  rw [hD.2] at hev
  exact hev

/-- Real specialization identity for `PK K` at `t = b0`. -/
private lemma evalBivar_PK_b0 (K : ℕ) (X : ℝ) :
    b0 ^ cK K * evalBivar (PK K) b0 X =
      (rawCK K).eval₂ (Int.castRingHom ℝ) b0 * DeltaVal b0 X K := by
  have hb0_norm : 1 < ‖(b0 : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_of_nonneg (le_of_lt b0_pos)]
    exact b0_gt_one
  have hC := evalBivar_PK_of_one_lt_norm K hb0_norm (X : ℂ)
  have hhom : Int.castRingHom ℂ = Complex.ofRealHom.comp (Int.castRingHom ℝ) := by
    ext; simp
  have hraw : (rawCK K).eval₂ (Int.castRingHom ℂ) (b0 : ℂ) =
      (((rawCK K).eval₂ (Int.castRingHom ℝ) b0 : ℝ) : ℂ) := by
    have hev := hom_eval₂ (rawCK K) (Int.castRingHom ℝ) Complex.ofRealHom b0
    rw [hhom]
    exact hev.symm
  have hDel : DeltaVal (b0 : ℂ) (X : ℂ) K = ((DeltaVal b0 X K : ℝ) : ℂ) := by
    have hmu : ∀ j : ℕ, muVal (b0 : ℂ) j = ((muVal b0 j : ℝ) : ℂ) := by
      intro j; unfold muVal; split_ifs <;> push_cast <;> rfl
    have hS : ∀ N : ℕ, SVal (b0 : ℂ) N = ((SVal b0 N : ℝ) : ℂ) := by
      intro N; unfold SVal; push_cast; rfl
    have hr : ∀ a : ℕ, rNode (b0 : ℂ) a = ((rNode b0 a : ℝ) : ℂ) := by
      intro a; unfold rNode; push_cast; rfl
    have hFmap : (FPoly b0 K).map Complex.ofRealHom = FPoly (b0 : ℂ) K := by
      unfold FPoly
      simp only [Polynomial.map_prod, Polynomial.map_sub, map_X, map_C]
      refine prod_congr rfl fun a _ => by rw [hr]; rfl
    have hL : ∀ k : ℕ, LPoly (b0 : ℂ) (X : ℂ) K (Polynomial.X ^ k) =
        ((LPoly b0 X K (Polynomial.X ^ k) : ℝ) : ℂ) := by
      intro k
      unfold LPoly
      have hQmap : (divByMonic (Polynomial.X ^ k) (FPoly b0 K)).map Complex.ofRealHom =
          divByMonic (Polynomial.X ^ k) (FPoly (b0 : ℂ) K) := by
        set Q := divByMonic (Polynomial.X ^ k) (FPoly b0 K)
        set R := modByMonic (Polynomial.X ^ k) (FPoly b0 K)
        have hdiv : R.map Complex.ofRealHom + FPoly (b0 : ℂ) K * Q.map Complex.ofRealHom =
            Polynomial.X ^ k := by
          rw [← hFmap, ← Polynomial.map_mul, ← Polynomial.map_add,
            modByMonic_add_div, Polynomial.map_pow, map_X]
        have hdeg : (R.map Complex.ofRealHom).degree < (FPoly (b0 : ℂ) K).degree := by
          calc (R.map Complex.ofRealHom).degree
              ≤ R.degree := degree_map_le
            _ < (FPoly b0 K).degree := degree_modByMonic_lt _ (FPoly_monic b0 K)
            _ = (FPoly (b0 : ℂ) K).degree := by
                rw [← hFmap, degree_map_eq_of_leadingCoeff_ne_zero]
                rw [(FPoly_monic b0 K).leadingCoeff, map_one]; exact one_ne_zero
        exact (div_modByMonic_unique _ _ (FPoly_monic _ K) ⟨hdiv, hdeg⟩).1.symm
      rw [Complex.ofReal_add, Complex.ofReal_sum]
      congr 1
      · rw [← hQmap, Polynomial.sum_def, Polynomial.sum_def, Complex.ofReal_sum]
        have hsupp : ((divByMonic (Polynomial.X ^ k) (FPoly b0 K)).map
            Complex.ofRealHom).support =
            (divByMonic (Polynomial.X ^ k) (FPoly b0 K)).support := by
          ext j
          simp only [mem_support_iff, coeff_map, Complex.ofRealHom_eq_coe,
            ne_eq, Complex.ofReal_eq_zero]
        rw [hsupp]
        refine sum_congr rfl fun j _ => ?_
        rw [coeff_map, Complex.ofRealHom_eq_coe, hmu j, Complex.ofReal_mul]
      · refine sum_congr rfl fun a _ => ?_
        rw [eval_pow, eval_X, eval_pow, eval_X,
          FPoly_derivative_eval_rNode, FPoly_derivative_eval_rNode]
        simp_rw [hr, hS]
        push_cast
        rfl
    unfold DeltaVal
    have hdet : Matrix.det (Matrix.of fun i j : Fin K => LPoly (b0 : ℂ) (X : ℂ) K (Polynomial.X ^ (i.1 + j.1))) =
        ((Matrix.det (Matrix.of fun i j : Fin K => LPoly b0 X K (Polynomial.X ^ (i.1 + j.1))) : ℝ) : ℂ) := by
      change _ = Complex.ofRealHom (Matrix.det _)
      rw [RingHom.map_det]
      congr 1
      refine Matrix.ext fun i j => ?_
      simp only [Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply, Complex.ofRealHom_eq_coe]
      exact hL (i.1 + j.1)
    rw [hdet]
    push_cast
    rfl
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul, Complex.ofReal_pow, evalBivar_ofReal, hC, hraw, hDel, Complex.ofReal_mul]

/-! ## Section 4: Analytic Cubic Decay at the Real Base `t = b0`, `X = xi0` -/

/-- Formal derivative of a rational function `P / Q` evaluated at `x : ℝ`. -/
noncomputable def ratDeriv (P Q : Polynomial ℝ) (x : ℝ) : ℝ :=
  (P.derivative.eval x * Q.eval x - P.eval x * Q.derivative.eval x) / (Q.eval x) ^ 2

/-- The real signed Euler-derivative linear functional `LReal P Q = L(P / Q)`. -/
noncomputable def LReal (P Q : Polynomial ℝ) : ℝ :=
  ∑' k : ℕ, (-1 : ℝ) ^ k * q0 ^ (2 * k + 1) * ratDeriv P Q (q0 ^ (2 * k + 1))

private lemma ratDeriv_zero (Q : Polynomial ℝ) (x : ℝ) : ratDeriv 0 Q x = 0 := by
  simp [ratDeriv]

private lemma ratDeriv_add (P₁ P₂ Q : Polynomial ℝ) (x : ℝ) :
    ratDeriv (P₁ + P₂) Q x = ratDeriv P₁ Q x + ratDeriv P₂ Q x := by
  unfold ratDeriv
  simp only [Polynomial.derivative_add, eval_add]
  ring

private lemma ratDeriv_C_mul (c : ℝ) (P Q : Polynomial ℝ) (x : ℝ) :
    ratDeriv (C c * P) Q x = c * ratDeriv P Q x := by
  unfold ratDeriv
  simp only [derivative_mul, derivative_C, zero_mul, zero_add,
    eval_mul, eval_C]
  ring

private lemma ratDeriv_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℝ)
    (Q : Polynomial ℝ) (x : ℝ) :
    ratDeriv (∑ i ∈ s, f i) Q x = ∑ i ∈ s, ratDeriv (f i) Q x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ratDeriv_zero]
  | insert i s hi ih =>
    rw [sum_insert hi, ratDeriv_add, ih, sum_insert hi]

private lemma ratDeriv_mul_cancel_left (P Q R : Polynomial ℝ) (x : ℝ)
    (hQ : Q.eval x ≠ 0) (hR : R.eval x ≠ 0) :
    ratDeriv (R * P) (R * Q) x = ratDeriv P Q x := by
  unfold ratDeriv
  simp only [derivative_mul, eval_add, eval_mul]
  field_simp [hQ, hR]
  ring

private lemma ratDeriv_C_mul_denom (c : ℝ) (hc : c ≠ 0) (P Q : Polynomial ℝ) (x : ℝ) :
    ratDeriv P (C c * Q) x = c⁻¹ * ratDeriv P Q x := by
  unfold ratDeriv
  simp only [derivative_mul, derivative_C, zero_mul, zero_add,
    eval_mul, eval_C]
  by_cases hQ : Q.eval x = 0
  · simp [hQ]
  · field_simp [hc, hQ]

private lemma ratDeriv_one (P : Polynomial ℝ) (x : ℝ) :
    ratDeriv P 1 x = P.derivative.eval x := by
  simp [ratDeriv]

private lemma ratDeriv_inv_X_sub_C (r x : ℝ) :
    ratDeriv 1 (X - C r) x = -1 / (x - r) ^ 2 := by
  simp [ratDeriv]

private lemma poly_eval_abs_le_on_unit (P : Polynomial ℝ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    |P.eval x| ≤ ∑ i ∈ range (P.natDegree + 1), |P.coeff i| := by
  rw [Polynomial.eval_eq_sum_range]
  refine le_trans (abs_sum_le_sum_abs _ _) ?_
  refine sum_le_sum fun i _ => ?_
  rw [abs_mul, abs_pow, abs_of_nonneg hx0]
  exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hx0 hx1)

private lemma summable_q0_odd_pow : Summable (fun k : ℕ => q0 ^ (2 * k + 1)) := by
  have hrew : (fun k : ℕ => q0 ^ (2 * k + 1)) = fun k : ℕ => q0 * (q0 ^ 2) ^ k := by
    funext k; rw [← pow_mul, ← pow_succ']
  rw [hrew]
  refine Summable.mul_left q0 (summable_geometric_of_lt_one (by positivity) ?_)
  have hq : q0 < 1 := q0_lt_one
  nlinarith [q0_pos]

private lemma xi0_summable :
    Summable (fun k : ℕ => (-1 : ℝ) ^ k * q0 ^ (2 * k + 1) / (1 - q0 ^ (2 * k + 1)) ^ 2) := by
  refine Summable.of_norm_bounded (g := fun k : ℕ => 4 * q0 ^ (2 * k + 1))
    (summable_q0_odd_pow.mul_left 4) fun k => ?_
  rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_pow, abs_of_pos q0_pos, abs_pow]
  have hpow_le : q0 ^ (2 * k + 1) ≤ (1 : ℝ) / 2 := by
    calc q0 ^ (2 * k + 1) ≤ q0 ^ 1 := pow_le_pow_of_le_one (le_of_lt q0_pos) (le_of_lt q0_lt_one) (by omega)
      _ = q0 := pow_one q0
      _ ≤ 1 / 2 := le_of_lt q0_lt_half
  have hden : (1 : ℝ) / 2 ≤ 1 - q0 ^ (2 * k + 1) := by linarith
  have hsq : (1 : ℝ) / 4 ≤ |1 - q0 ^ (2 * k + 1)| ^ 2 := by
    rw [abs_of_nonneg (by linarith)]
    nlinarith
  have hqpos : 0 < q0 ^ (2 * k + 1) := pow_pos q0_pos _
  rw [div_le_iff₀ (by linarith)]
  nlinarith

private lemma LReal_summable_of_denom_bound (P Q : Polynomial ℝ) {c : ℝ} (hc : 0 < c)
    (hQ : ∀ k : ℕ, c ≤ |Q.eval (q0 ^ (2 * k + 1))|) :
    Summable (fun k : ℕ => (-1 : ℝ) ^ k * q0 ^ (2 * k + 1) * ratDeriv P Q (q0 ^ (2 * k + 1))) := by
  set MP := ∑ i ∈ range (P.natDegree + 1), |P.coeff i|
  set MP' := ∑ i ∈ range (P.derivative.natDegree + 1), |P.derivative.coeff i|
  set MQ := ∑ i ∈ range (Q.natDegree + 1), |Q.coeff i|
  set MQ' := ∑ i ∈ range (Q.derivative.natDegree + 1), |Q.derivative.coeff i|
  set C : ℝ := (MP' * MQ + MP * MQ') / c ^ 2
  refine Summable.of_norm_bounded (g := fun k : ℕ => C * q0 ^ (2 * k + 1))
    (summable_q0_odd_pow.mul_left C) fun k => ?_
  have hx0 : 0 ≤ q0 ^ (2 * k + 1) := le_of_lt (pow_pos q0_pos _)
  have hx1 : q0 ^ (2 * k + 1) ≤ 1 := pow_le_one₀ (le_of_lt q0_pos) (le_of_lt q0_lt_one)
  have hP := poly_eval_abs_le_on_unit P hx0 hx1
  have hP' := poly_eval_abs_le_on_unit P.derivative hx0 hx1
  have hQ0 := poly_eval_abs_le_on_unit Q hx0 hx1
  have hQ' := poly_eval_abs_le_on_unit Q.derivative hx0 hx1
  have hnum : |P.derivative.eval (q0 ^ (2 * k + 1)) * Q.eval (q0 ^ (2 * k + 1)) -
      P.eval (q0 ^ (2 * k + 1)) * Q.derivative.eval (q0 ^ (2 * k + 1))| ≤
      MP' * MQ + MP * MQ' := by
    calc |P.derivative.eval (q0 ^ (2 * k + 1)) * Q.eval (q0 ^ (2 * k + 1)) -
            P.eval (q0 ^ (2 * k + 1)) * Q.derivative.eval (q0 ^ (2 * k + 1))|
        ≤ |P.derivative.eval (q0 ^ (2 * k + 1)) * Q.eval (q0 ^ (2 * k + 1))| +
          |P.eval (q0 ^ (2 * k + 1)) * Q.derivative.eval (q0 ^ (2 * k + 1))| := abs_sub _ _
      _ = |P.derivative.eval (q0 ^ (2 * k + 1))| * |Q.eval (q0 ^ (2 * k + 1))| +
          |P.eval (q0 ^ (2 * k + 1))| * |Q.derivative.eval (q0 ^ (2 * k + 1))| := by
            rw [abs_mul, abs_mul]
      _ ≤ MP' * MQ + MP * MQ' :=
            add_le_add (mul_le_mul hP' hQ0 (abs_nonneg _) (le_trans (abs_nonneg _) hP'))
              (mul_le_mul hP hQ' (abs_nonneg _) (le_trans (abs_nonneg _) hP))
  have hden : c ^ 2 ≤ |Q.eval (q0 ^ (2 * k + 1))| ^ 2 :=
    pow_le_pow_left₀ (le_of_lt hc) (hQ k) 2
  have hrat : |ratDeriv P Q (q0 ^ (2 * k + 1))| ≤ C := by
    unfold ratDeriv
    rw [abs_div, abs_pow]
    exact div_le_div₀ (by positivity) hnum (by positivity) hden
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_nonneg hx0]
  calc q0 ^ (2 * k + 1) * |ratDeriv P Q (q0 ^ (2 * k + 1))|
      ≤ q0 ^ (2 * k + 1) * C := mul_le_mul_of_nonneg_left hrat hx0
    _ = C * q0 ^ (2 * k + 1) := mul_comm _ _

private lemma LReal_summable_one (P : Polynomial ℝ) :
    Summable (fun k : ℕ => (-1 : ℝ) ^ k * q0 ^ (2 * k + 1) * ratDeriv P 1 (q0 ^ (2 * k + 1))) :=
  LReal_summable_of_denom_bound P 1 zero_lt_one fun _ => by simp

private lemma LReal_summable_pole {r : ℝ} (hr : 1 < r) :
    Summable (fun k : ℕ =>
      (-1 : ℝ) ^ k * q0 ^ (2 * k + 1) * ratDeriv 1 (X - C r) (q0 ^ (2 * k + 1))) := by
  refine LReal_summable_of_denom_bound 1 (X - C r) (by linarith : 0 < r - 1)
    fun k => ?_
  simp only [eval_sub, eval_X, eval_C]
  have hx1 : q0 ^ (2 * k + 1) ≤ 1 := pow_le_one₀ (le_of_lt q0_pos) (le_of_lt q0_lt_one)
  rw [abs_of_neg (by linarith)]
  linarith

private lemma LReal_X_pow_one (j : ℕ) : LReal (X ^ j) 1 = muVal b0 j := by
  unfold LReal muVal
  by_cases hj : j = 0
  · subst hj
    simp [ratDeriv_one]
  · rw [if_neg hj]
    have hterm : ∀ k : ℕ, (-1 : ℝ) ^ k * q0 ^ (2 * k + 1) *
        ratDeriv (X ^ j) 1 (q0 ^ (2 * k + 1)) =
        ((j : ℝ) * q0 ^ j) * (-(q0 ^ (2 * j))) ^ k := by
      intro k
      rw [ratDeriv_one, derivative_X_pow, eval_mul, eval_C,
        eval_pow, eval_X]
      have hpow : q0 ^ (2 * k + 1) * (q0 ^ (2 * k + 1)) ^ (j - 1) = q0 ^ j * (q0 ^ (2 * j)) ^ k := by
        rw [← pow_succ', show (j - 1) + 1 = j by omega, ← pow_mul, ← pow_mul, ← pow_add]
        congr 1; ring
      calc (-1 : ℝ) ^ k * q0 ^ (2 * k + 1) * ((j : ℝ) * (q0 ^ (2 * k + 1)) ^ (j - 1))
          = (j : ℝ) * ((-1 : ℝ) ^ k * (q0 ^ (2 * k + 1) * (q0 ^ (2 * k + 1)) ^ (j - 1))) := by ring
        _ = (j : ℝ) * ((-1 : ℝ) ^ k * (q0 ^ j * (q0 ^ (2 * j)) ^ k)) := by rw [hpow]
        _ = (j : ℝ) * q0 ^ j * ((-1 : ℝ) * q0 ^ (2 * j)) ^ k := by rw [mul_pow]; ring
        _ = (j : ℝ) * q0 ^ j * (-(q0 ^ (2 * j))) ^ k := by rw [neg_one_mul]
    simp_rw [hterm, tsum_mul_left]
    have habs : |-(q0 ^ (2 * j))| < 1 := by
      rw [abs_neg, abs_pow, abs_of_pos q0_pos]
      exact pow_lt_one₀ (le_of_lt q0_pos) q0_lt_one (by omega)
    rw [tsum_geometric_of_abs_lt_one habs, sub_neg_eq_add]
    have hbpos : 0 < b0 ^ (2 * j) := pow_pos b0_pos _
    have hqpow : ∀ n : ℕ, q0 ^ n = (b0 ^ n)⁻¹ := by
      intro n; rw [q0_eq_b0_inv, inv_pow]
    rw [hqpow j, hqpow (2 * j)]
    have hden1 : 1 + (b0 ^ (2 * j))⁻¹ ≠ 0 := by positivity
    have hden2 : 1 + b0 ^ (2 * j) ≠ 0 := by positivity
    have hb2j : b0 ^ (2 * j) = b0 ^ j * b0 ^ j := by rw [← pow_add, two_mul]
    field_simp [hden1, hden2, ne_of_gt (pow_pos b0_pos j), ne_of_gt hbpos]
    rw [hb2j]; ring

private lemma LReal_poly_one (P : Polynomial ℝ) :
    LReal P 1 = P.sum (fun j c => c * muVal b0 j) := by
  have hP : P = ∑ j ∈ P.support, C (P.coeff j) * X ^ j := by
    conv_lhs => rw [P.as_sum_support_C_mul_X_pow]
  conv_lhs => rw [hP]
  unfold LReal
  have hterm : ∀ k : ℕ, (-1 : ℝ) ^ k * q0 ^ (2 * k + 1) *
      ratDeriv (∑ j ∈ P.support, C (P.coeff j) * X ^ j) 1 (q0 ^ (2 * k + 1)) =
      ∑ j ∈ P.support, P.coeff j *
        ((-1 : ℝ) ^ k * q0 ^ (2 * k + 1) * ratDeriv (X ^ j) 1 (q0 ^ (2 * k + 1))) := by
    intro k
    rw [ratDeriv_sum, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [ratDeriv_C_mul]; ring
  simp_rw [hterm]
  rw [Summable.tsum_finsetSum fun j _ => (LReal_summable_one (X ^ j)).mul_left (P.coeff j)]
  rw [Polynomial.sum_def]
  refine sum_congr rfl fun j _ => ?_
  rw [tsum_mul_left, ← LReal_X_pow_one j]
  rfl

private lemma SVal_b0_eq_sum_q0 (N : ℕ) :
    SVal b0 N = ∑ j ∈ range N, (-1 : ℝ) ^ j * q0 ^ (2 * j + 1) / (1 - q0 ^ (2 * j + 1)) ^ 2 := by
  unfold SVal
  refine sum_congr rfl fun j _ => ?_
  have hq : q0 ^ (2 * j + 1) = (b0 ^ (2 * j + 1))⁻¹ := by rw [q0_eq_b0_inv, inv_pow]
  rw [hq]
  have hbgt : 1 < b0 ^ (2 * j + 1) := one_lt_pow₀ b0_gt_one (by omega)
  have hb0ne : b0 ^ (2 * j + 1) ≠ 0 := ne_of_gt (pow_pos b0_pos _)
  have hd1 : b0 ^ (2 * j + 1) - 1 ≠ 0 := by linarith
  have hd2 : 1 - (b0 ^ (2 * j + 1))⁻¹ ≠ 0 := by
    have : (b0 ^ (2 * j + 1))⁻¹ < 1 := inv_lt_one_of_one_lt₀ hbgt
    linarith
  field_simp [hb0ne, hd1, hd2]

private lemma LReal_inv_X_sub_rNode (a : ℕ) :
    LReal 1 (X - C (rNode b0 a)) =
      ((-1 : ℝ) ^ a / rNode b0 a) * (xi0 - SVal b0 (a + 1)) := by
  unfold LReal
  have hshift : ∀ k : ℕ, (-1 : ℝ) ^ k * q0 ^ (2 * k + 1) *
      ratDeriv 1 (X - C (rNode b0 a)) (q0 ^ (2 * k + 1)) =
      ((-1 : ℝ) ^ a / rNode b0 a) *
        ((-1 : ℝ) ^ (k + (a + 1)) * q0 ^ (2 * (k + (a + 1)) + 1) /
          (1 - q0 ^ (2 * (k + (a + 1)) + 1)) ^ 2) := by
    intro k
    rw [ratDeriv_inv_X_sub_C]
    unfold rNode
    have hbq : b0 ^ (2 * (a + 1)) * q0 ^ (2 * (a + 1)) = 1 := by
      rw [← mul_pow, b0_mul_q0, one_pow]
    have hq1 : q0 ^ (2 * k + 1) * q0 ^ (2 * (a + 1)) = q0 ^ (2 * (k + (a + 1)) + 1) := by
      rw [← pow_add]; congr 1; omega
    have hcancel : b0 ^ (2 * (a + 1)) * (q0 ^ (2 * k + 1) * q0 ^ (2 * (a + 1))) = q0 ^ (2 * k + 1) := by
      calc b0 ^ (2 * (a + 1)) * (q0 ^ (2 * k + 1) * q0 ^ (2 * (a + 1)))
          = (b0 ^ (2 * (a + 1)) * q0 ^ (2 * (a + 1))) * q0 ^ (2 * k + 1) := by ring
        _ = q0 ^ (2 * k + 1) := by rw [hbq, one_mul]
    have hsign : (-1 : ℝ) ^ a * (-1 : ℝ) ^ (k + (a + 1)) = -((-1 : ℝ) ^ k) := by
      rw [← pow_add, show a + (k + (a + 1)) = 2 * a + (k + 1) by omega, pow_add,
        pow_mul, show (-1 : ℝ) ^ 2 = 1 by norm_num, one_pow, one_mul, pow_succ]
      ring
    have hbne : b0 ^ (2 * (a + 1)) ≠ 0 := ne_of_gt (pow_pos b0_pos _)
    have hden_fac : q0 ^ (2 * k + 1) - b0 ^ (2 * (a + 1)) =
        -b0 ^ (2 * (a + 1)) * (1 - q0 ^ (2 * (k + (a + 1)) + 1)) := by
      rw [← hq1]; linarith
    have hden1 : 1 - q0 ^ (2 * (k + (a + 1)) + 1) ≠ 0 := by
      have hlt : q0 ^ (2 * (k + (a + 1)) + 1) < 1 :=
        pow_lt_one₀ (le_of_lt q0_pos) q0_lt_one (by omega)
      linarith
    rw [hden_fac]
    have hden2 : (-b0 ^ (2 * (a + 1)) * (1 - q0 ^ (2 * (k + (a + 1)) + 1))) ^ 2 =
        (b0 ^ (2 * (a + 1))) ^ 2 * (1 - q0 ^ (2 * (k + (a + 1)) + 1)) ^ 2 := by ring
    rw [hden2]
    field_simp [hbne, hden1]
    rw [← hq1]
    calc -((-1 : ℝ) ^ k * q0 ^ (2 * k + 1))
        = (-1 : ℝ) ^ a * (-1 : ℝ) ^ (k + (a + 1)) * q0 ^ (2 * k + 1) := by rw [hsign]; ring
      _ = (-1 : ℝ) ^ a * (-1 : ℝ) ^ (k + (a + 1)) *
            (b0 ^ (2 * (a + 1)) * (q0 ^ (2 * k + 1) * q0 ^ (2 * (a + 1)))) := by rw [hcancel]
      _ = b0 ^ (2 * (a + 1)) * (q0 ^ (2 * k + 1) * q0 ^ (2 * (a + 1))) *
            (-1 : ℝ) ^ a * (-1 : ℝ) ^ (k + (a + 1)) := by ring
  simp_rw [hshift, tsum_mul_left]
  congr 1
  have htail := xi0_summable.sum_add_tsum_nat_add (a + 1)
  rw [SVal_b0_eq_sum_q0]
  unfold xi0
  linarith

private lemma FPoly_b0_eval_ne_zero (K : ℕ) {x : ℝ} (hx : x ≤ 1) :
    (FPoly b0 K).eval x ≠ 0 := by
  unfold FPoly
  rw [eval_prod, prod_ne_zero_iff]
  intro a _
  simp only [eval_sub, eval_X, eval_C, rNode]
  have hgt : 1 < b0 ^ (2 * (a.1 + 1)) := one_lt_pow₀ b0_gt_one (by omega)
  linarith

private lemma poly_prod_X_sub_C_dvd_of_roots {F : Type*} [Field F] {ι : Type*} (s : Finset ι)
    (r : ι → F) (hinj : ∀ a ∈ s, ∀ b ∈ s, r a = r b → a = b) (H : Polynomial F)
    (hroots : ∀ a ∈ s, H.eval (r a) = 0) :
    (∏ a ∈ s, (X - C (r a))) ∣ H := by
  classical
  induction s using Finset.induction_on generalizing H with
  | empty => simp
  | insert a s ha ih =>
    have ha_root : H.IsRoot (r a) := hroots a (mem_insert_self a s)
    rcases dvd_iff_isRoot.mpr ha_root with ⟨H', hH'⟩
    rw [prod_insert ha, hH']
    refine mul_dvd_mul_left _ (ih ?_ H' ?_)
    · intro x hx y hy hxy
      exact hinj x (mem_insert_of_mem hx) y (mem_insert_of_mem hy) hxy
    · intro b hb
      have hb0 := hroots b (mem_insert_of_mem hb)
      rw [hH', eval_mul, eval_sub, eval_X, eval_C] at hb0
      have hne : r b - r a ≠ 0 := by
        intro h0
        have heq := hinj b (mem_insert_of_mem hb) a (mem_insert_self a s) (sub_eq_zero.mp h0)
        exact ha (heq ▸ hb)
      exact (mul_eq_zero.mp hb0).resolve_left hne

private lemma rNode_b0_injective : Function.Injective (rNode b0) := by
  intro a b heq
  unfold rNode at heq
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · exact absurd heq (ne_of_lt (pow_lt_pow_right₀ b0_gt_one (by omega : 2 * (a + 1) < 2 * (b + 1))))
  · rfl
  · exact absurd heq (ne_of_gt (pow_lt_pow_right₀ b0_gt_one (by omega : 2 * (b + 1) < 2 * (a + 1))))

private lemma FPoly_b0_lagrange (K : ℕ) (R : Polynomial ℝ) (hR : R.degree < (FPoly b0 K).degree) :
    R = ∑ a : Fin K,
      C (R.eval (rNode b0 a.1) / (FPoly b0 K).derivative.eval (rNode b0 a.1)) *
        ∏ b ∈ (Finset.univ : Finset (Fin K)).erase a, (X - C (rNode b0 b.1)) := by
  set RHS : Polynomial ℝ := ∑ a : Fin K,
      C (R.eval (rNode b0 a.1) / (FPoly b0 K).derivative.eval (rNode b0 a.1)) *
        ∏ b ∈ (Finset.univ : Finset (Fin K)).erase a, (X - C (rNode b0 b.1))
  have hder_ne : ∀ c : Fin K, (FPoly b0 K).derivative.eval (rNode b0 c.1) ≠ 0 := by
    intro c
    rw [FPoly_derivative_eval_rNode, prod_ne_zero_iff]
    intro b hb
    exact sub_ne_zero.mpr fun h =>
      (mem_erase.mp hb).1 (Fin.ext (rNode_b0_injective h).symm)
  have hroots : ∀ c : Fin K, (R - RHS).eval (rNode b0 c.1) = 0 := by
    intro c
    rw [eval_sub, sub_eq_zero]
    symm
    dsimp only [RHS]
    rw [eval_finsetSum, sum_eq_single c]
    · rw [eval_mul, eval_C, eval_prod]
      have hprod : ∏ b ∈ (Finset.univ : Finset (Fin K)).erase c,
          (X - C (rNode b0 b.1)).eval (rNode b0 c.1) =
          (FPoly b0 K).derivative.eval (rNode b0 c.1) := by
        rw [FPoly_derivative_eval_rNode]
        refine prod_congr rfl fun b _ => by simp
      rw [hprod, div_mul_cancel₀ _ (hder_ne c)]
    · intro a _ hac
      rw [eval_mul, eval_C, eval_prod,
        prod_eq_zero (mem_erase.mpr ⟨Ne.symm hac, mem_univ c⟩)]
      · ring
      · simp
    · intro hnot; exact absurd (mem_univ c) hnot
  have hdvd : FPoly b0 K ∣ R - RHS :=
    poly_prod_X_sub_C_dvd_of_roots Finset.univ (fun c : Fin K => rNode b0 c.1)
      (fun a _ b _ h => Fin.ext (rNode_b0_injective h)) (R - RHS) (fun c _ => hroots c)
  have hRHS_deg : RHS.degree < (FPoly b0 K).degree := by
    have hFdeg : (FPoly b0 K).degree = (K : WithBot ℕ) := by
      rw [degree_eq_natDegree (FPoly_monic b0 K).ne_zero, FPoly_natDegree]
    by_cases hK0 : K = 0
    · subst hK0
      have hRHS0 : RHS = 0 := by simp [RHS]
      rw [hRHS0, degree_zero, hFdeg]
      exact WithBot.bot_lt_coe 0
    · refine lt_of_le_of_lt (degree_sum_le _ _) ?_
      rw [sup_lt_iff (by rw [hFdeg]; exact WithBot.bot_lt_coe K)]
      intro a _
      refine lt_of_le_of_lt (degree_mul_le _ _) ?_
      have hC : (C (R.eval (rNode b0 a.1) / (FPoly b0 K).derivative.eval (rNode b0 a.1))).degree ≤ 0 :=
        degree_C_le
      have hP : (∏ b ∈ (Finset.univ : Finset (Fin K)).erase a,
          (X - C (rNode b0 b.1))).degree = ((K - 1 : ℕ) : WithBot ℕ) := by
        have hmon : (∏ b ∈ (Finset.univ : Finset (Fin K)).erase a,
            (X - C (rNode b0 b.1))).Monic :=
          monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _
        rw [degree_eq_natDegree hmon.ne_zero,
          natDegree_prod_of_monic _ _ fun _ _ => monic_X_sub_C _]
        have hsum : ∑ b ∈ (Finset.univ : Finset (Fin K)).erase a,
            (X - C (rNode b0 b.1)).natDegree = K - 1 := by
          simp [card_erase_of_mem]
        rw [hsum]
      calc (C _).degree + (∏ b ∈ (Finset.univ : Finset (Fin K)).erase a,
              (X - C (rNode b0 b.1))).degree
          ≤ 0 + ((K - 1 : ℕ) : WithBot ℕ) := add_le_add hC (le_of_eq hP)
        _ = ((K - 1 : ℕ) : WithBot ℕ) := zero_add _
        _ < (K : WithBot ℕ) := WithBot.coe_lt_coe.mpr (Nat.sub_lt (Nat.pos_of_ne_zero hK0) zero_lt_one)
        _ = (FPoly b0 K).degree := hFdeg.symm
  have hsub_deg : (R - RHS).degree < (FPoly b0 K).degree :=
    lt_of_le_of_lt (degree_sub_le R RHS) (max_lt hR hRHS_deg)
  have hsub0 : R - RHS = 0 := by
    by_contra hne
    exact not_lt_of_ge (degree_le_of_dvd hdvd hne) hsub_deg
  exact sub_eq_zero.mp hsub0

/-- Fundamental bridge: the real Euler-derivative functional `LReal P (FPoly b0 K)` agrees
identically with the algebraic functional `LPoly b0 xi0 K P`. -/
private lemma LReal_FPoly_eq_LPoly (K : ℕ) (P : Polynomial ℝ) :
    LReal P (FPoly b0 K) = LPoly b0 xi0 K P := by
  set Q := divByMonic P (FPoly b0 K)
  set R := modByMonic P (FPoly b0 K)
  have hP : P = R + FPoly b0 K * Q := (modByMonic_add_div P (FPoly b0 K)).symm
  have hRdeg : R.degree < (FPoly b0 K).degree := degree_modByMonic_lt P (FPoly_monic b0 K)
  have hRlag := FPoly_b0_lagrange K R hRdeg
  have hReval : ∀ a : Fin K, R.eval (rNode b0 a.1) = P.eval (rNode b0 a.1) := by
    intro a
    rw [hP, eval_add, eval_mul, FPoly_eval_rNode, zero_mul, add_zero]
  let c : Fin K → ℝ := fun a =>
    P.eval (rNode b0 a.1) / (FPoly b0 K).derivative.eval (rNode b0 a.1)
  have hrat_eq : ∀ x : ℝ, x ≤ 1 →
      ratDeriv P (FPoly b0 K) x =
        ratDeriv Q 1 x + ∑ a : Fin K, c a * ratDeriv 1 (X - C (rNode b0 a.1)) x := by
    intro x hx
    have hFne : (FPoly b0 K).eval x ≠ 0 := FPoly_b0_eval_ne_zero K hx
    rw [hP, ratDeriv_add, add_comm]
    congr 1
    · have := ratDeriv_mul_cancel_left Q 1 (FPoly b0 K) x (by simp) hFne
      simpa using this
    · rw [hRlag, ratDeriv_sum]
      refine sum_congr rfl fun a _ => ?_
      rw [hReval a, ratDeriv_C_mul]
      congr 1
      set Ga : Polynomial ℝ :=
        ∏ b ∈ (Finset.univ : Finset (Fin K)).erase a, (X - C (rNode b0 b.1))
      have hFfac : FPoly b0 K = Ga * (X - C (rNode b0 a.1)) := by
        unfold FPoly
        rw [mul_comm, ← mul_prod_erase Finset.univ _ (mem_univ a)]
      have hGne : Ga.eval x ≠ 0 := by
        intro h0
        have := congrArg (Polynomial.eval x) hFfac
        rw [eval_mul, h0, zero_mul] at this
        exact hFne this
      have hlin_ne : (X - C (rNode b0 a.1)).eval x ≠ 0 := by
        intro h0
        have := congrArg (Polynomial.eval x) hFfac
        rw [eval_mul, h0, mul_zero] at this
        exact hFne this
      have hcan := ratDeriv_mul_cancel_left 1 (X - C (rNode b0 a.1)) Ga x
        hlin_ne hGne
      rw [mul_one, ← hFfac] at hcan
      exact hcan
  unfold LReal
  have hterm : ∀ k : ℕ, (-1 : ℝ) ^ k * q0 ^ (2 * k + 1) * ratDeriv P (FPoly b0 K) (q0 ^ (2 * k + 1)) =
      (-1 : ℝ) ^ k * q0 ^ (2 * k + 1) * ratDeriv Q 1 (q0 ^ (2 * k + 1)) +
      ∑ a : Fin K, c a *
        ((-1 : ℝ) ^ k * q0 ^ (2 * k + 1) *
          ratDeriv 1 (X - C (rNode b0 a.1)) (q0 ^ (2 * k + 1))) := by
    intro k
    have hx1 : q0 ^ (2 * k + 1) ≤ 1 := pow_le_one₀ (le_of_lt q0_pos) (le_of_lt q0_lt_one)
    rw [hrat_eq _ hx1, mul_add, mul_sum]
    congr 1
    refine sum_congr rfl fun a _ => by ring
  simp_rw [hterm]
  have hsum_poles : ∀ a : Fin K, Summable (fun k : ℕ => c a *
      ((-1 : ℝ) ^ k * q0 ^ (2 * k + 1) *
        ratDeriv 1 (X - C (rNode b0 a.1)) (q0 ^ (2 * k + 1)))) := fun a =>
    (LReal_summable_pole (one_lt_pow₀ b0_gt_one (by omega : 2 * (a.1 + 1) ≠ 0))).mul_left (c a)
  rw [Summable.tsum_add (LReal_summable_one Q) (summable_sum fun a _ => hsum_poles a),
    Summable.tsum_finsetSum fun a _ => hsum_poles a]
  change LReal Q 1 + ∑ a : Fin K, _ = _
  rw [LReal_poly_one Q]
  unfold LPoly
  congr 1
  refine sum_congr rfl fun a _ => ?_
  rw [tsum_mul_left]
  change c a * LReal 1 (X - C (rNode b0 a.1)) = _
  rw [LReal_inv_X_sub_rNode a.1]

/-- Normalized denominator polynomial `D_K(x) = ∏_{a < K} (1 - q0^(2(a+1)) x)`. -/
noncomputable def DPoly (K : ℕ) : Polynomial ℝ :=
  ∏ a : Fin K, (1 - C (q0 ^ (2 * (a.1 + 1))) * X)

private lemma FPoly_b0_eq_C_mul_DPoly (K : ℕ) :
    FPoly b0 K = C ((-1 : ℝ) ^ K * b0 ^ (K * (K + 1))) * DPoly K := by
  have hsum_exp : ∑ a : Fin K, 2 * (a.1 + 1) = K * (K + 1) := by
    induction K with
    | zero => simp
    | succ K ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih]
      ring
  have hC : C ((-1 : ℝ) ^ K * b0 ^ (K * (K + 1))) =
      ∏ a : Fin K, C ((-1 : ℝ) * b0 ^ (2 * (a.1 + 1))) := by
    rw [← map_prod, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin,
      prod_pow_eq_pow_sum, hsum_exp]
  rw [hC]
  unfold FPoly DPoly
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun a _ => ?_
  have hbq : b0 ^ (2 * (a.1 + 1)) * q0 ^ (2 * (a.1 + 1)) = 1 := by
    rw [← mul_pow, b0_mul_q0, one_pow]
  calc X - C (rNode b0 a.1)
      = C ((-1 : ℝ) * b0 ^ (2 * (a.1 + 1))) -
          C ((-1 : ℝ) * (b0 ^ (2 * (a.1 + 1)) * q0 ^ (2 * (a.1 + 1)))) * X := by
            rw [hbq, rNode]
            simp only [map_neg, map_one, neg_one_mul]
            ring
    _ = C ((-1 : ℝ) * b0 ^ (2 * (a.1 + 1))) *
          (1 - C (q0 ^ (2 * (a.1 + 1))) * X) := by
            simp only [map_mul, map_neg, map_one]
            ring

private lemma LReal_DPoly_eq_mul_LPoly (K : ℕ) (P : Polynomial ℝ) :
    LReal P (DPoly K) = (-1 : ℝ) ^ K * b0 ^ (K * (K + 1)) * LPoly b0 xi0 K P := by
  rw [← LReal_FPoly_eq_LPoly K P, FPoly_b0_eq_C_mul_DPoly K]
  have hc : (-1 : ℝ) ^ K * b0 ^ (K * (K + 1)) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (by norm_num)) (ne_of_gt (pow_pos b0_pos _))
  unfold LReal
  have hterm : ∀ k : ℕ, (-1 : ℝ) ^ k * q0 ^ (2 * k + 1) *
      ratDeriv P (C ((-1 : ℝ) ^ K * b0 ^ (K * (K + 1))) * DPoly K) (q0 ^ (2 * k + 1)) =
      ((-1 : ℝ) ^ K * b0 ^ (K * (K + 1)))⁻¹ *
        ((-1 : ℝ) ^ k * q0 ^ (2 * k + 1) * ratDeriv P (DPoly K) (q0 ^ (2 * k + 1))) := by
    intro k
    rw [ratDeriv_C_mul_denom _ hc]; ring
  simp_rw [hterm, tsum_mul_left]
  rw [← mul_assoc, mul_inv_cancel₀ hc, one_mul]

/-- Repeated-root monic basis polynomials `B_j(x) = ∏_{l < j} (x - q0^(2(l/2) + 1))`. -/
noncomputable def repBasis (j : ℕ) : Polynomial ℝ :=
  ∏ l ∈ range j, (X - C (q0 ^ (2 * (l / 2) + 1)))

private lemma repBasis_monic (j : ℕ) : (repBasis j).Monic :=
  monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _

private lemma repBasis_natDegree (j : ℕ) : (repBasis j).natDegree = j := by
  unfold repBasis
  rw [natDegree_prod_of_monic _ _ fun _ _ => monic_X_sub_C _]
  simp only [natDegree_X_sub_C, sum_const, card_range, smul_eq_mul, mul_one]

private lemma sum_repBasis_exp (j : ℕ) :
    ∑ l ∈ range j, (2 * (l / 2) + 1) = aSeq j := by
  induction j with
  | zero => simp [aSeq]
  | succ j ih =>
    rw [sum_range_succ, ih]
    unfold aSeq
    rcases Nat.even_or_odd j with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have h1 : (m + m) / 2 = m := by omega
      have h2 : ((m + m) ^ 2 + 1) / 2 = 2 * m ^ 2 := by
        have : (m + m) ^ 2 + 1 = 2 * (2 * m ^ 2) + 1 := by ring
        omega
      have h3 : ((m + m + 1) ^ 2 + 1) / 2 = 2 * m ^ 2 + 2 * m + 1 := by
        have : (m + m + 1) ^ 2 + 1 = 2 * (2 * m ^ 2 + 2 * m + 1) := by ring
        omega
      omega
    · have h1 : (2 * m + 1) / 2 = m := by omega
      have h2 : ((2 * m + 1) ^ 2 + 1) / 2 = 2 * m ^ 2 + 2 * m + 1 := by
        have : (2 * m + 1) ^ 2 + 1 = 2 * (2 * m ^ 2 + 2 * m + 1) := by ring
        omega
      have h3 : ((2 * m + 1 + 1) ^ 2 + 1) / 2 = 2 * m ^ 2 + 4 * m + 2 := by
        have : (2 * m + 1 + 1) ^ 2 + 1 = 2 * (2 * m ^ 2 + 4 * m + 2) + 1 := by ring
        omega
      omega

/-- Exact identity `DeltaVal b0 xi0 K = det_{i,j < K} LReal (repBasis i * repBasis j) (DPoly K)`. -/
private lemma DeltaVal_b0_xi0_eq_det_repBasis (K : ℕ) :
    DeltaVal b0 xi0 K =
      Matrix.det (Matrix.of fun i j : Fin K => LReal (repBasis i.1 * repBasis j.1) (DPoly K)) := by
  let B : Matrix (Fin K) (Fin K) ℝ := Matrix.of fun i k => (repBasis i.1).coeff k.1
  have hB_tri : B.IsLowerTriangular := by
    intro i k hlt
    simp only [B, Matrix.of_apply]
    refine coeff_eq_zero_of_natDegree_lt ?_
    rw [repBasis_natDegree]
    exact hlt
  have hB_det : B.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular B hB_tri]
    refine prod_eq_one fun i _ => ?_
    simp only [B, Matrix.of_apply]
    have hlc := (repBasis_monic i.1).leadingCoeff
    rw [Polynomial.leadingCoeff, repBasis_natDegree] at hlc
    exact hlc
  have hB_poly : ∀ i : Fin K,
      ∑ k : Fin K, C (B i k) * X ^ k.1 = repBasis i.1 := by
    intro i
    have hsum := (repBasis i.1).as_sum_range' K (by rw [repBasis_natDegree]; exact i.2)
    rw [hsum, ← Fin.sum_univ_eq_sum_range]
    refine sum_congr rfl fun k _ => ?_
    rw [Polynomial.C_mul_X_pow_eq_monomial]
    rfl
  have hbasis := LPoly_basis_det b0 xi0 K B
  rw [hB_det, one_pow, one_mul] at hbasis
  have hmat_eq : (Matrix.of fun i j : Fin K => LReal (repBasis i.1 * repBasis j.1) (DPoly K)) =
      ((-1 : ℝ) ^ K * b0 ^ (K * (K + 1))) •
        Matrix.of fun i j : Fin K => LPoly b0 xi0 K (repBasis i.1 * repBasis j.1) := by
    refine Matrix.ext fun i j => ?_
    simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
    exact LReal_DPoly_eq_mul_LPoly K _
  rw [hmat_eq, Matrix.det_smul, Fintype.card_fin]
  have hdet_eq : Matrix.det (Matrix.of fun i j : Fin K => LPoly b0 xi0 K (repBasis i.1 * repBasis j.1)) =
      Matrix.det (Matrix.of fun i j : Fin K => LPoly b0 xi0 K (X ^ (i.1 + j.1))) := by
    rw [← hbasis]
    congr 1
    refine Matrix.ext fun i j => ?_
    simp only [Matrix.of_apply, hB_poly]
  rw [hdet_eq]
  unfold DeltaVal
  rw [mul_pow, ← pow_mul, ← pow_mul]
  congr 1
  congr 1
  congr 1
  ring

private lemma poly_derivative_prod_eval {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (f : ι → Polynomial ℝ) (x : ℝ) :
    (∏ i ∈ s, f i).derivative.eval x =
      ∑ i ∈ s, (f i).derivative.eval x * ∏ j ∈ s.erase i, (f j).eval x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha, derivative_mul, eval_add,
      eval_mul, eval_mul, ih, mul_sum, sum_insert ha,
      erase_insert ha]
    congr 1
    · rw [eval_prod]
    · refine sum_congr rfl fun i hi => ?_
      have hne : i ≠ a := fun h => ha (h ▸ hi)
      rw [Finset.erase_insert_of_ne hne.symm, prod_insert (by simp [ha])]
      ring

private lemma prod_one_sub_ge_one_sub_sum {ι : Type*} (s : Finset ι) (u : ι → ℝ)
    (hu0 : ∀ i ∈ s, 0 ≤ u i) (hu1 : ∀ i ∈ s, u i ≤ 1) :
    1 - ∑ i ∈ s, u i ≤ ∏ i ∈ s, (1 - u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [sum_insert ha, prod_insert ha]
    have ha0 : 0 ≤ u a := hu0 a (mem_insert_self a s)
    have ha1 : u a ≤ 1 := hu1 a (mem_insert_self a s)
    have hs := ih (fun i hi => hu0 i (mem_insert_of_mem hi))
      (fun i hi => hu1 i (mem_insert_of_mem hi))
    have hsum0 : 0 ≤ ∑ i ∈ s, u i :=
      sum_nonneg fun i hi => hu0 i (mem_insert_of_mem hi)
    have h1 : (1 - u a) * (1 - ∑ i ∈ s, u i) ≤ (1 - u a) * ∏ i ∈ s, (1 - u i) :=
      mul_le_mul_of_nonneg_left hs (by linarith)
    nlinarith

private lemma sum_quarter_pow_le (K : ℕ) :
    ∑ a : Fin K, ((1 : ℝ) / 4) ^ (a.1 + 1) ≤ (1 : ℝ) / 3 := by
  rw [Fin.sum_univ_eq_sum_range (fun a => ((1 : ℝ) / 4) ^ (a + 1))]
  have hsum : ∀ n : ℕ, ∑ a ∈ range n, ((1 : ℝ) / 4) ^ (a + 1) =
      ((1 : ℝ) / 3) * (1 - ((1 : ℝ) / 4) ^ n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, ih, pow_succ]
      ring
  rw [hsum K]
  have hpos : (0 : ℝ) ≤ ((1 : ℝ) / 4) ^ K := by positivity
  linarith

private lemma DPoly_bounds (K : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hxq : x ≤ q0) :
    (1 : ℝ) / 2 ≤ (DPoly K).eval x ∧ |(DPoly K).derivative.eval x / (DPoly K).eval x| ≤ 1 := by
  have hq0 : 0 < q0 := q0_pos
  have hterm_le : ∀ a : Fin K, q0 ^ (2 * (a.1 + 1)) * x ≤ ((1 : ℝ) / 4) ^ (a.1 + 1) := by
    intro a
    have hq2 : q0 ^ 2 ≤ (1 : ℝ) / 4 := by nlinarith [q0_pos, q0_lt_half]
    have hpow : q0 ^ (2 * (a.1 + 1)) ≤ ((1 : ℝ) / 4) ^ (a.1 + 1) := by
      rw [pow_mul]
      exact pow_le_pow_left₀ (by positivity) hq2 (a.1 + 1)
    have hx1 : x ≤ 1 := le_trans hxq (le_of_lt q0_lt_one)
    calc q0 ^ (2 * (a.1 + 1)) * x ≤ q0 ^ (2 * (a.1 + 1)) * 1 := mul_le_mul_of_nonneg_left hx1 (by positivity)
      _ = q0 ^ (2 * (a.1 + 1)) := mul_one _
      _ ≤ ((1 : ℝ) / 4) ^ (a.1 + 1) := hpow
  have hDge : (1 : ℝ) / 2 ≤ (DPoly K).eval x := by
    unfold DPoly
    rw [eval_prod]
    have h1 := prod_one_sub_ge_one_sub_sum (Finset.univ : Finset (Fin K))
      (fun a => q0 ^ (2 * (a.1 + 1)) * x)
      (fun a _ => mul_nonneg (by positivity) hx0)
      (fun a _ => le_trans (hterm_le a) (pow_le_one₀ (by norm_num) (by norm_num)))
    have h2 : ∑ a : Fin K, q0 ^ (2 * (a.1 + 1)) * x ≤ (1 : ℝ) / 3 :=
      le_trans (sum_le_sum fun a _ => hterm_le a) (sum_quarter_pow_le K)
    have hprod_eq : ∏ a : Fin K, (1 - C (q0 ^ (2 * (a.1 + 1))) * X).eval x =
        ∏ a : Fin K, (1 - q0 ^ (2 * (a.1 + 1)) * x) := by
      refine prod_congr rfl fun a _ => by simp
    rw [hprod_eq]
    linarith
  refine ⟨hDge, ?_⟩
  have hDne : (DPoly K).eval x ≠ 0 := by linarith
  have hlogder : (DPoly K).derivative.eval x / (DPoly K).eval x =
      ∑ a : Fin K, (-(q0 ^ (2 * (a.1 + 1)))) / (1 - q0 ^ (2 * (a.1 + 1)) * x) := by
    unfold DPoly
    rw [poly_derivative_prod_eval, sum_div]
    refine sum_congr rfl fun a _ => ?_
    have hfac_ne : (1 - q0 ^ (2 * (a.1 + 1)) * x) ≠ 0 := by
      have hle : q0 ^ (2 * (a.1 + 1)) * x ≤ (1 : ℝ) / 4 :=
        le_trans (hterm_le a) (by
          calc ((1 : ℝ) / 4) ^ (a.1 + 1) ≤ ((1 : ℝ) / 4) ^ 1 :=
                pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
            _ = 1 / 4 := pow_one _)
      linarith
    have hder_a : (1 - C (q0 ^ (2 * (a.1 + 1))) * X).derivative.eval x =
        -(q0 ^ (2 * (a.1 + 1))) := by
      simp only [derivative_sub, derivative_one, derivative_mul,
        derivative_C, derivative_X, zero_mul, mul_one, zero_add, zero_sub,
        eval_neg, eval_C]
    have hDfac : (∏ b : Fin K, (1 - C (q0 ^ (2 * (b.1 + 1))) * X)).eval x =
        (1 - q0 ^ (2 * (a.1 + 1)) * x) *
          ∏ b ∈ (Finset.univ : Finset (Fin K)).erase a,
            (1 - C (q0 ^ (2 * (b.1 + 1))) * X).eval x := by
      rw [eval_prod, ← mul_prod_erase Finset.univ _ (mem_univ a)]
      simp
    rw [hder_a, hDfac]
    have hprod_ne : ∏ b ∈ (Finset.univ : Finset (Fin K)).erase a,
        (1 - C (q0 ^ (2 * (b.1 + 1))) * X).eval x ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hDfac
      exact hDne hDfac
    field_simp [hfac_ne, hprod_ne]
  rw [hlogder]
  calc |∑ a : Fin K, -(q0 ^ (2 * (a.1 + 1))) / (1 - q0 ^ (2 * (a.1 + 1)) * x)|
      ≤ ∑ a : Fin K, |-(q0 ^ (2 * (a.1 + 1))) / (1 - q0 ^ (2 * (a.1 + 1)) * x)| :=
        abs_sum_le_sum_abs _ _
    _ ≤ ∑ a : Fin K, 2 * ((1 : ℝ) / 4) ^ (a.1 + 1) := by
        refine sum_le_sum fun a _ => ?_
        have hq2 : q0 ^ (2 * (a.1 + 1)) ≤ ((1 : ℝ) / 4) ^ (a.1 + 1) := by
          rw [pow_mul]
          exact pow_le_pow_left₀ (by positivity) (by nlinarith [q0_pos, q0_lt_half]) _
        have hden : (1 : ℝ) / 2 ≤ 1 - q0 ^ (2 * (a.1 + 1)) * x := by
          have hle : q0 ^ (2 * (a.1 + 1)) * x ≤ (1 : ℝ) / 4 :=
            le_trans (hterm_le a) (by
              calc ((1 : ℝ) / 4) ^ (a.1 + 1) ≤ ((1 : ℝ) / 4) ^ 1 :=
                    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
                _ = 1 / 4 := pow_one _)
          linarith
        rw [abs_div, abs_neg, abs_of_pos (pow_pos q0_pos _), abs_of_pos (by linarith)]
        rw [div_le_iff₀ (by linarith)]
        have h4nn : (0 : ℝ) ≤ ((1 : ℝ) / 4) ^ (a.1 + 1) := by positivity
        nlinarith
    _ = 2 * ∑ a : Fin K, ((1 : ℝ) / 4) ^ (a.1 + 1) := (mul_sum _ _ _).symm
    _ ≤ 2 * ((1 : ℝ) / 3) := by linarith [sum_quarter_pow_le K]
    _ ≤ 1 := by norm_num

private lemma repBasis_double_zero_of_lt_half {j k : ℕ} (hk : k < j / 2) :
    (repBasis j).eval (q0 ^ (2 * k + 1)) = 0 ∧
      (repBasis j).derivative.eval (q0 ^ (2 * k + 1)) = 0 := by
  have h2k0 : 2 * k ∈ range j := mem_range.mpr (by omega)
  have h2k1 : 2 * k + 1 ∈ range j := mem_range.mpr (by omega)
  have he1 : 2 * ((2 * k + 1) / 2) + 1 = 2 * k + 1 := by omega
  refine ⟨?_, ?_⟩
  · unfold repBasis
    rw [eval_prod]
    exact prod_eq_zero h2k0 (by simp)
  · unfold repBasis
    rw [poly_derivative_prod_eval]
    refine sum_eq_zero fun l _ => ?_
    by_cases hl : l = 2 * k
    · rw [prod_eq_zero (mem_erase.mpr ⟨by omega, h2k1⟩)]
      · ring
      · simp [he1]
    · rw [prod_eq_zero (mem_erase.mpr ⟨Ne.symm hl, h2k0⟩)]
      · ring
      · simp

private lemma repBasis_eval_and_deriv_bound (j k₀ k : ℕ) (hj : j / 2 ≤ k₀) (hk : k₀ ≤ k) :
    |(repBasis j).eval (q0 ^ (2 * k + 1))| ≤ q0 ^ aSeq j ∧
      q0 ^ (2 * k + 1) * |(repBasis j).derivative.eval (q0 ^ (2 * k + 1))| ≤
        (j : ℝ) * q0 ^ aSeq j * q0 ^ (2 * (k - k₀)) := by
  have hq0 : 0 < q0 := q0_pos
  have hfac : ∀ l ∈ range j,
      2 * (l / 2) + 1 ≤ 2 * k₀ + 1 ∧
        |q0 ^ (2 * k + 1) - q0 ^ (2 * (l / 2) + 1)| ≤ q0 ^ (2 * (l / 2) + 1) := by
    intro l hl
    have hl' : l < j := mem_range.mp hl
    have hle0 : 2 * (l / 2) + 1 ≤ 2 * k₀ + 1 := by omega
    have hle : 2 * (l / 2) + 1 ≤ 2 * k + 1 := by omega
    refine ⟨hle0, ?_⟩
    have hpow : q0 ^ (2 * k + 1) ≤ q0 ^ (2 * (l / 2) + 1) :=
      pow_le_pow_of_le_one (le_of_lt q0_pos) (le_of_lt q0_lt_one) hle
    have hpos : 0 < q0 ^ (2 * k + 1) := pow_pos q0_pos _
    rw [abs_of_nonpos (by linarith)]
    linarith
  have hprod_q : ∏ l ∈ range j, q0 ^ (2 * (l / 2) + 1) = q0 ^ aSeq j := by
    rw [prod_pow_eq_pow_sum, sum_repBasis_exp]
  refine ⟨?_, ?_⟩
  · unfold repBasis
    rw [eval_prod, abs_prod, ← hprod_q]
    refine prod_le_prod (fun _ _ => abs_nonneg _) fun l hl => ?_
    simpa using (hfac l hl).2
  · unfold repBasis
    have hsum_abs : |∑ l ∈ range j,
        (X - C (q0 ^ (2 * (l / 2) + 1))).derivative.eval (q0 ^ (2 * k + 1)) *
          ∏ l' ∈ (range j).erase l,
            (X - C (q0 ^ (2 * (l' / 2) + 1))).eval (q0 ^ (2 * k + 1))| ≤
        ∑ l ∈ range j,
          ∏ l' ∈ (range j).erase l, q0 ^ (2 * (l' / 2) + 1) := by
      refine le_trans (abs_sum_le_sum_abs _ _) (sum_le_sum fun l _ => ?_)
      simp only [derivative_sub, derivative_X, derivative_C,
        sub_zero, eval_one, one_mul, abs_prod]
      refine prod_le_prod (fun _ _ => abs_nonneg _) fun l' hl' => ?_
      simpa using (hfac l' (Finset.mem_of_mem_erase hl')).2
    calc q0 ^ (2 * k + 1) * |(∏ l ∈ range j,
            (X - C (q0 ^ (2 * (l / 2) + 1)))).derivative.eval (q0 ^ (2 * k + 1))|
        ≤ q0 ^ (2 * k + 1) * ∑ l ∈ range j,
            ∏ l' ∈ (range j).erase l, q0 ^ (2 * (l' / 2) + 1) := by
          rw [poly_derivative_prod_eval]
          exact mul_le_mul_of_nonneg_left hsum_abs (by positivity)
      _ = ∑ l ∈ range j, q0 ^ (2 * k + 1) *
            ∏ l' ∈ (range j).erase l, q0 ^ (2 * (l' / 2) + 1) := mul_sum _ _ _
      _ ≤ ∑ _l ∈ range j, q0 ^ aSeq j * q0 ^ (2 * (k - k₀)) := by
          refine sum_le_sum fun l hl => ?_
          have hle0 := (hfac l hl).1
          have hmul : q0 ^ (2 * (l / 2) + 1) *
              ∏ l' ∈ (range j).erase l, q0 ^ (2 * (l' / 2) + 1) = q0 ^ aSeq j := by
            rw [mul_prod_erase (range j) (fun l' => q0 ^ (2 * (l' / 2) + 1)) hl,
              hprod_q]
          have hgap : q0 ^ (2 * k + 1) ≤ q0 ^ (2 * (l / 2) + 1) * q0 ^ (2 * (k - k₀)) := by
            rw [← pow_add]
            exact pow_le_pow_of_le_one (le_of_lt q0_pos) (le_of_lt q0_lt_one) (by omega)
          calc q0 ^ (2 * k + 1) * ∏ l' ∈ (range j).erase l, q0 ^ (2 * (l' / 2) + 1)
              ≤ (q0 ^ (2 * (l / 2) + 1) * q0 ^ (2 * (k - k₀))) *
                  ∏ l' ∈ (range j).erase l, q0 ^ (2 * (l' / 2) + 1) :=
                mul_le_mul_of_nonneg_right hgap (prod_nonneg fun _ _ => by positivity)
            _ = (q0 ^ (2 * (l / 2) + 1) *
                  ∏ l' ∈ (range j).erase l, q0 ^ (2 * (l' / 2) + 1)) * q0 ^ (2 * (k - k₀)) := by
                ring
            _ = q0 ^ aSeq j * q0 ^ (2 * (k - k₀)) := by rw [hmul]
      _ = (j : ℝ) * q0 ^ aSeq j * q0 ^ (2 * (k - k₀)) := by simp [mul_assoc]

/-- Entrywise cubic-decay bound for the repeated-root matrix. -/
private lemma abs_LReal_repBasis_mul_le (K i j : ℕ) :
    |LReal (repBasis i * repBasis j) (DPoly K)| ≤
      4 * ((i : ℝ) + (j : ℝ) + 1) * q0 ^ (aSeq i + aSeq j) := by
  have hq0 : 0 < q0 := q0_pos
  set k₀ : ℕ := max (i / 2) (j / 2)
  have hterm_zero : ∀ k < k₀,
      (-1 : ℝ) ^ k * q0 ^ (2 * k + 1) *
        ratDeriv (repBasis i * repBasis j) (DPoly K) (q0 ^ (2 * k + 1)) = 0 := by
    intro k hk
    have hP0 : (repBasis i * repBasis j).eval (q0 ^ (2 * k + 1)) = 0 ∧
        (repBasis i * repBasis j).derivative.eval (q0 ^ (2 * k + 1)) = 0 := by
      rcases lt_max_iff.mp hk with hi | hj
      · obtain ⟨h0, h1⟩ := repBasis_double_zero_of_lt_half hi
        simp [derivative_mul, h0, h1]
      · obtain ⟨h0, h1⟩ := repBasis_double_zero_of_lt_half hj
        simp [derivative_mul, h0, h1]
    unfold ratDeriv
    rw [hP0.1, hP0.2]
    ring
  have hterm_bound : ∀ k : ℕ, k₀ ≤ k →
      |(-1 : ℝ) ^ k * q0 ^ (2 * k + 1) *
        ratDeriv (repBasis i * repBasis j) (DPoly K) (q0 ^ (2 * k + 1))| ≤
      2 * ((i : ℝ) + (j : ℝ) + 1) * q0 ^ (aSeq i + aSeq j) * q0 ^ (2 * (k - k₀)) := by
    intro k hk
    set x := q0 ^ (2 * k + 1)
    have hx0 : 0 ≤ x := by positivity
    have hxq : x ≤ q0 := by
      calc q0 ^ (2 * k + 1) ≤ q0 ^ 1 :=
            pow_le_pow_of_le_one (le_of_lt q0_pos) (le_of_lt q0_lt_one) (by omega)
        _ = q0 := pow_one q0
    obtain ⟨hDge, hDlog⟩ := DPoly_bounds K hx0 hxq
    have hDne : (DPoly K).eval x ≠ 0 := by linarith
    obtain ⟨hBi, hBi'⟩ := repBasis_eval_and_deriv_bound i k₀ k (le_max_left _ _) hk
    obtain ⟨hBj, hBj'⟩ := repBasis_eval_and_deriv_bound j k₀ k (le_max_right _ _) hk
    have hP_abs : |(repBasis i * repBasis j).eval x| ≤ q0 ^ (aSeq i + aSeq j) := by
      rw [eval_mul, abs_mul, pow_add]
      exact mul_le_mul hBi hBj (abs_nonneg _) (by positivity)
    have hP'_abs : x * |(repBasis i * repBasis j).derivative.eval x| ≤
        ((i : ℝ) + (j : ℝ)) * q0 ^ (aSeq i + aSeq j) * q0 ^ (2 * (k - k₀)) := by
      rw [derivative_mul, eval_add, eval_mul, eval_mul]
      calc x * |(repBasis i).derivative.eval x * (repBasis j).eval x +
              (repBasis i).eval x * (repBasis j).derivative.eval x|
          ≤ x * (|(repBasis i).derivative.eval x| * |(repBasis j).eval x| +
              |(repBasis i).eval x| * |(repBasis j).derivative.eval x|) := by
            refine mul_le_mul_of_nonneg_left ?_ hx0
            calc |(repBasis i).derivative.eval x * (repBasis j).eval x +
                    (repBasis i).eval x * (repBasis j).derivative.eval x|
                ≤ |(repBasis i).derivative.eval x * (repBasis j).eval x| +
                    |(repBasis i).eval x * (repBasis j).derivative.eval x| := abs_add_le _ _
              _ = _ := by rw [abs_mul, abs_mul]
        _ = (x * |(repBasis i).derivative.eval x|) * |(repBasis j).eval x| +
              |(repBasis i).eval x| * (x * |(repBasis j).derivative.eval x|) := by ring
        _ ≤ ((i : ℝ) * q0 ^ aSeq i * q0 ^ (2 * (k - k₀))) * q0 ^ aSeq j +
              q0 ^ aSeq i * ((j : ℝ) * q0 ^ aSeq j * q0 ^ (2 * (k - k₀))) :=
            add_le_add (mul_le_mul hBi' hBj (abs_nonneg _) (by positivity))
              (mul_le_mul hBi hBj' (by positivity) (by positivity))
        _ = ((i : ℝ) + (j : ℝ)) * q0 ^ (aSeq i + aSeq j) * q0 ^ (2 * (k - k₀)) := by
            rw [pow_add]; ring
    have hrat_split : ratDeriv (repBasis i * repBasis j) (DPoly K) x =
        (repBasis i * repBasis j).derivative.eval x / (DPoly K).eval x -
        (repBasis i * repBasis j).eval x *
          ((DPoly K).derivative.eval x / (DPoly K).eval x) / (DPoly K).eval x := by
      unfold ratDeriv
      field_simp [hDne]
    rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg hx0, hrat_split]
    have hinvD : |(DPoly K).eval x|⁻¹ ≤ 2 := by
      rw [abs_of_pos (by linarith)]
      rw [inv_le_comm₀ (by linarith) (by norm_num)]
      linarith
    have hx_le_gap : x ≤ q0 ^ (2 * (k - k₀)) :=
      pow_le_pow_of_le_one (le_of_lt q0_pos) (le_of_lt q0_lt_one) (by omega)
    calc x * |(repBasis i * repBasis j).derivative.eval x / (DPoly K).eval x -
            (repBasis i * repBasis j).eval x *
              ((DPoly K).derivative.eval x / (DPoly K).eval x) / (DPoly K).eval x|
        ≤ x * (|(repBasis i * repBasis j).derivative.eval x| * |(DPoly K).eval x|⁻¹ +
            |(repBasis i * repBasis j).eval x| *
              |(DPoly K).derivative.eval x / (DPoly K).eval x| * |(DPoly K).eval x|⁻¹) := by
          refine mul_le_mul_of_nonneg_left ?_ hx0
          calc |(repBasis i * repBasis j).derivative.eval x / (DPoly K).eval x -
                  (repBasis i * repBasis j).eval x *
                    ((DPoly K).derivative.eval x / (DPoly K).eval x) / (DPoly K).eval x|
              ≤ |(repBasis i * repBasis j).derivative.eval x / (DPoly K).eval x| +
                  |(repBasis i * repBasis j).eval x *
                    ((DPoly K).derivative.eval x / (DPoly K).eval x) / (DPoly K).eval x| := abs_sub _ _
            _ = _ := by rw [abs_div, abs_div, abs_mul, div_eq_mul_inv, div_eq_mul_inv]
      _ ≤ (x * |(repBasis i * repBasis j).derivative.eval x|) * 2 +
            x * (|(repBasis i * repBasis j).eval x| * 1 * 2) := by
          have h1 : x * (|(repBasis i * repBasis j).derivative.eval x| * |(DPoly K).eval x|⁻¹) ≤
              (x * |(repBasis i * repBasis j).derivative.eval x|) * 2 := by
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_left hinvD (by positivity)
          have h2 : x * (|(repBasis i * repBasis j).eval x| *
              |(DPoly K).derivative.eval x / (DPoly K).eval x| * |(DPoly K).eval x|⁻¹) ≤
              x * (|(repBasis i * repBasis j).eval x| * 1 * 2) := by
            refine mul_le_mul_of_nonneg_left ?_ hx0
            exact mul_le_mul (mul_le_mul_of_nonneg_left hDlog (abs_nonneg _))
              hinvD (inv_nonneg.mpr (abs_nonneg _)) (by positivity)
          linarith
      _ ≤ ((i : ℝ) + (j : ℝ)) * q0 ^ (aSeq i + aSeq j) * q0 ^ (2 * (k - k₀)) * 2 +
            q0 ^ (2 * (k - k₀)) * (q0 ^ (aSeq i + aSeq j) * 1 * 2) := by
          refine add_le_add (mul_le_mul_of_nonneg_right hP'_abs (by norm_num)) ?_
          exact mul_le_mul hx_le_gap (by linarith) (by positivity) (by positivity)
      _ = 2 * ((i : ℝ) + (j : ℝ) + 1) * q0 ^ (aSeq i + aSeq j) * q0 ^ (2 * (k - k₀)) := by ring
  have hD_summ : Summable (fun k : ℕ =>
      (-1 : ℝ) ^ k * q0 ^ (2 * k + 1) *
        ratDeriv (repBasis i * repBasis j) (DPoly K) (q0 ^ (2 * k + 1))) := by
    refine LReal_summable_of_denom_bound _ (DPoly K) (by norm_num : (0 : ℝ) < 1 / 2) fun k => ?_
    have hxq : q0 ^ (2 * k + 1) ≤ q0 := by
      calc q0 ^ (2 * k + 1) ≤ q0 ^ 1 :=
            pow_le_pow_of_le_one (le_of_lt q0_pos) (le_of_lt q0_lt_one) (by omega)
        _ = q0 := pow_one q0
    have hge := (DPoly_bounds K (by positivity) hxq).1
    rw [abs_of_pos (by linarith)]; exact hge
  unfold LReal
  rw [← hD_summ.sum_add_tsum_nat_add k₀]
  have hhead0 : ∑ k ∈ range k₀, (-1 : ℝ) ^ k * q0 ^ (2 * k + 1) *
      ratDeriv (repBasis i * repBasis j) (DPoly K) (q0 ^ (2 * k + 1)) = 0 :=
    sum_eq_zero fun k hk => hterm_zero k (mem_range.mp hk)
  rw [hhead0, zero_add]
  have hgeo_summ : Summable (fun m : ℕ =>
      2 * ((i : ℝ) + (j : ℝ) + 1) * q0 ^ (aSeq i + aSeq j) * (q0 ^ 2) ^ m) :=
    (summable_geometric_of_lt_one (by positivity) (by nlinarith [q0_pos, q0_lt_half])).mul_left _
  have hnorm_summ : Summable (fun m : ℕ =>
      ‖(-1 : ℝ) ^ (m + k₀) * q0 ^ (2 * (m + k₀) + 1) *
        ratDeriv (repBasis i * repBasis j) (DPoly K) (q0 ^ (2 * (m + k₀) + 1))‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_) hgeo_summ
    rw [Real.norm_eq_abs]
    have hb := hterm_bound (m + k₀) (by omega)
    rw [Nat.add_sub_cancel, pow_mul] at hb
    exact hb
  calc |∑' m : ℕ, (-1 : ℝ) ^ (m + k₀) * q0 ^ (2 * (m + k₀) + 1) *
          ratDeriv (repBasis i * repBasis j) (DPoly K) (q0 ^ (2 * (m + k₀) + 1))|
      ≤ ∑' m : ℕ, ‖(-1 : ℝ) ^ (m + k₀) * q0 ^ (2 * (m + k₀) + 1) *
          ratDeriv (repBasis i * repBasis j) (DPoly K) (q0 ^ (2 * (m + k₀) + 1))‖ := by
        simpa [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hnorm_summ
    _ ≤ ∑' m : ℕ, 2 * ((i : ℝ) + (j : ℝ) + 1) * q0 ^ (aSeq i + aSeq j) * (q0 ^ 2) ^ m := by
        refine hnorm_summ.tsum_le_tsum (fun m => ?_) hgeo_summ
        rw [Real.norm_eq_abs]
        have hb := hterm_bound (m + k₀) (by omega)
        rw [Nat.add_sub_cancel, pow_mul] at hb
        exact hb
    _ = 2 * ((i : ℝ) + (j : ℝ) + 1) * q0 ^ (aSeq i + aSeq j) * (1 - q0 ^ 2)⁻¹ := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) (by nlinarith [q0_pos, q0_lt_half])]
    _ ≤ 2 * ((i : ℝ) + (j : ℝ) + 1) * q0 ^ (aSeq i + aSeq j) * 2 := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hq2 : q0 ^ 2 ≤ (1 : ℝ) / 4 := by nlinarith [q0_pos, q0_lt_half]
        rw [inv_le_comm₀ (by linarith) (by norm_num)]
        linarith
    _ = 4 * ((i : ℝ) + (j : ℝ) + 1) * q0 ^ (aSeq i + aSeq j) := by ring

private lemma factorial_le_pow_self (K : ℕ) : K.factorial ≤ K ^ K := by
  cases K with
  | zero => simp
  | succ n =>
    have haux : ∀ m : ℕ, m ≤ n + 1 → m.factorial ≤ (n + 1) ^ m := by
      intro m hm
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Nat.factorial_succ, pow_succ']
        exact Nat.mul_le_mul hm (ih (by omega))
    exact haux (n + 1) le_rfl

/-- Cubic decay bound on `|DeltaVal b0 xi0 K|`. -/
private lemma abs_DeltaVal_b0_xi0_le (K : ℕ) (hK : 1 ≤ K) :
    |DeltaVal b0 xi0 K| ≤ (8 * (K : ℝ) ^ 2) ^ K * q0 ^ bK K := by
  have hq0 : 0 < q0 := q0_pos
  rw [DeltaVal_b0_xi0_eq_det_repBasis K, Matrix.det_apply]
  calc |∑ σ : Equiv.Perm (Fin K),
          Equiv.Perm.sign σ • ∏ i : Fin K, LReal (repBasis (σ i).1 * repBasis i.1) (DPoly K)|
      ≤ ∑ σ : Equiv.Perm (Fin K),
          |Equiv.Perm.sign σ • ∏ i : Fin K, LReal (repBasis (σ i).1 * repBasis i.1) (DPoly K)| :=
        abs_sum_le_sum_abs _ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin K), (8 * (K : ℝ)) ^ K * q0 ^ bK K := by
        refine sum_le_sum fun σ _ => ?_
        rw [Units.smul_def, zsmul_eq_mul, abs_mul]
        have hsign : |((Equiv.Perm.sign σ : ℤ) : ℝ)| = 1 := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
        rw [hsign, one_mul, abs_prod]
        calc ∏ i : Fin K, |LReal (repBasis (σ i).1 * repBasis i.1) (DPoly K)|
            ≤ ∏ i : Fin K, (4 * (((σ i).1 : ℝ) + (i.1 : ℝ) + 1) * q0 ^ (aSeq (σ i).1 + aSeq i.1)) :=
              prod_le_prod (fun _ _ => abs_nonneg _) fun i _ =>
                abs_LReal_repBasis_mul_le K (σ i).1 i.1
          _ = (∏ i : Fin K, (4 * (((σ i).1 : ℝ) + (i.1 : ℝ) + 1))) *
                ∏ i : Fin K, q0 ^ (aSeq (σ i).1 + aSeq i.1) := prod_mul_distrib
          _ ≤ (∏ _i : Fin K, (8 * (K : ℝ))) * ∏ i : Fin K, q0 ^ (aSeq (σ i).1 + aSeq i.1) := by
              refine mul_le_mul_of_nonneg_right ?_ (prod_nonneg fun _ _ => by positivity)
              refine prod_le_prod (fun _ _ => by positivity) fun i _ => ?_
              have h1 : (σ i).1 + 1 ≤ K := (σ i).2
              have h2 : i.1 + 1 ≤ K := i.2
              have h1r : ((σ i).1 : ℝ) + 1 ≤ (K : ℝ) := by exact_mod_cast h1
              have h2r : (i.1 : ℝ) + 1 ≤ (K : ℝ) := by exact_mod_cast h2
              linarith
          _ = (8 * (K : ℝ)) ^ K * q0 ^ bK K := by
              rw [prod_const, card_univ, Fintype.card_fin]
              congr 1
              rw [prod_pow_eq_pow_sum, sum_add_distrib,
                Equiv.sum_comp σ (fun i : Fin K => aSeq i.1), ← two_mul,
                Fin.sum_univ_eq_sum_range]
              rfl
    _ = ((K.factorial : ℕ) : ℝ) * ((8 * (K : ℝ)) ^ K * q0 ^ bK K) := by
        rw [sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
    _ ≤ ((K : ℝ) ^ K) * ((8 * (K : ℝ)) ^ K * q0 ^ bK K) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact_mod_cast factorial_le_pow_self K
    _ = (8 * (K : ℝ) ^ 2) ^ K * q0 ^ bK K := by
        rw [← mul_assoc, ← mul_pow]; ring_nf

/-- Main real-place cubic decay estimate:
`|P_K(b0, xi0)| ≤ exp(-(61 / 22050) * log b0 * K^3 + C * K^2 * (log (2 K) + 1))`. -/
private lemma abs_evalBivar_PK_b0_xi0_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ K : ℕ, 1 ≤ K →
      |evalBivar (PK K) b0 xi0| ≤
        Real.exp (-((61 : ℝ) / 22050) * Real.log b0 * (K : ℝ) ^ 3 +
          C * (K : ℝ) ^ 2 * (Real.log (2 * (K : ℝ)) + 1)) := by
  rcases abs_eval_rawCK_b0_le with ⟨C1, hC1, hraw⟩
  have hlogb : 0 < Real.log b0 := Real.log_pos b0_gt_one
  have hq0 : 0 < q0 := q0_pos
  refine ⟨C1 + 2 * Real.log b0 + 3, by positivity, fun K hK => ?_⟩
  have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hlog2K : 0 ≤ Real.log (2 * (K : ℝ)) := Real.log_nonneg (by linarith)
  have hspec := congrArg abs (evalBivar_PK_b0 K xi0)
  rw [abs_mul, abs_pow, abs_of_pos b0_pos, abs_mul] at hspec
  have hb0c_pos : 0 < b0 ^ cK K := pow_pos b0_pos _
  have hPK_eq : |evalBivar (PK K) b0 xi0| =
      |(rawCK K).eval₂ (Int.castRingHom ℝ) b0| * |DeltaVal b0 xi0 K| / b0 ^ cK K := by
    rw [← hspec, mul_div_cancel_left₀ _ (ne_of_gt hb0c_pos)]
  rw [hPK_eq]
  have h8K : (8 * (K : ℝ) ^ 2) ^ K ≤ Real.exp (3 * (K : ℝ) * Real.log (2 * (K : ℝ))) := by
    have hle : 8 * (K : ℝ) ^ 2 ≤ (2 * (K : ℝ)) ^ 3 := by nlinarith
    calc (8 * (K : ℝ) ^ 2) ^ K ≤ ((2 * (K : ℝ)) ^ 3) ^ K :=
          pow_le_pow_left₀ (by positivity) hle K
      _ = (2 * (K : ℝ)) ^ (3 * K) := by rw [← pow_mul]
      _ = Real.exp (3 * (K : ℝ) * Real.log (2 * (K : ℝ))) := by
          rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by linarith)]
          push_cast; ring_nf
  have hq_div : q0 ^ bK K / b0 ^ cK K = Real.exp (-((cK K + bK K : ℕ) : ℝ) * Real.log b0) := by
    rw [q0_eq_b0_inv, inv_pow, div_eq_mul_inv, ← mul_inv, ← pow_add, add_comm (bK K) (cK K),
      ← Real.rpow_natCast, Real.rpow_def_of_pos b0_pos, ← Real.exp_neg]
    congr 1; ring
  have hcb_ge : ((7 : ℝ) / 6) * (K : ℝ) ^ 3 - 2 * (K : ℝ) ^ 2 ≤ ((cK K + bK K : ℕ) : ℝ) := by
    have hex := cK_add_bK_exact K
    have hexR : (12 : ℝ) * ((cK K + bK K : ℕ) : ℝ) + 3 * (K : ℝ) ^ 2 + 2 * (K : ℝ) +
        9 * ((K % 2 : ℕ) : ℝ) = 14 * (K : ℝ) ^ 3 := by
      exact_mod_cast hex
    have hmod : ((K % 2 : ℕ) : ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.mp (Nat.mod_lt K (by norm_num))
    nlinarith
  calc |(rawCK K).eval₂ (Int.castRingHom ℝ) b0| * |DeltaVal b0 xi0 K| / b0 ^ cK K
      ≤ Real.exp (((115488 : ℝ) / 99225) * Real.log b0 * (K : ℝ) ^ 3 +
          C1 * (K : ℝ) ^ 2 * (Real.log (2 * (K : ℝ)) + 1)) *
        ((8 * (K : ℝ) ^ 2) ^ K * q0 ^ bK K) / b0 ^ cK K := by
        refine div_le_div_of_nonneg_right ?_ (le_of_lt hb0c_pos)
        exact mul_le_mul (hraw K hK) (abs_DeltaVal_b0_xi0_le K hK) (abs_nonneg _) (by positivity)
    _ = Real.exp (((115488 : ℝ) / 99225) * Real.log b0 * (K : ℝ) ^ 3 +
          C1 * (K : ℝ) ^ 2 * (Real.log (2 * (K : ℝ)) + 1)) *
        (8 * (K : ℝ) ^ 2) ^ K * (q0 ^ bK K / b0 ^ cK K) := by ring
    _ ≤ Real.exp (((115488 : ℝ) / 99225) * Real.log b0 * (K : ℝ) ^ 3 +
          C1 * (K : ℝ) ^ 2 * (Real.log (2 * (K : ℝ)) + 1)) *
        Real.exp (3 * (K : ℝ) * Real.log (2 * (K : ℝ))) *
        Real.exp (-((cK K + bK K : ℕ) : ℝ) * Real.log b0) := by
        rw [← hq_div]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact mul_le_mul_of_nonneg_left h8K (by positivity)
    _ = Real.exp (((115488 : ℝ) / 99225) * Real.log b0 * (K : ℝ) ^ 3 +
          C1 * (K : ℝ) ^ 2 * (Real.log (2 * (K : ℝ)) + 1) +
          3 * (K : ℝ) * Real.log (2 * (K : ℝ)) - ((cK K + bK K : ℕ) : ℝ) * Real.log b0) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp (-((61 : ℝ) / 22050) * Real.log b0 * (K : ℝ) ^ 3 +
          (C1 + 2 * Real.log b0 + 3) * (K : ℝ) ^ 2 * (Real.log (2 * (K : ℝ)) + 1)) := by
        apply Real.exp_le_exp.mpr
        have hKsq : (K : ℝ) ≤ (K : ℝ) ^ 2 := by nlinarith
        have h3 : 3 * (K : ℝ) * Real.log (2 * (K : ℝ)) ≤
            3 * (K : ℝ) ^ 2 * (Real.log (2 * (K : ℝ)) + 1) := by nlinarith
        have h2 : 2 * Real.log b0 * (K : ℝ) ^ 2 ≤
            2 * Real.log b0 * (K : ℝ) ^ 2 * (Real.log (2 * (K : ℝ)) + 1) :=
          le_mul_of_one_le_right (by positivity) (by linarith)
        nlinarith

/-! ## Section 5: Conjugate Place Estimate at `t = q0` via Circle Bound and Roots of Unity -/

private lemma polySum_mu_sum {F : Type*} [Field F] {ι : Type*} (s : Finset ι)
    (t : F) (f : ι → Polynomial F) :
    (∑ i ∈ s, f i).sum (fun j c => c * muVal t j) =
      ∑ i ∈ s, (f i).sum (fun j c => c * muVal t j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [sum_insert hi, polySum_mu_add, ih, sum_insert hi]

private lemma polySum_mu_X_pow {F : Type*} [Field F] (t : F) (j : ℕ) :
    (X ^ j : Polynomial F).sum (fun i c => c * muVal t i) = muVal t j := by
  rw [Polynomial.X_pow_eq_monomial, Polynomial.sum_monomial_index]
  · simp
  · simp

private lemma X_sub_C_mul_geom_add {F : Type*} [Field F] (r : F) (k : ℕ) :
    (X - C r) *
      (∑ j ∈ range k, C (r ^ (k - 1 - j)) * X ^ j) +
      C (r ^ k) = X ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hsplit : (∑ j ∈ range (k + 1), C (r ^ (k - j)) * X ^ j) =
        C r *
          (∑ j ∈ range k, C (r ^ (k - 1 - j)) * X ^ j) +
          X ^ k := by
      rw [sum_range_succ, mul_sum]
      simp only [Nat.sub_self, pow_zero, map_one, one_mul]
      congr 1
      refine sum_congr rfl fun j hj => ?_
      have hj' : j < k := mem_range.mp hj
      have hexp : k - j = (k - 1 - j) + 1 := by omega
      rw [hexp, pow_succ', map_mul, mul_assoc]
    have hsub : k + 1 - 1 = k := Nat.add_sub_cancel k 1
    rw [hsub, hsplit]
    calc (X - C r) *
            (C r *
              (∑ j ∈ range k, C (r ^ (k - 1 - j)) * X ^ j) +
              X ^ k) + C (r ^ (k + 1))
        = C r * ((X - C r) *
            (∑ j ∈ range k, C (r ^ (k - 1 - j)) * X ^ j) +
            C (r ^ k)) +
            X ^ (k + 1) - C r * X ^ k := by
          rw [pow_succ', pow_succ', map_mul]; ring
      _ = C r * X ^ k + X ^ (k + 1) -
            C r * X ^ k := by rw [ih]
      _ = X ^ (k + 1) := by ring

private lemma rNode_injective_of_one_lt_norm {t : ℂ} (ht : 1 < ‖t‖) :
    Function.Injective (rNode t) := by
  intro a b hab
  have hnorm : ‖t‖ ^ (2 * (a + 1)) = ‖t‖ ^ (2 * (b + 1)) := by
    have h := congrArg norm hab
    simpa [rNode, norm_pow] using h
  have hexp : 2 * (a + 1) = 2 * (b + 1) :=
    StrictMono.injective (pow_right_strictMono₀ ht) hnorm
  omega

private lemma FPoly_complex_lagrange_one (K : ℕ) (hK : 1 ≤ K) {t : ℂ} (ht : 1 < ‖t‖) :
    (1 : Polynomial ℂ) = ∑ a : Fin K,
      C (((FPoly t K).derivative.eval (rNode t a.1))⁻¹) *
        ∏ b ∈ (Finset.univ : Finset (Fin K)).erase a, (X - C (rNode t b.1)) := by
  set RHS : Polynomial ℂ := ∑ a : Fin K,
      C (((FPoly t K).derivative.eval (rNode t a.1))⁻¹) *
        ∏ b ∈ (Finset.univ : Finset (Fin K)).erase a, (X - C (rNode t b.1))
  have hder_ne : ∀ c : Fin K, (FPoly t K).derivative.eval (rNode t c.1) ≠ 0 := by
    intro c
    rw [FPoly_derivative_eval_rNode, prod_ne_zero_iff]
    intro b hb
    exact sub_ne_zero.mpr fun h =>
      (mem_erase.mp hb).1 (Fin.ext (rNode_injective_of_one_lt_norm ht h).symm)
  have hroots : ∀ c : Fin K, ((1 : Polynomial ℂ) - RHS).eval (rNode t c.1) = 0 := by
    intro c
    rw [eval_sub, eval_one, sub_eq_zero]
    symm
    dsimp only [RHS]
    rw [eval_finsetSum, sum_eq_single c]
    · rw [eval_mul, eval_C, eval_prod]
      have hprod : ∏ b ∈ (Finset.univ : Finset (Fin K)).erase c,
          (X - C (rNode t b.1)).eval (rNode t c.1) =
          (FPoly t K).derivative.eval (rNode t c.1) := by
        rw [FPoly_derivative_eval_rNode]
        refine prod_congr rfl fun b _ => by simp
      rw [hprod, inv_mul_cancel₀ (hder_ne c)]
    · intro a _ hac
      rw [eval_mul, eval_C, eval_prod,
        prod_eq_zero (mem_erase.mpr ⟨Ne.symm hac, mem_univ c⟩)]
      · ring
      · simp
    · intro hnot; exact absurd (mem_univ c) hnot
  have hdvd : FPoly t K ∣ (1 : Polynomial ℂ) - RHS :=
    poly_prod_X_sub_C_dvd_of_roots Finset.univ (fun c : Fin K => rNode t c.1)
      (fun a _ b _ h => Fin.ext (rNode_injective_of_one_lt_norm ht h))
      ((1 : Polynomial ℂ) - RHS) (fun c _ => hroots c)
  have hFdeg : (FPoly t K).degree = (K : WithBot ℕ) := by
    rw [degree_eq_natDegree (FPoly_monic t K).ne_zero, FPoly_natDegree]
  have hRHS_deg : RHS.degree < (FPoly t K).degree := by
    refine lt_of_le_of_lt (degree_sum_le _ _) ?_
    rw [sup_lt_iff (by rw [hFdeg]; exact WithBot.bot_lt_coe K)]
    intro a _
    refine lt_of_le_of_lt (degree_mul_le _ _) ?_
    have hC : (C (((FPoly t K).derivative.eval (rNode t a.1))⁻¹)).degree ≤ 0 :=
      degree_C_le
    have hPmon : (∏ b ∈ (Finset.univ : Finset (Fin K)).erase a,
        (X - C (rNode t b.1))).Monic :=
      monic_prod_of_monic _ _ fun b _ => monic_X_sub_C _
    have hPdeg : (∏ b ∈ (Finset.univ : Finset (Fin K)).erase a,
        (X - C (rNode t b.1))).degree = ((K - 1 : ℕ) : WithBot ℕ) := by
      rw [degree_eq_natDegree hPmon.ne_zero,
        natDegree_prod_of_monic _ _ (fun b _ => monic_X_sub_C _)]
      simp [card_erase_of_mem (mem_univ a)]
    rw [hPdeg, hFdeg]
    calc (C (((FPoly t K).derivative.eval (rNode t a.1))⁻¹)).degree +
            ((K - 1 : ℕ) : WithBot ℕ)
        ≤ 0 + ((K - 1 : ℕ) : WithBot ℕ) := add_le_add hC le_rfl
      _ = ((K - 1 : ℕ) : WithBot ℕ) := zero_add _
      _ < (K : WithBot ℕ) := by exact_mod_cast (by omega : K - 1 < K)
  have h1deg : (1 : Polynomial ℂ).degree < (FPoly t K).degree := by
    rw [Polynomial.degree_one, hFdeg]
    exact_mod_cast (by omega : 0 < K)
  have hsub_deg : ((1 : Polynomial ℂ) - RHS).degree < (FPoly t K).degree :=
    lt_of_le_of_lt (degree_sub_le _ _) (max_lt h1deg hRHS_deg)
  have hzero : (1 : Polynomial ℂ) - RHS = 0 := by
    by_contra hne
    have hle := degree_le_of_dvd hdvd hne
    exact not_lt_of_ge hle hsub_deg
  exact sub_eq_zero.mp hzero

private lemma LPoly_X_pow_exact (K : ℕ) (hK : 1 ≤ K) {t : ℂ} (ht : 1 < ‖t‖) (Y : ℂ) (k : ℕ) :
    LPoly t Y K (X ^ k) =
      (∑ a : Fin K, ((FPoly t K).derivative.eval (rNode t a.1))⁻¹ *
        ∑ j ∈ range k, (rNode t a.1) ^ (k - 1 - j) * muVal t j) +
      ∑ a : Fin K,
        ((rNode t a.1) ^ k / (FPoly t K).derivative.eval (rNode t a.1)) *
          (((-1 : ℂ) ^ a.1 / rNode t a.1) * (Y - SVal t (a.1 + 1))) := by
  let w : Fin K → ℂ := fun a => ((FPoly t K).derivative.eval (rNode t a.1))⁻¹
  let G : Fin K → Polynomial ℂ := fun a =>
    ∏ b ∈ (Finset.univ : Finset (Fin K)).erase a, (X - C (rNode t b.1))
  let Q : Fin K → Polynomial ℂ := fun a =>
    ∑ j ∈ range k, C ((rNode t a.1) ^ (k - 1 - j)) * X ^ j
  let Qtot : Polynomial ℂ := ∑ a : Fin K, C (w a) * Q a
  let Rtot : Polynomial ℂ := ∑ a : Fin K, C (w a * (rNode t a.1) ^ k) * G a
  have hFsplit : ∀ a : Fin K, FPoly t K = (X - C (rNode t a.1)) * G a := by
    intro a
    unfold FPoly
    exact (mul_prod_erase Finset.univ
      (fun b : Fin K => X - C (rNode t b.1)) (mem_univ a)).symm
  have hdecomp : Rtot + FPoly t K * Qtot = X ^ k := by
    have h1 := congrArg (· * X ^ k) (FPoly_complex_lagrange_one K hK ht)
    rw [one_mul, sum_mul] at h1
    symm
    calc X ^ k
        = ∑ a : Fin K, C (w a) * G a * X ^ k := h1
      _ = ∑ a : Fin K, C (w a) * G a *
            ((X - C (rNode t a.1)) * Q a +
              C ((rNode t a.1) ^ k)) := by
          refine sum_congr rfl fun a _ => ?_
          rw [X_sub_C_mul_geom_add]
      _ = ∑ a : Fin K, (C (w a * (rNode t a.1) ^ k) * G a +
            FPoly t K * (C (w a) * Q a)) := by
          refine sum_congr rfl fun a _ => ?_
          rw [hFsplit a, map_mul]; ring
      _ = Rtot + FPoly t K * Qtot := by
          rw [sum_add_distrib, ← mul_sum]
  have hFdeg : (FPoly t K).degree = (K : WithBot ℕ) := by
    rw [degree_eq_natDegree (FPoly_monic t K).ne_zero, FPoly_natDegree]
  have hRdeg : Rtot.degree < (FPoly t K).degree := by
    refine lt_of_le_of_lt (degree_sum_le _ _) ?_
    rw [sup_lt_iff (by rw [hFdeg]; exact WithBot.bot_lt_coe K)]
    intro a _
    refine lt_of_le_of_lt (degree_mul_le _ _) ?_
    have hC : (C (w a * (rNode t a.1) ^ k)).degree ≤ 0 := degree_C_le
    have hGmon : (G a).Monic :=
      monic_prod_of_monic _ _ fun b _ => monic_X_sub_C _
    have hGdeg : (G a).degree = ((K - 1 : ℕ) : WithBot ℕ) := by
      rw [degree_eq_natDegree hGmon.ne_zero,
        natDegree_prod_of_monic _ _ (fun b _ => monic_X_sub_C _)]
      simp [card_erase_of_mem (mem_univ a)]
    rw [hGdeg, hFdeg]
    calc (C (w a * (rNode t a.1) ^ k)).degree + ((K - 1 : ℕ) : WithBot ℕ)
        ≤ 0 + ((K - 1 : ℕ) : WithBot ℕ) := add_le_add hC le_rfl
      _ = ((K - 1 : ℕ) : WithBot ℕ) := zero_add _
      _ < (K : WithBot ℕ) := by exact_mod_cast (by omega : K - 1 < K)
  have hdiv : divByMonic (X ^ k) (FPoly t K) = Qtot :=
    (div_modByMonic_unique Qtot Rtot (FPoly_monic t K) ⟨hdecomp, hRdeg⟩).1
  unfold LPoly
  rw [hdiv]
  congr 1
  · dsimp only [Qtot]
    rw [polySum_mu_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [polySum_mu_C_mul]
    congr 1
    dsimp only [Q]
    rw [polySum_mu_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [polySum_mu_C_mul, polySum_mu_X_pow]
  · refine sum_congr rfl fun a _ => by simp

private lemma circle_t_pow_K_le (K : ℕ) (hK : 1 ≤ K) {t : ℂ} (ht : ‖t‖ = 1 + 1 / (K : ℝ)) :
    ‖t‖ ^ K ≤ Real.exp 1 := by
  have hKpos : (0 : ℝ) < (K : ℝ) := by positivity
  have htpos : 0 < ‖t‖ := by rw [ht]; positivity
  have hlog : Real.log ‖t‖ ≤ 1 / (K : ℝ) := by
    rw [ht]
    linarith [Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + 1 / (K : ℝ))]
  have hKlog : (K : ℝ) * Real.log ‖t‖ ≤ 1 := by
    calc (K : ℝ) * Real.log ‖t‖ ≤ (K : ℝ) * (1 / (K : ℝ)) :=
          mul_le_mul_of_nonneg_left hlog (le_of_lt hKpos)
      _ = 1 := by field_simp
  rw [← Real.rpow_natCast, Real.rpow_def_of_pos htpos, mul_comm]
  exact Real.exp_le_exp.mpr hKlog

private lemma norm_LPoly_X_pow_circle_le (K : ℕ) (hK : 1 ≤ K) {t : ℂ}
    (ht : ‖t‖ = 1 + 1 / (K : ℝ)) (Y : ℂ) {k : ℕ} (hk : k ≤ 2 * K) :
    ‖LPoly t Y K (X ^ k)‖ ≤
      (‖Y‖ + 10) * (K : ℝ) ^ 4 * (K : ℝ) ^ K * Real.exp (4 * (K : ℝ) + 2) := by
  have hKpos : (0 : ℝ) < (K : ℝ) := by positivity
  have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have ht1 : 1 < ‖t‖ := by rw [ht]; linarith [one_div_pos.mpr hKpos]
  have htK : ‖t‖ ^ K ≤ Real.exp 1 := circle_t_pow_K_le K hK ht
  have ht2K : ‖t‖ ^ (2 * K) ≤ Real.exp 2 := by
    calc ‖t‖ ^ (2 * K) = (‖t‖ ^ K) ^ 2 := by rw [mul_comm, pow_mul]
      _ ≤ (Real.exp 1) ^ 2 := pow_le_pow_left₀ (by positivity) htK 2
      _ = Real.exp 2 := by rw [sq, ← Real.exp_add]; norm_num
  have hr_bounds : ∀ a : Fin K, 1 ≤ ‖rNode t a.1‖ ∧ ‖rNode t a.1‖ ≤ Real.exp 2 := by
    intro a
    rw [rNode, norm_pow]
    refine ⟨one_le_pow₀ (le_of_lt ht1), ?_⟩
    exact le_trans (pow_le_pow_right₀ (le_of_lt ht1) (by omega : 2 * (a.1 + 1) ≤ 2 * K)) ht2K
  have hsep : ∀ a b : Fin K, a ≠ b → 1 / (K : ℝ) ≤ ‖rNode t a.1 - rNode t b.1‖ := by
    intro a b hab
    have haux : ∀ u v : ℕ, u < v → 1 / (K : ℝ) ≤ ‖rNode t v - rNode t u‖ := by
      intro u v huv
      have hge1 : 1 ≤ ‖t‖ ^ (2 * (u + 1)) := one_le_pow₀ (le_of_lt ht1)
      have hge2 : ‖t‖ ≤ ‖t‖ ^ (2 * (v - u)) := by
        calc ‖t‖ = ‖t‖ ^ 1 := (pow_one _).symm
          _ ≤ ‖t‖ ^ (2 * (v - u)) := pow_le_pow_right₀ (le_of_lt ht1) (by omega)
      have hdiff : 1 / (K : ℝ) ≤ ‖rNode t v‖ - ‖rNode t u‖ := by
        rw [rNode, rNode, norm_pow, norm_pow]
        have hexp : 2 * (v + 1) = 2 * (u + 1) + 2 * (v - u) := by omega
        have hfac : ‖t‖ ^ (2 * (v + 1)) - ‖t‖ ^ (2 * (u + 1)) =
            ‖t‖ ^ (2 * (u + 1)) * (‖t‖ ^ (2 * (v - u)) - 1) := by
          rw [hexp, pow_add]; ring
        rw [hfac]
        have hstep : 1 / (K : ℝ) = 1 * (‖t‖ - 1) := by rw [ht]; ring
        rw [hstep]
        exact mul_le_mul hge1 (by linarith) (by linarith) (by positivity)
      exact le_trans hdiff (norm_sub_norm_le _ _)
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with hlt | hgt
    · rw [norm_sub_rev]; exact haux a.1 b.1 hlt
    · exact haux b.1 a.1 hgt
  have hder_inv : ∀ a : Fin K,
      ‖((FPoly t K).derivative.eval (rNode t a.1))⁻¹‖ ≤ (K : ℝ) ^ K := by
    intro a
    have hprod_ge : (1 / (K : ℝ)) ^ (K - 1) ≤ ‖(FPoly t K).derivative.eval (rNode t a.1)‖ := by
      rw [FPoly_derivative_eval_rNode, norm_prod]
      have hcard : ((Finset.univ : Finset (Fin K)).erase a).card = K - 1 := by
        simp [card_erase_of_mem (mem_univ a)]
      rw [← hcard, ← prod_const]
      refine prod_le_prod (fun _ _ => by positivity) fun b hb => ?_
      exact hsep a b (Ne.symm (mem_erase.mp hb).1)
    rw [norm_inv]
    have hinv_le : ‖(FPoly t K).derivative.eval (rNode t a.1)‖⁻¹ ≤ ((1 / (K : ℝ)) ^ (K - 1))⁻¹ :=
      inv_anti₀ (by positivity) hprod_ge
    calc ‖(FPoly t K).derivative.eval (rNode t a.1)‖⁻¹
        ≤ ((1 / (K : ℝ)) ^ (K - 1))⁻¹ := hinv_le
      _ = (K : ℝ) ^ (K - 1) := by rw [one_div, inv_pow, inv_inv]
      _ ≤ (K : ℝ) ^ K := pow_le_pow_right₀ hK1 (Nat.sub_le K 1)
  have hmu_bound : ∀ j : ℕ, j ≤ 2 * K → ‖muVal t j‖ ≤ 2 * Real.exp 2 * (K : ℝ) ^ 2 := by
    intro j hj
    unfold muVal
    split_ifs with hj0
    · simp; positivity
    · have hden : 1 / (K : ℝ) ≤ ‖(1 : ℂ) + t ^ (2 * j)‖ := by
        have h1 : ‖t‖ ^ (2 * j) - 1 ≤ ‖t ^ (2 * j) - (-1 : ℂ)‖ := by
          simpa [norm_pow, norm_neg] using norm_sub_norm_le (t ^ (2 * j)) (-1 : ℂ)
        have h2 : ‖t ^ (2 * j) - (-1 : ℂ)‖ = ‖(1 : ℂ) + t ^ (2 * j)‖ := by
          congr 1; ring
        have h3 : ‖t‖ ≤ ‖t‖ ^ (2 * j) := by
          calc ‖t‖ = ‖t‖ ^ 1 := (pow_one _).symm
            _ ≤ ‖t‖ ^ (2 * j) := pow_le_pow_right₀ (le_of_lt ht1) (by omega)
        have h4 : 1 / (K : ℝ) = ‖t‖ - 1 := by rw [ht]; ring
        linarith
      rw [norm_div, norm_mul, Complex.norm_natCast, norm_pow]
      have hnum : (j : ℝ) * ‖t‖ ^ j ≤ 2 * (K : ℝ) * Real.exp 2 := by
        have hjr : (j : ℝ) ≤ 2 * (K : ℝ) := by exact_mod_cast hj
        have htj : ‖t‖ ^ j ≤ Real.exp 2 :=
          le_trans (pow_le_pow_right₀ (le_of_lt ht1) hj) ht2K
        exact mul_le_mul hjr htj (by positivity) (by positivity)
      calc (j : ℝ) * ‖t‖ ^ j / ‖(1 : ℂ) + t ^ (2 * j)‖
          ≤ (2 * (K : ℝ) * Real.exp 2) / (1 / (K : ℝ)) :=
            div_le_div₀ (by positivity) hnum (by positivity) hden
        _ = 2 * Real.exp 2 * (K : ℝ) ^ 2 := by field_simp
  have hS_bound : ∀ a : Fin K, ‖SVal t (a.1 + 1)‖ ≤ Real.exp 2 * (K : ℝ) ^ 3 := by
    intro a
    unfold SVal
    calc ‖∑ j ∈ range (a.1 + 1),
            (-1 : ℂ) ^ j * t ^ (2 * j + 1) / (t ^ (2 * j + 1) - 1) ^ 2‖
        ≤ ∑ j ∈ range (a.1 + 1),
            ‖(-1 : ℂ) ^ j * t ^ (2 * j + 1) / (t ^ (2 * j + 1) - 1) ^ 2‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _j ∈ range (a.1 + 1), Real.exp 2 * (K : ℝ) ^ 2 := by
          refine sum_le_sum fun j hj => ?_
          have hj' : j < a.1 + 1 := mem_range.mp hj
          have h2j : 2 * j + 1 ≤ 2 * K := by omega
          have hden1 : 1 / (K : ℝ) ≤ ‖t ^ (2 * j + 1) - 1‖ := by
            have h1 : ‖t‖ ^ (2 * j + 1) - 1 ≤ ‖t ^ (2 * j + 1) - 1‖ := by
              simpa [norm_pow] using norm_sub_norm_le (t ^ (2 * j + 1)) (1 : ℂ)
            have h2 : ‖t‖ ≤ ‖t‖ ^ (2 * j + 1) := by
              calc ‖t‖ = ‖t‖ ^ 1 := (pow_one _).symm
                _ ≤ ‖t‖ ^ (2 * j + 1) := pow_le_pow_right₀ (le_of_lt ht1) (by omega)
            have h3 : 1 / (K : ℝ) = ‖t‖ - 1 := by rw [ht]; ring
            linarith
          have hden2 : (1 / (K : ℝ)) ^ 2 ≤ ‖(t ^ (2 * j + 1) - 1) ^ 2‖ := by
            rw [norm_pow]
            exact pow_le_pow_left₀ (by positivity) hden1 2
          rw [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow]
          have hnum : ‖t‖ ^ (2 * j + 1) ≤ Real.exp 2 :=
            le_trans (pow_le_pow_right₀ (le_of_lt ht1) h2j) ht2K
          calc ‖t‖ ^ (2 * j + 1) / ‖(t ^ (2 * j + 1) - 1) ^ 2‖
              ≤ Real.exp 2 / (1 / (K : ℝ)) ^ 2 :=
                div_le_div₀ (by positivity) hnum (by positivity) hden2
            _ = Real.exp 2 * (K : ℝ) ^ 2 := by field_simp
      _ = ((a.1 + 1 : ℕ) : ℝ) * (Real.exp 2 * (K : ℝ) ^ 2) := by
          rw [sum_const, card_range, nsmul_eq_mul]
      _ ≤ (K : ℝ) * (Real.exp 2 * (K : ℝ) ^ 2) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact_mod_cast (by omega : a.1 + 1 ≤ K)
      _ = Real.exp 2 * (K : ℝ) ^ 3 := by ring
  have hr_pow : ∀ (a : Fin K) (m : ℕ), m ≤ 2 * K → ‖rNode t a.1‖ ^ m ≤ Real.exp (4 * (K : ℝ)) := by
    intro a m hm
    calc ‖rNode t a.1‖ ^ m ≤ (Real.exp 2) ^ m := pow_le_pow_left₀ (norm_nonneg _) (hr_bounds a).2 m
      _ = Real.exp (2 * (m : ℝ)) := by rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ Real.exp (4 * (K : ℝ)) := by
          apply Real.exp_le_exp.mpr
          have hmr : (m : ℝ) ≤ 2 * (K : ℝ) := by exact_mod_cast hm
          linarith
  rw [LPoly_X_pow_exact K hK ht1 Y k]
  refine le_trans (norm_add_le _ _) ?_
  have hpart1 : ‖∑ a : Fin K, ((FPoly t K).derivative.eval (rNode t a.1))⁻¹ *
        ∑ j ∈ range k, (rNode t a.1) ^ (k - 1 - j) * muVal t j‖ ≤
      4 * (K : ℝ) ^ 4 * (K : ℝ) ^ K * Real.exp (4 * (K : ℝ) + 2) := by
    calc ‖∑ a : Fin K, ((FPoly t K).derivative.eval (rNode t a.1))⁻¹ *
            ∑ j ∈ range k, (rNode t a.1) ^ (k - 1 - j) * muVal t j‖
        ≤ ∑ a : Fin K, ‖((FPoly t K).derivative.eval (rNode t a.1))⁻¹ *
            ∑ j ∈ range k, (rNode t a.1) ^ (k - 1 - j) * muVal t j‖ := norm_sum_le _ _
      _ ≤ ∑ _a : Fin K, (K : ℝ) ^ K * (2 * (K : ℝ) * (Real.exp (4 * (K : ℝ)) *
            (2 * Real.exp 2 * (K : ℝ) ^ 2))) := by
          refine sum_le_sum fun a _ => ?_
          rw [norm_mul]
          refine mul_le_mul (hder_inv a) ?_ (norm_nonneg _) (by positivity)
          calc ‖∑ j ∈ range k, (rNode t a.1) ^ (k - 1 - j) * muVal t j‖
              ≤ ∑ j ∈ range k, ‖(rNode t a.1) ^ (k - 1 - j) * muVal t j‖ := norm_sum_le _ _
            _ ≤ ∑ _j ∈ range k, Real.exp (4 * (K : ℝ)) * (2 * Real.exp 2 * (K : ℝ) ^ 2) := by
                refine sum_le_sum fun j hj => ?_
                have hj' : j < k := mem_range.mp hj
                rw [norm_mul, norm_pow]
                exact mul_le_mul (hr_pow a (k - 1 - j) (by omega))
                  (hmu_bound j (by omega)) (norm_nonneg _) (by positivity)
            _ = (k : ℝ) * (Real.exp (4 * (K : ℝ)) * (2 * Real.exp 2 * (K : ℝ) ^ 2)) := by
                rw [sum_const, card_range, nsmul_eq_mul]
            _ ≤ 2 * (K : ℝ) * (Real.exp (4 * (K : ℝ)) * (2 * Real.exp 2 * (K : ℝ) ^ 2)) := by
                refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                exact_mod_cast hk
      _ = (K : ℝ) * ((K : ℝ) ^ K * (2 * (K : ℝ) * (Real.exp (4 * (K : ℝ)) *
            (2 * Real.exp 2 * (K : ℝ) ^ 2)))) := by
          rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = 4 * (K : ℝ) ^ 4 * (K : ℝ) ^ K * Real.exp (4 * (K : ℝ) + 2) := by
          rw [Real.exp_add]; ring
  have hpart2 : ‖∑ a : Fin K,
        ((rNode t a.1) ^ k / (FPoly t K).derivative.eval (rNode t a.1)) *
          (((-1 : ℂ) ^ a.1 / rNode t a.1) * (Y - SVal t (a.1 + 1)))‖ ≤
      (‖Y‖ + 1) * (K : ℝ) ^ 4 * (K : ℝ) ^ K * Real.exp (4 * (K : ℝ) + 2) := by
    have hexp2 : (1 : ℝ) ≤ Real.exp 2 := by
      have := Real.add_one_le_exp (2 : ℝ); linarith
    calc ‖∑ a : Fin K,
            ((rNode t a.1) ^ k / (FPoly t K).derivative.eval (rNode t a.1)) *
              (((-1 : ℂ) ^ a.1 / rNode t a.1) * (Y - SVal t (a.1 + 1)))‖
        ≤ ∑ a : Fin K,
            ‖((rNode t a.1) ^ k / (FPoly t K).derivative.eval (rNode t a.1)) *
              (((-1 : ℂ) ^ a.1 / rNode t a.1) * (Y - SVal t (a.1 + 1)))‖ := norm_sum_le _ _
      _ ≤ ∑ _a : Fin K, (Real.exp (4 * (K : ℝ)) * (K : ℝ) ^ K) *
            (1 * (‖Y‖ + Real.exp 2 * (K : ℝ) ^ 3)) := by
          refine sum_le_sum fun a _ => ?_
          rw [norm_mul, norm_mul, div_eq_mul_inv, norm_mul, norm_pow]
          refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
          · exact mul_le_mul (hr_pow a k hk) (hder_inv a) (norm_nonneg _) (by positivity)
          · refine mul_le_mul ?_ ?_ (norm_nonneg _) (by positivity)
            · rw [norm_div, norm_pow, norm_neg, norm_one, one_pow]
              exact div_le_one_of_le₀ (hr_bounds a).1 (norm_nonneg _)
            · exact le_trans (norm_sub_le _ _) (add_le_add_right (hS_bound a) _)
      _ = (K : ℝ) * ((Real.exp (4 * (K : ℝ)) * (K : ℝ) ^ K) *
            (‖Y‖ + Real.exp 2 * (K : ℝ) ^ 3)) := by
          rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, one_mul]
      _ ≤ (K : ℝ) * ((Real.exp (4 * (K : ℝ)) * (K : ℝ) ^ K) *
            ((‖Y‖ + 1) * Real.exp 2 * (K : ℝ) ^ 3)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hK3 : (1 : ℝ) ≤ (K : ℝ) ^ 3 := one_le_pow₀ hK1
          have hY1 : ‖Y‖ ≤ ‖Y‖ * (Real.exp 2 * (K : ℝ) ^ 3) :=
            le_mul_of_one_le_right (norm_nonneg _) (by nlinarith)
          nlinarith
      _ = (‖Y‖ + 1) * (K : ℝ) ^ 4 * (K : ℝ) ^ K * Real.exp (4 * (K : ℝ) + 2) := by
          rw [Real.exp_add]; ring
  have hpos_fac : 0 ≤ (K : ℝ) ^ 4 * (K : ℝ) ^ K * Real.exp (4 * (K : ℝ) + 2) := by positivity
  nlinarith

private lemma norm_DeltaVal_circle_le (Y : ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ K : ℕ, 1 ≤ K → ∀ t : ℂ, ‖t‖ = 1 + 1 / (K : ℝ) →
      ‖DeltaVal t Y K‖ ≤
        Real.exp (C * (K : ℝ) ^ 2 * (Real.log (2 * (K : ℝ)) + 1)) := by
  refine ⟨14 + Real.log (‖Y‖ + 10), by
    have hlog : 0 ≤ Real.log (‖Y‖ + 10) := Real.log_nonneg (by linarith [norm_nonneg Y])
    linarith, fun K hK t ht => ?_⟩
  have hKpos : (0 : ℝ) < (K : ℝ) := by positivity
  have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hlog2K : 0 ≤ Real.log (2 * (K : ℝ)) := Real.log_nonneg (by linarith)
  have hlogK_le : Real.log (K : ℝ) ≤ Real.log (2 * (K : ℝ)) :=
    Real.log_le_log hKpos (by linarith)
  have hlogK_nn : 0 ≤ Real.log (K : ℝ) := Real.log_nonneg hK1
  have htK : ‖t‖ ^ K ≤ Real.exp 1 := circle_t_pow_K_le K hK ht
  have hpref : ‖(-1 : ℂ) ^ (K * K) * t ^ (K * K * (K + 1))‖ ≤ Real.exp (2 * (K : ℝ) ^ 2) := by
    rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow]
    calc ‖t‖ ^ (K * K * (K + 1))
        = (‖t‖ ^ K) ^ (K * (K + 1)) := by rw [← pow_mul]; congr 1; ring
      _ ≤ (Real.exp 1) ^ (K * (K + 1)) := pow_le_pow_left₀ (by positivity) htK _
      _ = Real.exp (((K * (K + 1) : ℕ) : ℝ)) := by rw [← Real.exp_nat_mul]; simp
      _ ≤ Real.exp (2 * (K : ℝ) ^ 2) := by
          apply Real.exp_le_exp.mpr
          push_cast; nlinarith
  set B : ℝ := (‖Y‖ + 10) * (K : ℝ) ^ 4 * (K : ℝ) ^ K * Real.exp (4 * (K : ℝ) + 2)
  have hBpos : 0 < B := by positivity
  have hdet : ‖Matrix.det (Matrix.of fun i j : Fin K =>
        LPoly t Y K (X ^ (i.1 + j.1)))‖ ≤ (K : ℝ) ^ K * B ^ K := by
    rw [Matrix.det_apply]
    calc ‖∑ σ : Equiv.Perm (Fin K),
            Equiv.Perm.sign σ • ∏ i : Fin K, LPoly t Y K (X ^ ((σ i).1 + i.1))‖
        ≤ ∑ σ : Equiv.Perm (Fin K),
            ‖Equiv.Perm.sign σ • ∏ i : Fin K, LPoly t Y K (X ^ ((σ i).1 + i.1))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _σ : Equiv.Perm (Fin K), B ^ K := by
          refine sum_le_sum fun σ _ => ?_
          rw [Units.smul_def, zsmul_eq_mul, norm_mul]
          have hsign : ‖((Equiv.Perm.sign σ : ℤ) : ℂ)‖ = 1 := by
            rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
          rw [hsign, one_mul, norm_prod]
          calc ∏ i : Fin K, ‖LPoly t Y K (X ^ ((σ i).1 + i.1))‖
              ≤ ∏ _i : Fin K, B :=
                prod_le_prod (fun _ _ => norm_nonneg _) fun i _ =>
                  norm_LPoly_X_pow_circle_le K hK ht Y (by have := (σ i).2; have := i.2; omega)
            _ = B ^ K := by rw [prod_const, card_univ, Fintype.card_fin]
      _ = ((K.factorial : ℕ) : ℝ) * B ^ K := by
          rw [sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ (K : ℝ) ^ K * B ^ K := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact_mod_cast factorial_le_pow_self K
  have hKB_exp : (K : ℝ) ^ K * B ^ K =
      Real.exp ((K : ℝ) * Real.log (‖Y‖ + 10) +
        ((K : ℝ) ^ 2 + 5 * (K : ℝ)) * Real.log (K : ℝ) + 4 * (K : ℝ) ^ 2 + 2 * (K : ℝ)) := by
    have h1 : (K : ℝ) ^ K * B ^ K =
        (‖Y‖ + 10) ^ K * (K : ℝ) ^ (K * K + 5 * K) * Real.exp (4 * (K : ℝ) ^ 2 + 2 * (K : ℝ)) := by
      dsimp only [B]
      rw [mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← Real.exp_nat_mul]
      have hpowK : (K : ℝ) ^ K * ((K : ℝ) ^ (4 * K) * (K : ℝ) ^ (K * K)) =
          (K : ℝ) ^ (K * K + 5 * K) := by
        rw [← pow_add, ← pow_add]; congr 1; ring
      have hexpK : (K : ℝ) * (4 * (K : ℝ) + 2) = 4 * (K : ℝ) ^ 2 + 2 * (K : ℝ) := by ring
      rw [hexpK, ← hpowK]
      ring
    rw [h1]
    have hYpos : 0 < ‖Y‖ + 10 := by linarith [norm_nonneg Y]
    rw [← Real.rpow_natCast (‖Y‖ + 10), Real.rpow_def_of_pos hYpos,
      ← Real.rpow_natCast (K : ℝ), Real.rpow_def_of_pos hKpos,
      ← Real.exp_add, ← Real.exp_add]
    congr 1; push_cast; ring
  unfold DeltaVal
  rw [norm_mul]
  calc ‖(-1 : ℂ) ^ (K * K) * t ^ (K * K * (K + 1))‖ *
        ‖Matrix.det (Matrix.of fun i j : Fin K => LPoly t Y K (X ^ (i.1 + j.1)))‖
      ≤ Real.exp (2 * (K : ℝ) ^ 2) * ((K : ℝ) ^ K * B ^ K) :=
        mul_le_mul hpref hdet (norm_nonneg _) (by positivity)
    _ = Real.exp (2 * (K : ℝ) ^ 2 + (K : ℝ) * Real.log (‖Y‖ + 10) +
          ((K : ℝ) ^ 2 + 5 * (K : ℝ)) * Real.log (K : ℝ) + 4 * (K : ℝ) ^ 2 + 2 * (K : ℝ)) := by
        rw [hKB_exp, ← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp ((14 + Real.log (‖Y‖ + 10)) * (K : ℝ) ^ 2 * (Real.log (2 * (K : ℝ)) + 1)) := by
        apply Real.exp_le_exp.mpr
        have hKleK2 : (K : ℝ) ≤ (K : ℝ) ^ 2 := by nlinarith
        have hYlog : 0 ≤ Real.log (‖Y‖ + 10) := Real.log_nonneg (by linarith [norm_nonneg Y])
        have h1 : (K : ℝ) * Real.log (‖Y‖ + 10) ≤
            Real.log (‖Y‖ + 10) * (K : ℝ) ^ 2 * (Real.log (2 * (K : ℝ)) + 1) := by
          have ha : (K : ℝ) * Real.log (‖Y‖ + 10) ≤ Real.log (‖Y‖ + 10) * (K : ℝ) ^ 2 := by
            nlinarith
          exact le_trans ha (le_mul_of_one_le_right (by positivity) (by linarith))
        have h2 : ((K : ℝ) ^ 2 + 5 * (K : ℝ)) * Real.log (K : ℝ) ≤
            6 * (K : ℝ) ^ 2 * (Real.log (2 * (K : ℝ)) + 1) := by
          have ha : (K : ℝ) ^ 2 + 5 * (K : ℝ) ≤ 6 * (K : ℝ) ^ 2 := by nlinarith
          have hb : Real.log (K : ℝ) ≤ Real.log (2 * (K : ℝ)) + 1 := by linarith
          exact mul_le_mul ha hb hlogK_nn (by positivity)
        have h3 : 6 * (K : ℝ) ^ 2 + 2 * (K : ℝ) ≤
            8 * (K : ℝ) ^ 2 * (Real.log (2 * (K : ℝ)) + 1) := by nlinarith
        linarith

private lemma norm_evalBivar_PK_circle_le (Y : ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ K : ℕ, 1 ≤ K → ∀ t : ℂ, ‖t‖ = 1 + 1 / (K : ℝ) →
      ‖evalBivar (PK K) t Y‖ ≤
        Real.exp (C * (K : ℝ) ^ 2 * sqrt (K : ℝ) * (Real.log (2 * (K : ℝ)) + 1) ^ 2) := by
  rcases norm_eval_rawCK_circle_le with ⟨C1, hC1, hraw⟩
  rcases norm_DeltaVal_circle_le Y with ⟨C2, hC2, hdel⟩
  refine ⟨C1 + C2, by positivity, fun K hK t ht => ?_⟩
  have hKpos : (0 : ℝ) < (K : ℝ) := by positivity
  have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have ht1 : 1 < ‖t‖ := by rw [ht]; linarith [one_div_pos.mpr hKpos]
  have hlog2K : 0 ≤ Real.log (2 * (K : ℝ)) := Real.log_nonneg (by linarith)
  have hsqrt : 1 ≤ sqrt (K : ℝ) := by rw [Real.one_le_sqrt]; exact hK1
  have hspec := congrArg norm (evalBivar_PK_of_one_lt_norm K ht1 Y)
  rw [norm_mul, norm_pow, norm_mul] at hspec
  have htc : 1 ≤ ‖t‖ ^ cK K := one_le_pow₀ (le_of_lt ht1)
  calc ‖evalBivar (PK K) t Y‖
      ≤ ‖t‖ ^ cK K * ‖evalBivar (PK K) t Y‖ := le_mul_of_one_le_left (norm_nonneg _) htc
    _ = ‖(rawCK K).eval₂ (Int.castRingHom ℂ) t‖ * ‖DeltaVal t Y K‖ := hspec
    _ ≤ Real.exp (C1 * (K : ℝ) ^ 2 * sqrt (K : ℝ) * (Real.log (2 * (K : ℝ)) + 1) ^ 2) *
          Real.exp (C2 * (K : ℝ) ^ 2 * (Real.log (2 * (K : ℝ)) + 1)) :=
        mul_le_mul (hraw K hK t ht) (hdel K hK t ht) (norm_nonneg _) (by positivity)
    _ = Real.exp (C1 * (K : ℝ) ^ 2 * sqrt (K : ℝ) * (Real.log (2 * (K : ℝ)) + 1) ^ 2 +
          C2 * (K : ℝ) ^ 2 * (Real.log (2 * (K : ℝ)) + 1)) := (Real.exp_add _ _).symm
    _ ≤ Real.exp ((C1 + C2) * (K : ℝ) ^ 2 * sqrt (K : ℝ) *
          (Real.log (2 * (K : ℝ)) + 1) ^ 2) := by
        apply Real.exp_le_exp.mpr
        have hstep : C2 * (K : ℝ) ^ 2 * (Real.log (2 * (K : ℝ)) + 1) ≤
            C2 * (K : ℝ) ^ 2 * sqrt (K : ℝ) * (Real.log (2 * (K : ℝ)) + 1) ^ 2 := by
          have h1 : (1 : ℝ) ≤ sqrt (K : ℝ) * (Real.log (2 * (K : ℝ)) + 1) := by nlinarith
          have hnn : 0 ≤ C2 * (K : ℝ) ^ 2 * (Real.log (2 * (K : ℝ)) + 1) := by positivity
          nlinarith
        linarith

/-- Discrete Cauchy/roots-of-unity coefficient bound on a circle `‖t‖ = s > 1`. -/
private lemma poly_coeff_norm_le_of_circle_bound (f : Polynomial ℂ) {s M : ℝ}
    (hs : 1 < s) (hM : 0 ≤ M) (hbound : ∀ z : ℂ, ‖z‖ = s → ‖f.eval z‖ ≤ M) :
    ∀ j : ℕ, ‖f.coeff j‖ ≤ M := by
  let N : ℕ := f.natDegree + 1
  have hNpos : 0 < N := Nat.succ_pos _
  have hNposR : (0 : ℝ) < (N : ℝ) := by positivity
  have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  let ζ : ℂ := Complex.exp (((2 * Real.pi / (N : ℝ) : ℝ) : ℂ) * Complex.I)
  have hζ_norm : ‖ζ‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hζ_pow : ∀ m : ℕ, ζ ^ m = Complex.exp (((2 * Real.pi * (m : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I) := by
    intro m
    dsimp only [ζ]
    rw [← Complex.exp_nat_mul]
    congr 1; push_cast; ring
  have hζ_N : ζ ^ N = 1 := by
    rw [hζ_pow N]
    have hdiv : 2 * Real.pi * (N : ℝ) / (N : ℝ) = 2 * Real.pi := by field_simp
    rw [hdiv]
    simp [Complex.exp_two_pi_mul_I]
  have hζ_ne : ∀ m : ℕ, 1 ≤ m → m < N → ζ ^ m ≠ 1 := by
    intro m hm1 hmN hEq
    rw [hζ_pow m, Complex.exp_eq_one_iff] at hEq
    rcases hEq with ⟨k, hk⟩
    have him := congrArg Complex.im hk
    simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_mul, sub_zero,
      Complex.intCast_re, Complex.intCast_im, Complex.re_ofNat, Complex.im_ofNat] at him
    have hpi : 0 < 2 * Real.pi := by positivity [Real.pi_pos]
    have hk_eq : (m : ℝ) / (N : ℝ) = (k : ℝ) := by
      have h1 : 2 * Real.pi * ((m : ℝ) / (N : ℝ)) = 2 * Real.pi * (k : ℝ) := by
        calc 2 * Real.pi * ((m : ℝ) / (N : ℝ)) = 2 * Real.pi * (m : ℝ) / (N : ℝ) := by ring
          _ = (k : ℝ) * (2 * Real.pi) := him
          _ = 2 * Real.pi * (k : ℝ) := by ring
      exact mul_left_cancel₀ (ne_of_gt hpi) h1
    have hgt : (0 : ℝ) < (k : ℝ) := by rw [← hk_eq]; positivity
    have hlt : (k : ℝ) < 1 := by
      rw [← hk_eq, div_lt_one hNposR]
      exact_mod_cast hmN
    have hk1 : (1 : ℤ) ≤ k := by
      have : (0 : ℤ) < k := by exact_mod_cast hgt
      omega
    have hk0 : k < 1 := by exact_mod_cast hlt
    omega
  have horth : ∀ i j : ℕ, i < N → j < N →
      (∑ r ∈ range N, (ζ ^ (N - j + i)) ^ r) = if i = j then (N : ℂ) else 0 := by
    intro i j hi hj
    split_ifs with hij
    · subst hij
      have hexp : N - i + i = N := Nat.sub_add_cancel (le_of_lt hi)
      rw [hexp, hζ_N]
      simp
    · have hw_ne : ζ ^ (N - j + i) ≠ 1 := by
        rcases lt_or_gt_of_ne hij with hlt | hgt
        · exact hζ_ne (N - j + i) (by omega) (by omega)
        · have hexp : N - j + i = N + (i - j) := by omega
          rw [hexp, pow_add, hζ_N, one_mul]
          exact hζ_ne (i - j) (by omega) (by omega)
      have hwN : (ζ ^ (N - j + i)) ^ N = 1 := by
        rw [← pow_mul, mul_comm, pow_mul, hζ_N, one_pow]
      have hgeom := geom_sum_mul (ζ ^ (N - j + i)) N
      rw [hwN, sub_self] at hgeom
      exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hw_ne)
  intro j
  by_cases hj : j < N
  · have hsum_id : ∑ r ∈ range N, f.eval ((s : ℂ) * ζ ^ r) * (ζ ^ (N - j)) ^ r =
        (N : ℂ) * (f.coeff j * (s : ℂ) ^ j) := by
      have heval_eq : ∀ r : ℕ, f.eval ((s : ℂ) * ζ ^ r) =
          ∑ i ∈ range N, f.coeff i * (s : ℂ) ^ i * (ζ ^ i) ^ r := by
        intro r
        rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_self f.natDegree)]
        refine sum_congr rfl fun i _ => ?_
        rw [mul_pow, ← pow_mul, mul_comm r i, pow_mul, mul_assoc]
      calc ∑ r ∈ range N, f.eval ((s : ℂ) * ζ ^ r) * (ζ ^ (N - j)) ^ r
          = ∑ r ∈ range N, (∑ i ∈ range N,
              f.coeff i * (s : ℂ) ^ i * (ζ ^ i) ^ r) * (ζ ^ (N - j)) ^ r := by
            refine sum_congr rfl fun r _ => by rw [heval_eq r]
        _ = ∑ r ∈ range N, ∑ i ∈ range N,
              f.coeff i * (s : ℂ) ^ i * (ζ ^ (N - j + i)) ^ r := by
            refine sum_congr rfl fun r _ => ?_
            rw [sum_mul]
            refine sum_congr rfl fun i _ => ?_
            rw [mul_assoc, ← mul_pow, ← pow_add, add_comm i (N - j)]
        _ = ∑ i ∈ range N, ∑ r ∈ range N,
              f.coeff i * (s : ℂ) ^ i * (ζ ^ (N - j + i)) ^ r := sum_comm
        _ = ∑ i ∈ range N, f.coeff i * (s : ℂ) ^ i *
              ∑ r ∈ range N, (ζ ^ (N - j + i)) ^ r := by
            refine sum_congr rfl fun i _ => (mul_sum _ _ _).symm
        _ = ∑ i ∈ range N, f.coeff i * (s : ℂ) ^ i *
              (if i = j then (N : ℂ) else 0) := by
            refine sum_congr rfl fun i hi => by rw [horth i j (mem_range.mp hi) hj]
        _ = f.coeff j * (s : ℂ) ^ j * (N : ℂ) := by
            rw [sum_eq_single j]
            · simp
            · intro i _ hij; simp [hij]
            · intro hnot; exact absurd (mem_range.mpr hj) hnot
        _ = (N : ℂ) * (f.coeff j * (s : ℂ) ^ j) := by ring
    have hnorm_le : (N : ℝ) * (‖f.coeff j‖ * s ^ j) ≤ (N : ℝ) * M := by
      have h1 : (N : ℝ) * (‖f.coeff j‖ * s ^ j) = ‖(N : ℂ) * (f.coeff j * (s : ℂ) ^ j)‖ := by
        rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow, Complex.norm_real,
          Real.norm_of_nonneg (by linarith)]
      rw [h1, ← hsum_id]
      calc ‖∑ r ∈ range N, f.eval ((s : ℂ) * ζ ^ r) * (ζ ^ (N - j)) ^ r‖
          ≤ ∑ r ∈ range N, ‖f.eval ((s : ℂ) * ζ ^ r) * (ζ ^ (N - j)) ^ r‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _r ∈ range N, M := by
            refine sum_le_sum fun r _ => ?_
            rw [norm_mul, norm_pow, norm_pow, hζ_norm, one_pow, one_pow, mul_one]
            refine hbound ((s : ℂ) * ζ ^ r) ?_
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith),
              norm_pow, hζ_norm, one_pow, mul_one]
        _ = (N : ℝ) * M := by rw [sum_const, card_range, nsmul_eq_mul]
    have hsj : 1 ≤ s ^ j := one_le_pow₀ (le_of_lt hs)
    have hcoeff_sj : ‖f.coeff j‖ * s ^ j ≤ M := le_of_mul_le_mul_left hnorm_le hNposR
    exact le_trans (le_mul_of_one_le_right (norm_nonneg _) hsj) hcoeff_sj
  · have hgt : f.natDegree < j := by omega
    rw [coeff_eq_zero_of_natDegree_lt hgt, norm_zero]
    exact hM

/-- Main conjugate-place growth bound at `t = q0`:
`|P_K(q0, Y)| ≤ exp(C * K^(5/2) * (log (2 K) + 1)^2)`. -/
private lemma abs_evalBivar_PK_q0_le (Y : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ K : ℕ, 1 ≤ K →
      |evalBivar (PK K) q0 Y| ≤
        Real.exp (C * (K : ℝ) ^ 2 * sqrt (K : ℝ) * (Real.log (2 * (K : ℝ)) + 1) ^ 2) := by
  rcases norm_evalBivar_PK_circle_le (Y : ℂ) with ⟨C0, hC0, hcirc⟩
  refine ⟨C0 + 1, by positivity, fun K hK => ?_⟩
  have hKpos : (0 : ℝ) < (K : ℝ) := by positivity
  have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hlog2K : 0 ≤ Real.log (2 * (K : ℝ)) := Real.log_nonneg (by linarith)
  have hsqrt : 1 ≤ sqrt (K : ℝ) := by rw [Real.one_le_sqrt]; exact hK1
  let f : Polynomial ℂ := ∑ m ∈ range (K + 1),
    ((PK K).coeff m).map (Int.castRingHom ℂ) * Polynomial.C ((Y : ℂ) ^ m)
  have hf_eval : ∀ z : ℂ, f.eval z = evalBivar (PK K) z (Y : ℂ) := by
    intro z
    rw [evalBivar_eq_sum (PK K) z (Y : ℂ)]
    dsimp only [f]
    rw [eval_finsetSum]
    have hsub : range ((PK K).natDegree + 1) ⊆ range (K + 1) :=
      range_mono (Nat.succ_le_succ (PK_natDegree_le K))
    rw [← sum_subset hsub]
    · refine sum_congr rfl fun m _ => ?_
      rw [eval_mul, eval_map, eval_C]
    · intro m _ hm
      have hgt : (PK K).natDegree < m := by
        rw [mem_range] at hm; omega
      simp [coeff_eq_zero_of_natDegree_lt hgt]
  set M : ℝ := Real.exp (C0 * (K : ℝ) ^ 2 * sqrt (K : ℝ) * (Real.log (2 * (K : ℝ)) + 1) ^ 2)
  have hMpos : 0 < M := Real.exp_pos _
  have hs1 : (1 : ℝ) < 1 + 1 / (K : ℝ) := by linarith [one_div_pos.mpr hKpos]
  have hcoeff : ∀ j : ℕ, ‖f.coeff j‖ ≤ M :=
    poly_coeff_norm_le_of_circle_bound f hs1 (le_of_lt hMpos)
      fun z hz => by rw [hf_eval z]; exact hcirc K hK z hz
  have hq_norm : ‖evalBivar (PK K) (q0 : ℂ) (Y : ℂ)‖ ≤ 2 * M := by
    rw [← hf_eval (q0 : ℂ), Polynomial.eval_eq_sum_range' (Nat.lt_succ_self f.natDegree)]
    calc ‖∑ j ∈ range (f.natDegree + 1), f.coeff j * (q0 : ℂ) ^ j‖
        ≤ ∑ j ∈ range (f.natDegree + 1), ‖f.coeff j * (q0 : ℂ) ^ j‖ := norm_sum_le _ _
      _ ≤ ∑ j ∈ range (f.natDegree + 1), M * ((1 : ℝ) / 2) ^ j := by
          refine sum_le_sum fun j _ => ?_
          rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (le_of_lt q0_pos)]
          exact mul_le_mul (hcoeff j)
            (pow_le_pow_left₀ (le_of_lt q0_pos) (le_of_lt q0_lt_half) j)
            (pow_nonneg (le_of_lt q0_pos) j) (le_of_lt hMpos)
      _ = M * ∑ j ∈ range (f.natDegree + 1), ((1 : ℝ) / 2) ^ j :=
          (mul_sum _ _ _).symm
      _ ≤ M * 2 := by
          refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hMpos)
          rw [geom_sum_eq (by norm_num : (1 : ℝ) / 2 ≠ 1)]
          have hnn : (0 : ℝ) ≤ ((1 : ℝ) / 2) ^ (f.natDegree + 1) := by positivity
          have hrew : (((1 : ℝ) / 2) ^ (f.natDegree + 1) - 1) / ((1 : ℝ) / 2 - 1) =
              2 - 2 * ((1 : ℝ) / 2) ^ (f.natDegree + 1) := by ring
          rw [hrew]; linarith
      _ = 2 * M := by ring
  have h2le : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hreal : |evalBivar (PK K) q0 Y| = ‖evalBivar (PK K) (q0 : ℂ) (Y : ℂ)‖ := by
    rw [← evalBivar_ofReal, Complex.norm_real, Real.norm_eq_abs]
  rw [hreal]
  calc ‖evalBivar (PK K) (q0 : ℂ) (Y : ℂ)‖ ≤ 2 * M := hq_norm
    _ ≤ Real.exp 1 * M := mul_le_mul_of_nonneg_right h2le (le_of_lt hMpos)
    _ = Real.exp (1 + C0 * (K : ℝ) ^ 2 * sqrt (K : ℝ) *
          (Real.log (2 * (K : ℝ)) + 1) ^ 2) := (Real.exp_add _ _).symm
    _ ≤ Real.exp ((C0 + 1) * (K : ℝ) ^ 2 * sqrt (K : ℝ) *
          (Real.log (2 * (K : ℝ)) + 1) ^ 2) := by
        apply Real.exp_le_exp.mpr
        have h1le : (1 : ℝ) ≤ (K : ℝ) ^ 2 * sqrt (K : ℝ) *
            (Real.log (2 * (K : ℝ)) + 1) ^ 2 := by
          have ha : (1 : ℝ) ≤ (K : ℝ) ^ 2 := one_le_pow₀ hK1
          have hb : (1 : ℝ) ≤ (Real.log (2 * (K : ℝ)) + 1) ^ 2 := by nlinarith
          have hc : (1 : ℝ) ≤ (K : ℝ) ^ 2 * sqrt (K : ℝ) := by nlinarith
          nlinarith
        linarith

/-! ## Section 6: Purely Real Nonvanishing, Quadratic Norm Integrality, and Main Theorem -/

private lemma rawCK_eval_b0_ne_zero (K : ℕ) :
    (rawCK K).eval₂ (Int.castRingHom ℝ) b0 ≠ 0 := by
  unfold rawCK
  change Polynomial.eval₂RingHom (Int.castRingHom ℝ) b0
    (∏ d ∈ Icc 1 (4 * K), Polynomial.cyclotomic d ℤ ^ rawE K d) ≠ 0
  rw [map_prod, prod_ne_zero_iff]
  intro d hd
  rcases mem_Icc.mp hd with ⟨hd1, _⟩
  rw [map_pow]
  refine pow_ne_zero _ ?_
  have hdvd : Polynomial.cyclotomic d ℤ ∣ X ^ d - 1 := by
    rw [← prod_cyclotomic_eq_X_pow_sub_one (by omega : 0 < d) ℤ]
    exact Finset.dvd_prod_of_mem _ (Nat.mem_divisors_self d (by omega))
  rcases hdvd with ⟨g, hg⟩
  have hev := congrArg (Polynomial.eval₂RingHom (Int.castRingHom ℝ) b0) hg
  simp only [map_sub, map_pow, map_one, map_mul, Polynomial.coe_eval₂RingHom, eval₂_X] at hev
  intro hzero
  simp only [Polynomial.coe_eval₂RingHom] at hzero
  rw [hzero, zero_mul] at hev
  have hgt : 1 < b0 ^ d := one_lt_pow₀ b0_gt_one (by omega)
  linarith

private lemma muVal_b0_eq_q0 (n : ℕ) :
    muVal b0 n = (n : ℝ) * q0 ^ n / (1 + q0 ^ (2 * n)) := by
  unfold muVal
  split_ifs with hn
  · subst hn; simp
  · have hb_pos : 0 < b0 ^ n := pow_pos b0_pos n
    have hb2_pos : 0 < b0 ^ (2 * n) := pow_pos b0_pos (2 * n)
    have hq_inv : ∀ m : ℕ, q0 ^ m = (b0 ^ m)⁻¹ := fun m => by rw [q0_eq_b0_inv, inv_pow]
    rw [hq_inv n, hq_inv (2 * n)]
    have hden1 : 1 + b0 ^ (2 * n) ≠ 0 := by positivity
    have hden2 : 1 + (b0 ^ (2 * n))⁻¹ ≠ 0 := by positivity
    have hb2 : b0 ^ (2 * n) = b0 ^ n * b0 ^ n := by rw [← pow_add, two_mul]
    field_simp [hden1, hden2, ne_of_gt hb_pos, ne_of_gt hb2_pos]
    rw [hb2]; ring

private lemma nat_le_two_pow (n : ℕ) : (n : ℝ) ≤ (2 : ℝ) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
    push_cast
    rw [pow_succ']
    linarith

private lemma abs_muVal_b0_le_one (n : ℕ) : |muVal b0 n| ≤ 1 := by
  rw [muVal_b0_eq_q0]
  have hq0 : 0 < q0 := q0_pos
  have hnn : 0 ≤ (n : ℝ) * q0 ^ n / (1 + q0 ^ (2 * n)) := by positivity
  rw [abs_of_nonneg hnn]
  have hden : (1 : ℝ) ≤ 1 + q0 ^ (2 * n) := by
    have : 0 ≤ q0 ^ (2 * n) := by positivity
    linarith
  have hnum : (n : ℝ) * q0 ^ n ≤ 1 := by
    calc (n : ℝ) * q0 ^ n ≤ (2 : ℝ) ^ n * ((1 : ℝ) / 2) ^ n :=
          mul_le_mul (nat_le_two_pow n)
            (pow_le_pow_left₀ (le_of_lt q0_pos) (le_of_lt q0_lt_half) n)
            (by positivity) (by positivity)
      _ = (2 * ((1 : ℝ) / 2)) ^ n := (mul_pow _ _ _).symm
      _ = 1 := by norm_num
  exact div_le_one_of_le₀ (le_trans hnum hden) (by positivity)

private noncomputable def FF (z : ℝ) : ℝ :=
  LReal 1 (C z - X)

private lemma ratDeriv_one_C_sub_X (z x : ℝ) :
    ratDeriv 1 (C z - X) x = 1 / (z - x) ^ 2 := by
  unfold ratDeriv
  simp [derivative_sub, derivative_C, derivative_X]

private lemma LReal_C_sub_X_summable {z : ℝ} (hz : 1 < z) (P : Polynomial ℝ) :
    Summable (fun k : ℕ =>
      (-1 : ℝ) ^ k * q0 ^ (2 * k + 1) *
        ratDeriv P (C z - X) (q0 ^ (2 * k + 1))) := by
  refine LReal_summable_of_denom_bound P (C z - X) (by linarith : 0 < z - 1)
    fun k => ?_
  simp only [eval_sub, eval_C, eval_X]
  have hle : q0 ^ (2 * k + 1) ≤ 1 := pow_le_one₀ (le_of_lt q0_pos) (le_of_lt q0_lt_one)
  rw [abs_of_pos (by linarith)]
  linarith

private lemma LReal_C_sub_X_mul_DPoly_summable (K : ℕ) {z : ℝ} (hz : 1 < z) (P : Polynomial ℝ) :
    Summable (fun k : ℕ =>
      (-1 : ℝ) ^ k * q0 ^ (2 * k + 1) *
        ratDeriv P ((C z - X) * DPoly K) (q0 ^ (2 * k + 1))) := by
  refine LReal_summable_of_denom_bound P ((C z - X) * DPoly K)
    (by linarith : 0 < (z - 1) / 2) fun k => ?_
  simp only [eval_mul, eval_sub, eval_C, eval_X, abs_mul]
  have hx0 : 0 ≤ q0 ^ (2 * k + 1) := pow_nonneg (le_of_lt q0_pos) _
  have hxq : q0 ^ (2 * k + 1) ≤ q0 := by
    simpa only [pow_one] using pow_le_pow_of_le_one (le_of_lt q0_pos) (le_of_lt q0_lt_one) (by omega : 1 ≤ 2 * k + 1)
  have hDge : (1 : ℝ) / 2 ≤ (DPoly K).eval (q0 ^ (2 * k + 1)) := (DPoly_bounds K hx0 hxq).1
  have hle1 : q0 ^ (2 * k + 1) ≤ 1 := le_trans hxq (le_of_lt q0_lt_one)
  rw [abs_of_pos (by linarith), abs_of_pos (by linarith)]
  have h1 : z - 1 ≤ z - q0 ^ (2 * k + 1) := by linarith
  have := mul_le_mul h1 hDge (by norm_num) (by linarith)
  linarith

private lemma LReal_DPoly_summable (K : ℕ) (P : Polynomial ℝ) :
    Summable (fun k : ℕ =>
      (-1 : ℝ) ^ k * q0 ^ (2 * k + 1) * ratDeriv P (DPoly K) (q0 ^ (2 * k + 1))) := by
  refine LReal_summable_of_denom_bound P (DPoly K) (by norm_num : (0 : ℝ) < 1 / 2) fun k => ?_
  have hx0 : 0 ≤ q0 ^ (2 * k + 1) := pow_nonneg (le_of_lt q0_pos) _
  have hxq : q0 ^ (2 * k + 1) ≤ q0 := by
    simpa only [pow_one] using pow_le_pow_of_le_one (le_of_lt q0_pos) (le_of_lt q0_lt_one) (by omega : 1 ≤ 2 * k + 1)
  have hDge : (1 : ℝ) / 2 ≤ (DPoly K).eval (q0 ^ (2 * k + 1)) := (DPoly_bounds K hx0 hxq).1
  rw [abs_of_pos (by linarith)]
  exact hDge

private lemma LReal_DPoly_add (K : ℕ) (P₁ P₂ : Polynomial ℝ) :
    LReal (P₁ + P₂) (DPoly K) = LReal P₁ (DPoly K) + LReal P₂ (DPoly K) := by
  unfold LReal
  have hterm : ∀ k : ℕ, (-1 : ℝ) ^ k * q0 ^ (2 * k + 1) *
      ratDeriv (P₁ + P₂) (DPoly K) (q0 ^ (2 * k + 1)) =
      (-1 : ℝ) ^ k * q0 ^ (2 * k + 1) * ratDeriv P₁ (DPoly K) (q0 ^ (2 * k + 1)) +
      (-1 : ℝ) ^ k * q0 ^ (2 * k + 1) * ratDeriv P₂ (DPoly K) (q0 ^ (2 * k + 1)) := by
    intro k; rw [ratDeriv_add]; ring
  simp_rw [hterm]
  exact (LReal_DPoly_summable K P₁).tsum_add (LReal_DPoly_summable K P₂)

private lemma LReal_DPoly_C_mul (K : ℕ) (c : ℝ) (P : Polynomial ℝ) :
    LReal (C c * P) (DPoly K) = c * LReal P (DPoly K) := by
  unfold LReal
  have hterm : ∀ k : ℕ, (-1 : ℝ) ^ k * q0 ^ (2 * k + 1) *
      ratDeriv (C c * P) (DPoly K) (q0 ^ (2 * k + 1)) =
      c * ((-1 : ℝ) ^ k * q0 ^ (2 * k + 1) * ratDeriv P (DPoly K) (q0 ^ (2 * k + 1))) := by
    intro k; rw [ratDeriv_C_mul]; ring
  simp_rw [hterm, tsum_mul_left]

private lemma LReal_DPoly_sum {ι : Type*} (s : Finset ι) (K : ℕ) (f : ι → Polynomial ℝ) :
    LReal (∑ i ∈ s, f i) (DPoly K) = ∑ i ∈ s, LReal (f i) (DPoly K) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [LReal, ratDeriv_zero]
  | insert i s hi ih =>
    rw [sum_insert hi, LReal_DPoly_add, ih, sum_insert hi]

private lemma FF_eq_tsum_muVal {z : ℝ} (hz : 1 < z) :
    FF z = ∑' n : ℕ, muVal b0 n / z ^ (n + 1) := by
  have hzpos : 0 < z := by linarith
  have hq0 : 0 < q0 := q0_pos
  have hrow : ∀ n : ℕ,
      HasSum (fun k : ℕ => (-1 : ℝ) ^ k * (n : ℝ) * q0 ^ ((2 * k + 1) * n) / z ^ (n + 1))
        (muVal b0 n / z ^ (n + 1)) := by
    intro n
    by_cases hn : n = 0
    · subst hn
      simp [muVal]
    · have hr : ‖-(q0 ^ (2 * n))‖ < 1 := by
        rw [norm_neg, Real.norm_of_nonneg (pow_nonneg (le_of_lt q0_pos) _)]
        exact pow_lt_one₀ (le_of_lt q0_pos) q0_lt_one (by omega)
      have hgeom := (hasSum_geometric_of_norm_lt_one hr).mul_left ((n : ℝ) * q0 ^ n / z ^ (n + 1))
      have hval : (n : ℝ) * q0 ^ n / z ^ (n + 1) * (1 - -(q0 ^ (2 * n)))⁻¹ =
          muVal b0 n / z ^ (n + 1) := by
        rw [muVal_b0_eq_q0, sub_neg_eq_add]; ring
      rw [hval] at hgeom
      refine hgeom.congr_fun fun k => ?_
      have hpow : q0 ^ n * (q0 ^ (2 * n)) ^ k = q0 ^ ((2 * k + 1) * n) := by
        rw [← pow_mul, ← pow_add]; congr 1; ring
      rw [neg_eq_neg_one_mul (q0 ^ (2 * n)), mul_pow, ← hpow]
      ring
  have hcol : ∀ k : ℕ,
      HasSum (fun n : ℕ => (-1 : ℝ) ^ k * (n : ℝ) * q0 ^ ((2 * k + 1) * n) / z ^ (n + 1))
        ((-1 : ℝ) ^ k * q0 ^ (2 * k + 1) / (z - q0 ^ (2 * k + 1)) ^ 2) := by
    intro k
    have hqpow_lt : q0 ^ (2 * k + 1) < 1 := pow_lt_one₀ (le_of_lt q0_pos) q0_lt_one (by omega)
    have hr_norm : ‖q0 ^ (2 * k + 1) / z‖ < 1 := by
      rw [Real.norm_of_nonneg (by positivity), div_lt_one hzpos]
      linarith
    have hbase := (hasSum_coe_mul_geometric_of_norm_lt_one hr_norm).mul_left ((-1 : ℝ) ^ k / z)
    have hval : (-1 : ℝ) ^ k / z * (q0 ^ (2 * k + 1) / z / (1 - q0 ^ (2 * k + 1) / z) ^ 2) =
        (-1 : ℝ) ^ k * q0 ^ (2 * k + 1) / (z - q0 ^ (2 * k + 1)) ^ 2 := by
      have hsub_ne : z - q0 ^ (2 * k + 1) ≠ 0 := by linarith
      have hsub1_ne : 1 - q0 ^ (2 * k + 1) / z ≠ 0 := by
        have : 1 - q0 ^ (2 * k + 1) / z = (z - q0 ^ (2 * k + 1)) / z := by field_simp
        rw [this]; exact div_ne_zero hsub_ne (ne_of_gt hzpos)
      field_simp [ne_of_gt hzpos, hsub_ne, hsub1_ne]
    rw [hval] at hbase
    refine hbase.congr_fun fun n => ?_
    rw [div_pow, ← pow_mul, pow_succ]
    ring
  have hdouble : Summable (Function.uncurry fun n k : ℕ =>
      (-1 : ℝ) ^ k * (n : ℝ) * q0 ^ ((2 * k + 1) * n) / z ^ (n + 1)) := by
    have hf : Summable (fun n : ℕ => (n : ℝ) * q0 ^ n) :=
      (hasSum_coe_mul_geometric_of_norm_lt_one (by
        rw [Real.norm_of_nonneg (le_of_lt q0_pos)]; exact q0_lt_one)).summable
    have hg : Summable (fun k : ℕ => (q0 ^ 2) ^ k) :=
      summable_geometric_of_lt_one (pow_nonneg (le_of_lt q0_pos) 2)
        (pow_lt_one₀ (le_of_lt q0_pos) q0_lt_one (by norm_num))
    have hprod : Summable (fun p : ℕ × ℕ => ((p.1 : ℝ) * q0 ^ p.1) * (q0 ^ 2) ^ p.2) :=
      Summable.mul_of_nonneg hf hg (fun _ => by positivity) (fun _ => by positivity)
    refine Summable.of_norm_bounded hprod fun p => ?_
    dsimp only [Function.uncurry]
    cases p.1 with
    | zero => simp
    | succ m =>
      rw [norm_div, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
        Real.norm_of_nonneg (Nat.cast_nonneg _),
        Real.norm_of_nonneg (pow_nonneg (le_of_lt q0_pos) _),
        Real.norm_of_nonneg (pow_nonneg (le_of_lt hzpos) _)]
      have hzge : (1 : ℝ) ≤ z ^ (m + 1 + 1) := one_le_pow₀ (le_of_lt hz)
      have hdiv_le : ((m + 1 : ℕ) : ℝ) * q0 ^ ((2 * p.2 + 1) * (m + 1)) / z ^ (m + 1 + 1) ≤
          ((m + 1 : ℕ) : ℝ) * q0 ^ ((2 * p.2 + 1) * (m + 1)) :=
        div_le_self (by positivity) hzge
      refine le_trans hdiv_le ?_
      rw [mul_assoc, ← pow_mul, ← pow_add]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      have hexp : m + 1 + 2 * p.2 ≤ (2 * p.2 + 1) * (m + 1) := by
        have : 2 * p.2 ≤ 2 * p.2 * (m + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
        linarith
      exact pow_le_pow_of_le_one (le_of_lt q0_pos) (le_of_lt q0_lt_one) hexp
  have h1 : FF z = ∑' k : ℕ, (-1 : ℝ) ^ k * q0 ^ (2 * k + 1) / (z - q0 ^ (2 * k + 1)) ^ 2 := by
    unfold FF LReal
    refine tsum_congr fun k => ?_
    rw [ratDeriv_one_C_sub_X]; ring
  rw [h1]
  have h2 : (∑' k : ℕ, (-1 : ℝ) ^ k * q0 ^ (2 * k + 1) / (z - q0 ^ (2 * k + 1)) ^ 2) =
      ∑' k : ℕ, ∑' n : ℕ, (-1 : ℝ) ^ k * (n : ℝ) * q0 ^ ((2 * k + 1) * n) / z ^ (n + 1) := by
    refine tsum_congr fun k => (hcol k).tsum_eq.symm
  rw [h2, Summable.tsum_comm' hdouble (fun n => (hrow n).summable) (fun k => (hcol k).summable)]
  exact tsum_congr fun n => (hrow n).tsum_eq

private lemma poly_C_eval_sub_eq_mul (A : Polynomial ℝ) (z : ℝ) :
    C (A.eval z) - A =
      (C z - X) *
        ∑ n ∈ range (A.natDegree + 1),
          C (A.coeff n) *
            ∑ j ∈ range n, C (z ^ (n - 1 - j)) * X ^ j := by
  have hpow : ∀ n : ℕ,
      C (z ^ n) - X ^ n =
        (C z - X) *
          ∑ j ∈ range n, C (z ^ (n - 1 - j)) * X ^ j := by
    intro n
    have h := X_sub_C_mul_geom_add z n
    have h1 : C (z ^ n) - X ^ n =
        -(X ^ n - C (z ^ n)) := by ring
    have h2 : X ^ n - C (z ^ n) =
        (X - C z) *
          ∑ j ∈ range n, C (z ^ (n - 1 - j)) * X ^ j := by
      rw [← h]; ring
    rw [h1, h2]; ring
  have hA : A = ∑ n ∈ range (A.natDegree + 1), C (A.coeff n) * X ^ n :=
    Polynomial.as_sum_range_C_mul_X_pow A
  have hev : C (A.eval z) =
      ∑ n ∈ range (A.natDegree + 1), C (A.coeff n) * C (z ^ n) := by
    rw [Polynomial.eval_eq_sum_range, map_sum]
    refine sum_congr rfl fun n _ => by rw [map_mul]
  calc C (A.eval z) - A
      = (∑ n ∈ range (A.natDegree + 1), C (A.coeff n) * C (z ^ n)) -
        (∑ n ∈ range (A.natDegree + 1), C (A.coeff n) * X ^ n) := by
          conv_lhs => arg 1; rw [hev]
          conv_lhs => arg 2; rw [hA]
    _ = ∑ n ∈ range (A.natDegree + 1),
          (C (A.coeff n) * C (z ^ n) - C (A.coeff n) * X ^ n) :=
          (sum_sub_distrib _ _).symm
    _ = (C z - X) *
          ∑ n ∈ range (A.natDegree + 1),
            C (A.coeff n) *
              ∑ j ∈ range n, C (z ^ (n - 1 - j)) * X ^ j := by
          rw [mul_sum]
          refine sum_congr rfl fun n _ => ?_
          rw [← mul_sub, hpow n]; ring

/-- Associated polynomial `T_Q` (the polynomial part of `Q(z) * FF(z)`). -/
private noncomputable def assocTPoly (Q : Polynomial ℝ) : Polynomial ℝ :=
  ∑ n ∈ range (Q.natDegree + 1),
    C (Q.coeff n) *
      ∑ j ∈ range n, C (muVal b0 j) * X ^ (n - 1 - j)

/-- Exact Laurent expansion of `Q(z) * FF(z) - assocTPoly Q (z)` for `z > 1`. -/
private lemma laurent_expansion_assocTPoly (Q : Polynomial ℝ) {z : ℝ} (hz : 1 < z) :
    Q.eval z * FF z - (assocTPoly Q).eval z =
      ∑' m : ℕ, (∑ j ∈ range (Q.natDegree + 1), Q.coeff j * muVal b0 (m + j)) /
        z ^ (m + 1) := by
  have hzpos : 0 < z := by linarith
  have hmu_summ : Summable (fun n : ℕ => muVal b0 n / z ^ (n + 1)) := by
    have hgeo : Summable (fun n : ℕ => (z⁻¹) ^ n * z⁻¹) :=
      (summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hz)).mul_right _
    refine Summable.of_norm_bounded hgeo fun n => ?_
    rw [Real.norm_eq_abs, abs_div, abs_pow, abs_of_pos hzpos, pow_succ, div_eq_mul_inv,
      mul_inv, ← inv_pow, ← mul_assoc]
    have h1 := abs_muVal_b0_le_one n
    have hnn : 0 ≤ (z⁻¹) ^ n * z⁻¹ := by positivity
    calc |muVal b0 n| * (z⁻¹) ^ n * z⁻¹ = |muVal b0 n| * ((z⁻¹) ^ n * z⁻¹) := by ring
      _ ≤ 1 * ((z⁻¹) ^ n * z⁻¹) := mul_le_mul_of_nonneg_right h1 hnn
      _ = (z⁻¹) ^ n * z⁻¹ := one_mul _
  have hshift : ∀ j : ℕ,
      z ^ j * (∑' n : ℕ, muVal b0 n / z ^ (n + 1)) -
        (∑ n ∈ range j, muVal b0 n * z ^ (j - 1 - n)) =
      ∑' m : ℕ, muVal b0 (m + j) / z ^ (m + 1) := by
    intro j
    rw [← hmu_summ.sum_add_tsum_nat_add j, mul_add, mul_sum]
    have hfin : (∑ i ∈ range j, z ^ j * (muVal b0 i / z ^ (i + 1))) =
        ∑ n ∈ range j, muVal b0 n * z ^ (j - 1 - n) := by
      refine sum_congr rfl fun i hi => ?_
      have hi' : i < j := mem_range.mp hi
      have hexp : j = (i + 1) + (j - 1 - i) := by omega
      have hzj : z ^ j = z ^ (i + 1) * z ^ (j - 1 - i) := by rw [← pow_add, ← hexp]
      rw [hzj]
      field_simp [ne_of_gt (pow_pos hzpos (i + 1))]
    rw [hfin, add_sub_cancel_left, ← tsum_mul_left]
    refine tsum_congr fun m => ?_
    have hexp : m + j + 1 = j + (m + 1) := by omega
    rw [hexp, pow_add]
    field_simp [ne_of_gt (pow_pos hzpos j)]
  have hterm_summ : ∀ j : ℕ, Summable (fun m : ℕ => Q.coeff j * muVal b0 (m + j) / z ^ (m + 1)) := by
    intro j
    have hs : Summable (fun m : ℕ => muVal b0 (m + j) / z ^ (m + 1)) := by
      have h1 := (summable_nat_add_iff j).mpr hmu_summ
      have h2 := h1.mul_left (z ^ j)
      refine h2.congr fun m => ?_
      have hexp : m + j + 1 = j + (m + 1) := by omega
      rw [hexp, pow_add]
      field_simp [ne_of_gt (pow_pos hzpos j)]
    exact (hs.mul_left (Q.coeff j)).congr fun m => by ring
  rw [FF_eq_tsum_muVal hz, Polynomial.eval_eq_sum_range, sum_mul]
  have hTev : (assocTPoly Q).eval z =
      ∑ j ∈ range (Q.natDegree + 1),
        Q.coeff j * ∑ n ∈ range j, muVal b0 n * z ^ (j - 1 - n) := by
    unfold assocTPoly
    rw [eval_finsetSum]
    refine sum_congr rfl fun j _ => ?_
    rw [eval_mul, eval_C, eval_finsetSum]
    congr 1
    refine sum_congr rfl fun n _ => by simp
  rw [hTev, ← sum_sub_distrib]
  calc ∑ j ∈ range (Q.natDegree + 1),
          (Q.coeff j * z ^ j * (∑' n : ℕ, muVal b0 n / z ^ (n + 1)) -
            Q.coeff j * ∑ n ∈ range j, muVal b0 n * z ^ (j - 1 - n))
      = ∑ j ∈ range (Q.natDegree + 1),
          Q.coeff j * (z ^ j * (∑' n : ℕ, muVal b0 n / z ^ (n + 1)) -
            ∑ n ∈ range j, muVal b0 n * z ^ (j - 1 - n)) := by
        refine sum_congr rfl fun j _ => by ring
    _ = ∑ j ∈ range (Q.natDegree + 1),
          ∑' m : ℕ, Q.coeff j * muVal b0 (m + j) / z ^ (m + 1) := by
        refine sum_congr rfl fun j _ => ?_
        rw [hshift j, ← tsum_mul_left]
        refine tsum_congr fun m => by ring
    _ = ∑' m : ℕ, ∑ j ∈ range (Q.natDegree + 1),
          Q.coeff j * muVal b0 (m + j) / z ^ (m + 1) := by
        rw [Summable.tsum_finsetSum fun j _ => hterm_summ j]
    _ = ∑' m : ℕ, (∑ j ∈ range (Q.natDegree + 1), Q.coeff j * muVal b0 (m + j)) /
          z ^ (m + 1) := by
        refine tsum_congr fun m => (sum_div _ _ _).symm

/-- Non-annihilation of `muVal b0` by any nonzero polynomial `Q`: there exists `m : ℕ`
such that `∑ j ≤ deg Q, Q.coeff j * muVal b0 (m + j) ≠ 0`. -/
private lemma exists_laurent_coeff_ne_zero (Q : Polynomial ℝ) (hQ : Q ≠ 0) :
    ∃ m : ℕ, ∑ j ∈ range (Q.natDegree + 1), Q.coeff j * muVal b0 (m + j) ≠ 0 := by
  classical
  have hex_r : ∃ r : ℕ, Q.eval (q0 ^ (2 * r + 1)) ≠ 0 ∨ Q.derivative.eval (q0 ^ (2 * r + 1)) ≠ 0 := by
    by_contra hall
    push Not at hall
    have hinj : Function.Injective (fun r : ℕ => q0 ^ (2 * r + 1)) := by
      intro a b hab
      rcases lt_trichotomy a b with hlt | rfl | hgt
      · exact absurd hab (ne_of_gt (pow_lt_pow_right_of_lt_one₀ q0_pos q0_lt_one (by omega)))
      · rfl
      · exact absurd hab (ne_of_lt (pow_lt_pow_right_of_lt_one₀ q0_pos q0_lt_one (by omega)))
    have hdvd : (∏ r ∈ range (Q.natDegree + 1),
        (X - Polynomial.C (q0 ^ (2 * r + 1)))) ∣ Q :=
      poly_prod_X_sub_C_dvd_of_roots (range (Q.natDegree + 1))
        (fun r => q0 ^ (2 * r + 1)) (fun a _ b _ h => hinj h) Q (fun r _ => (hall r).1)
    have hle := natDegree_le_of_dvd hdvd hQ
    rw [natDegree_prod_of_monic _ _ (fun r _ => monic_X_sub_C _)] at hle
    simp only [natDegree_X_sub_C, sum_const, card_range, smul_eq_mul,
      mul_one] at hle
    omega
  let r₀ : ℕ := Nat.find hex_r
  have hr₀_spec : Q.eval (q0 ^ (2 * r₀ + 1)) ≠ 0 ∨ Q.derivative.eval (q0 ^ (2 * r₀ + 1)) ≠ 0 :=
    Nat.find_spec hex_r
  have hr₀_min : ∀ r : ℕ, r < r₀ →
      Q.eval (q0 ^ (2 * r + 1)) = 0 ∧ Q.derivative.eval (q0 ^ (2 * r + 1)) = 0 := by
    intro r hr
    have hnot := Nat.find_min hex_r hr
    push Not at hnot
    exact hnot
  have hsum_x : ∀ (x : ℝ) (m : ℕ),
      ∑ j ∈ range (Q.natDegree + 1), Q.coeff j * ((m + j : ℕ) : ℝ) * x ^ (m + j) =
        x ^ m * ((m : ℝ) * Q.eval x + x * Q.derivative.eval x) := by
    intro x m
    have h1 : ∑ j ∈ range (Q.natDegree + 1), Q.coeff j * (m : ℝ) * x ^ (m + j) =
        x ^ m * ((m : ℝ) * Q.eval x) := by
      rw [Polynomial.eval_eq_sum_range, mul_sum, mul_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [pow_add]; ring
    have h2 : ∑ j ∈ range (Q.natDegree + 1), Q.coeff j * (j : ℝ) * x ^ (m + j) =
        x ^ m * (x * Q.derivative.eval x) := by
      have hderiv : x * Q.derivative.eval x =
          ∑ j ∈ range (Q.natDegree + 1), Q.coeff j * (j : ℝ) * x ^ j := by
        rw [Polynomial.eval_eq_sum_range' (by
          have := Polynomial.natDegree_derivative_le Q; omega : Q.derivative.natDegree < Q.natDegree + 1),
          mul_sum]
        have hshift_sum : ∑ i ∈ range (Q.natDegree + 1),
            Q.coeff i * (i : ℝ) * x ^ i =
            ∑ i ∈ range Q.natDegree,
              Q.coeff (i + 1) * ((i + 1 : ℕ) : ℝ) * x ^ (i + 1) := by
          rw [sum_range_succ']
          simp
        rw [hshift_sum]
        have hlast : Q.derivative.coeff Q.natDegree = 0 := by
          rw [coeff_derivative,
            coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self _), zero_mul]
        rw [sum_range_succ, hlast, zero_mul, mul_zero, add_zero]
        refine sum_congr rfl fun i _ => ?_
        rw [coeff_derivative, pow_succ']; push_cast; ring
      rw [hderiv, mul_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [pow_add]; ring
    calc ∑ j ∈ range (Q.natDegree + 1), Q.coeff j * ((m + j : ℕ) : ℝ) * x ^ (m + j)
        = ∑ j ∈ range (Q.natDegree + 1),
            (Q.coeff j * (m : ℝ) * x ^ (m + j) + Q.coeff j * (j : ℝ) * x ^ (m + j)) := by
          refine sum_congr rfl fun j _ => by push_cast; ring
      _ = (∑ j ∈ range (Q.natDegree + 1), Q.coeff j * (m : ℝ) * x ^ (m + j)) +
          (∑ j ∈ range (Q.natDegree + 1), Q.coeff j * (j : ℝ) * x ^ (m + j)) :=
          sum_add_distrib
      _ = x ^ m * ((m : ℝ) * Q.eval x + x * Q.derivative.eval x) := by rw [h1, h2]; ring
  by_contra hzero
  push Not at hzero
  have hq0 : 0 < q0 := q0_pos
  set A : ℝ := Q.eval (q0 ^ (2 * r₀ + 1))
  set B : ℝ := q0 ^ (2 * r₀ + 1) * Q.derivative.eval (q0 ^ (2 * r₀ + 1))
  have hAB_ne : A ≠ 0 ∨ B ≠ 0 := by
    rcases hr₀_spec with hA | hB
    · exact Or.inl hA
    · exact Or.inr (mul_ne_zero (ne_of_gt (pow_pos q0_pos _)) hB)
  set CQ : ℝ := ∑ j ∈ range (Q.natDegree + 1), |Q.coeff j|
  have hCQ_nn : 0 ≤ CQ := sum_nonneg fun _ _ => abs_nonneg _
  have hbound : ∀ m : ℕ,
      |(m : ℝ) * A + B| ≤ CQ * (((m : ℝ) + (Q.natDegree : ℝ)) * (q0 ^ 2) ^ m) := by
    intro m
    have hexp_inv : ∀ u : ℝ, 1 + u ≠ 0 →
        (1 + u)⁻¹ = (∑ r ∈ range (r₀ + 1), (-1 : ℝ) ^ r * u ^ r) +
          (-1 : ℝ) ^ (r₀ + 1) * u ^ (r₀ + 1) / (1 + u) := by
      intro u hu
      have hgeom := geom_sum_mul (-u) (r₀ + 1)
      have hrew : ∑ r ∈ range (r₀ + 1), (-u) ^ r =
          ∑ r ∈ range (r₀ + 1), (-1 : ℝ) ^ r * u ^ r := by
        refine sum_congr rfl fun r _ => by rw [neg_eq_neg_one_mul, mul_pow]
      rw [hrew] at hgeom
      have h1 : ((-u) ^ (r₀ + 1) - 1) = (-1 : ℝ) ^ (r₀ + 1) * u ^ (r₀ + 1) - 1 := by
        rw [neg_eq_neg_one_mul, mul_pow]
      rw [h1] at hgeom
      field_simp [hu]
      linarith
    have hsplit : ∑ j ∈ range (Q.natDegree + 1), Q.coeff j * muVal b0 (m + j) =
        (-1 : ℝ) ^ r₀ * (q0 ^ (2 * r₀ + 1)) ^ m * ((m : ℝ) * A + B) +
        ∑ j ∈ range (Q.natDegree + 1),
          Q.coeff j * ((m + j : ℕ) : ℝ) * (-1 : ℝ) ^ (r₀ + 1) *
            q0 ^ ((2 * r₀ + 3) * (m + j)) / (1 + q0 ^ (2 * (m + j))) := by
      have hterm : ∀ j ∈ range (Q.natDegree + 1),
          Q.coeff j * muVal b0 (m + j) =
            (∑ r ∈ range (r₀ + 1),
              (-1 : ℝ) ^ r * (Q.coeff j * ((m + j : ℕ) : ℝ) * (q0 ^ (2 * r + 1)) ^ (m + j))) +
            Q.coeff j * ((m + j : ℕ) : ℝ) * (-1 : ℝ) ^ (r₀ + 1) *
              q0 ^ ((2 * r₀ + 3) * (m + j)) / (1 + q0 ^ (2 * (m + j))) := by
        intro j _
        rw [muVal_b0_eq_q0, div_eq_mul_inv, hexp_inv (q0 ^ (2 * (m + j))) (by positivity),
          mul_add, mul_add, mul_sum, mul_sum]
        congr 1
        · refine sum_congr rfl fun r _ => ?_
          have hpow : q0 ^ (m + j) * (q0 ^ (2 * (m + j))) ^ r = (q0 ^ (2 * r + 1)) ^ (m + j) := by
            rw [← pow_mul, ← pow_add, ← pow_mul]; congr 1; ring
          calc Q.coeff j * (((m + j : ℕ) : ℝ) * q0 ^ (m + j) * ((-1 : ℝ) ^ r * (q0 ^ (2 * (m + j))) ^ r))
              = (-1 : ℝ) ^ r * (Q.coeff j * ((m + j : ℕ) : ℝ) * (q0 ^ (m + j) * (q0 ^ (2 * (m + j))) ^ r)) := by ring
            _ = _ := by rw [hpow]
        · have hpow : q0 ^ (m + j) * (q0 ^ (2 * (m + j))) ^ (r₀ + 1) = q0 ^ ((2 * r₀ + 3) * (m + j)) := by
            rw [← pow_mul, ← pow_add]; congr 1; ring
          calc Q.coeff j * (((m + j : ℕ) : ℝ) * q0 ^ (m + j) *
                ((-1 : ℝ) ^ (r₀ + 1) * (q0 ^ (2 * (m + j))) ^ (r₀ + 1) / (1 + q0 ^ (2 * (m + j)))))
              = Q.coeff j * ((m + j : ℕ) : ℝ) * (-1 : ℝ) ^ (r₀ + 1) *
                  (q0 ^ (m + j) * (q0 ^ (2 * (m + j))) ^ (r₀ + 1)) / (1 + q0 ^ (2 * (m + j))) := by ring
            _ = _ := by rw [hpow]
      rw [sum_congr rfl hterm, sum_add_distrib]
      congr 1
      rw [sum_comm]
      have hrsum : ∀ r ∈ range (r₀ + 1),
          ∑ j ∈ range (Q.natDegree + 1),
            (-1 : ℝ) ^ r * (Q.coeff j * ((m + j : ℕ) : ℝ) * (q0 ^ (2 * r + 1)) ^ (m + j)) =
          (-1 : ℝ) ^ r * (q0 ^ (2 * r + 1)) ^ m *
            ((m : ℝ) * Q.eval (q0 ^ (2 * r + 1)) +
              q0 ^ (2 * r + 1) * Q.derivative.eval (q0 ^ (2 * r + 1))) := by
        intro r _
        rw [← mul_sum, hsum_x (q0 ^ (2 * r + 1)) m]; ring
      rw [sum_congr rfl hrsum, sum_range_succ]
      have hpre : ∑ r ∈ range r₀,
          (-1 : ℝ) ^ r * (q0 ^ (2 * r + 1)) ^ m *
            ((m : ℝ) * Q.eval (q0 ^ (2 * r + 1)) +
              q0 ^ (2 * r + 1) * Q.derivative.eval (q0 ^ (2 * r + 1))) = 0 := by
        refine sum_eq_zero fun r hr => ?_
        have ⟨h1, h2⟩ := hr₀_min r (mem_range.mp hr)
        rw [h1, h2]; ring
      rw [hpre, zero_add]
    have h0 := hzero m
    rw [hsplit] at h0
    have hmain_eq : |(q0 ^ (2 * r₀ + 1)) ^ m * ((m : ℝ) * A + B)| =
        |∑ j ∈ range (Q.natDegree + 1),
          Q.coeff j * ((m + j : ℕ) : ℝ) * (-1 : ℝ) ^ (r₀ + 1) *
            q0 ^ ((2 * r₀ + 3) * (m + j)) / (1 + q0 ^ (2 * (m + j)))| := by
      have h1 : (-1 : ℝ) ^ r₀ * (q0 ^ (2 * r₀ + 1)) ^ m * ((m : ℝ) * A + B) =
          -(∑ j ∈ range (Q.natDegree + 1),
            Q.coeff j * ((m + j : ℕ) : ℝ) * (-1 : ℝ) ^ (r₀ + 1) *
              q0 ^ ((2 * r₀ + 3) * (m + j)) / (1 + q0 ^ (2 * (m + j)))) := by linarith
      have h2 := congrArg abs h1
      rw [abs_neg, mul_assoc, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul] at h2
      exact h2
    have hrhs_le : |∑ j ∈ range (Q.natDegree + 1),
          Q.coeff j * ((m + j : ℕ) : ℝ) * (-1 : ℝ) ^ (r₀ + 1) *
            q0 ^ ((2 * r₀ + 3) * (m + j)) / (1 + q0 ^ (2 * (m + j)))| ≤
        (q0 ^ (2 * r₀ + 1)) ^ m * (CQ * (((m : ℝ) + (Q.natDegree : ℝ)) * (q0 ^ 2) ^ m)) := by
      refine le_trans (abs_sum_le_sum_abs _ _) ?_
      calc ∑ j ∈ range (Q.natDegree + 1),
              |Q.coeff j * ((m + j : ℕ) : ℝ) * (-1 : ℝ) ^ (r₀ + 1) *
                q0 ^ ((2 * r₀ + 3) * (m + j)) / (1 + q0 ^ (2 * (m + j)))|
          ≤ ∑ j ∈ range (Q.natDegree + 1),
              |Q.coeff j| * (((m : ℝ) + (Q.natDegree : ℝ)) *
                ((q0 ^ (2 * r₀ + 1)) ^ m * (q0 ^ 2) ^ m)) := by
            refine sum_le_sum fun j hj => ?_
            have hj' : j ≤ Q.natDegree := Nat.lt_succ_iff.mp (mem_range.mp hj)
            rw [abs_div, abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one,
              abs_of_nonneg (a := ((m + j : ℕ) : ℝ)) (Nat.cast_nonneg _), abs_of_pos (pow_pos q0_pos _),
              abs_of_pos (by positivity : (0 : ℝ) < 1 + q0 ^ (2 * (m + j)))]
            have hden : (1 : ℝ) ≤ 1 + q0 ^ (2 * (m + j)) := by
              have : 0 ≤ q0 ^ (2 * (m + j)) := by positivity
              linarith
            refine le_trans (div_le_self (by positivity) hden) ?_
            have hmj : ((m + j : ℕ) : ℝ) ≤ (m : ℝ) + (Q.natDegree : ℝ) := by
              push_cast; linarith [show (j : ℝ) ≤ (Q.natDegree : ℝ) by exact_mod_cast hj']
            have hqle : q0 ^ ((2 * r₀ + 3) * (m + j)) ≤ (q0 ^ (2 * r₀ + 1)) ^ m * (q0 ^ 2) ^ m := by
              rw [← pow_mul, ← pow_mul, ← pow_add]
              exact pow_le_pow_of_le_one (le_of_lt q0_pos) (le_of_lt q0_lt_one) (by nlinarith)
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left (mul_le_mul hmj hqle (by positivity) (by positivity))
              (abs_nonneg _)
        _ = (q0 ^ (2 * r₀ + 1)) ^ m * (CQ * (((m : ℝ) + (Q.natDegree : ℝ)) * (q0 ^ 2) ^ m)) := by
            rw [← sum_mul]; ring
    rw [abs_mul, abs_of_pos (pow_pos (pow_pos q0_pos _) _)] at hmain_eq
    have hq_pos : 0 < (q0 ^ (2 * r₀ + 1)) ^ m := pow_pos (pow_pos q0_pos _) _
    exact le_of_mul_le_mul_left (by linarith) hq_pos
  have hq2_le : ∀ m : ℕ, ((m : ℝ) + (Q.natDegree : ℝ)) * (q0 ^ 2) ^ m ≤
      ((Q.natDegree : ℝ) + 1) * ((1 : ℝ) / 2) ^ m := by
    intro m
    have hq2 : q0 ^ 2 ≤ (1 : ℝ) / 4 := by nlinarith [q0_pos, q0_lt_half]
    have h1 : (q0 ^ 2) ^ m ≤ ((1 : ℝ) / 4) ^ m := pow_le_pow_left₀ (by positivity) hq2 m
    have hm_le : (m : ℝ) + (Q.natDegree : ℝ) ≤ ((Q.natDegree : ℝ) + 1) * (2 : ℝ) ^ m := by
      have h2m := nat_le_two_pow m
      have h2m1 : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
      nlinarith
    calc ((m : ℝ) + (Q.natDegree : ℝ)) * (q0 ^ 2) ^ m
        ≤ (((Q.natDegree : ℝ) + 1) * (2 : ℝ) ^ m) * ((1 : ℝ) / 4) ^ m :=
          mul_le_mul hm_le h1 (by positivity) (by positivity)
      _ = ((Q.natDegree : ℝ) + 1) * ((2 * ((1 : ℝ) / 4)) ^ m) := by rw [mul_assoc, ← mul_pow]
      _ = ((Q.natDegree : ℝ) + 1) * ((1 : ℝ) / 2) ^ m := by norm_num
  have hcontr : ∀ c : ℝ, 0 < c → ∃ M : ℕ, ∀ m : ℕ, M ≤ m →
      CQ * (((Q.natDegree : ℝ) + 1) * ((1 : ℝ) / 2) ^ m) < c := by
    intro c hc
    let K_big : ℕ := Nat.ceil (CQ * ((Q.natDegree : ℝ) + 1) / c) + 1
    refine ⟨K_big, fun m hm => ?_⟩
    have h2m : (K_big : ℝ) ≤ (2 : ℝ) ^ m := le_trans (by exact_mod_cast hm) (nat_le_two_pow m)
    have hK_gt : CQ * ((Q.natDegree : ℝ) + 1) / c < (K_big : ℝ) := by
      have hceil := Nat.le_ceil (CQ * ((Q.natDegree : ℝ) + 1) / c)
      dsimp only [K_big]; push_cast; linarith
    have hlt : CQ * ((Q.natDegree : ℝ) + 1) < c * (2 : ℝ) ^ m := by
      have h1 : CQ * ((Q.natDegree : ℝ) + 1) / c < (2 : ℝ) ^ m := lt_of_lt_of_le hK_gt h2m
      have h2 := (div_lt_iff₀ hc).mp h1
      linarith
    have hpow : ((1 : ℝ) / 2) ^ m = ((2 : ℝ) ^ m)⁻¹ := by rw [one_div, inv_pow]
    rw [hpow, ← mul_assoc, ← div_eq_mul_inv, div_lt_iff₀ (by positivity)]
    exact hlt
  rcases hAB_ne with hA | hB
  · have hApos : 0 < |A| := abs_pos.mpr hA
    rcases hcontr |A| hApos with ⟨M, hM⟩
    let m : ℕ := max M (Nat.ceil (|B| / |A|) + 2)
    have hmM : M ≤ m := le_max_left _ _
    have hmB : |B| / |A| + 2 ≤ (m : ℝ) := by
      have h1 : Nat.ceil (|B| / |A|) + 2 ≤ m := le_max_right _ _
      have h2 : (Nat.ceil (|B| / |A|) : ℝ) + 2 ≤ (m : ℝ) := by exact_mod_cast h1
      linarith [Nat.le_ceil (|B| / |A|)]
    have hge : |A| ≤ |(m : ℝ) * A + B| := by
      have h1 : (m : ℝ) * |A| - |B| ≤ |(m : ℝ) * A + B| := by
        have htri := abs_sub_abs_le_abs_sub ((m : ℝ) * A) (-B)
        rw [sub_neg_eq_add, abs_neg, abs_mul, abs_of_nonneg (Nat.cast_nonneg m)] at htri
        exact htri
      have h2 : |B| + |A| ≤ (m : ℝ) * |A| := by
        have := (div_le_iff₀ hApos).mp (by linarith : |B| / |A| ≤ (m : ℝ) - 1)
        linarith
      linarith
    have hle := le_trans (hbound m) (mul_le_mul_of_nonneg_left (hq2_le m) hCQ_nn)
    linarith [hM m hmM]
  · by_cases hA : A = 0
    · have hBpos : 0 < |B| := abs_pos.mpr hB
      rcases hcontr |B| hBpos with ⟨M, hM⟩
      have hle := le_trans (hbound M) (mul_le_mul_of_nonneg_left (hq2_le M) hCQ_nn)
      rw [hA, mul_zero, zero_add] at hle
      linarith [hM M le_rfl]
    · have hApos : 0 < |A| := abs_pos.mpr hA
      rcases hcontr |A| hApos with ⟨M, hM⟩
      let m : ℕ := max M (Nat.ceil (|B| / |A|) + 2)
      have hmM : M ≤ m := le_max_left _ _
      have hmB : |B| / |A| + 2 ≤ (m : ℝ) := by
        have h1 : Nat.ceil (|B| / |A|) + 2 ≤ m := le_max_right _ _
        have h2 : (Nat.ceil (|B| / |A|) : ℝ) + 2 ≤ (m : ℝ) := by exact_mod_cast h1
        linarith [Nat.le_ceil (|B| / |A|)]
      have hge : |A| ≤ |(m : ℝ) * A + B| := by
        have h1 : (m : ℝ) * |A| - |B| ≤ |(m : ℝ) * A + B| := by
          have htri := abs_sub_abs_le_abs_sub ((m : ℝ) * A) (-B)
          rw [sub_neg_eq_add, abs_neg, abs_mul, abs_of_nonneg (Nat.cast_nonneg m)] at htri
          exact htri
        have h2 : |B| + |A| ≤ (m : ℝ) * |A| := by
          have := (div_le_iff₀ hApos).mp (by linarith : |B| / |A| ≤ (m : ℝ) - 1)
          linarith
        linarith
      have hle := le_trans (hbound m) (mul_le_mul_of_nonneg_left (hq2_le m) hCQ_nn)
      linarith [hM m hmM]

/-- Any real polynomial `P` bounded by `C * z ^ d` for all sufficiently large `z` satisfies
`P.natDegree ≤ d`. -/
private lemma poly_natDegree_le_of_eventually_le (P : Polynomial ℝ) (d : ℕ) {C Z₀ : ℝ}
    (hC : 0 ≤ C) (hbound : ∀ z : ℝ, Z₀ ≤ z → |P.eval z| ≤ C * z ^ d) :
    P.natDegree ≤ d := by
  by_contra hgt
  push Not at hgt
  have hP0 : P ≠ 0 := by
    intro h0; rw [h0, Polynomial.natDegree_zero] at hgt; omega
  set n : ℕ := P.natDegree
  have hlc : P.coeff n ≠ 0 := leadingCoeff_ne_zero.mpr hP0
  have hlc_pos : 0 < |P.coeff n| := abs_pos.mpr hlc
  set S : ℝ := ∑ i ∈ range n, |P.coeff i|
  have hS_nn : 0 ≤ S := sum_nonneg fun _ _ => abs_nonneg _
  set z : ℝ := max (max Z₀ 2) ((2 * (S + C)) / |P.coeff n| + 1)
  have hzZ : Z₀ ≤ z := le_trans (le_max_left _ _) (le_max_left _ _)
  have hz2 : 2 ≤ z := le_trans (le_max_right _ _) (le_max_left _ _)
  have hz1 : 1 ≤ z := by linarith
  have hz_pos : 0 < z := by linarith
  have hz_big : (2 * (S + C)) / |P.coeff n| < z := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hlow : |P.coeff n| * z ^ n - S * z ^ (n - 1) ≤ |P.eval z| := by
    rw [Polynomial.eval_eq_sum_range, sum_range_succ]
    have htri := abs_sub_abs_le_abs_sub (P.coeff n * z ^ n) (-(∑ i ∈ range n, P.coeff i * z ^ i))
    rw [sub_neg_eq_add, add_comm, abs_neg, abs_mul, abs_pow, abs_of_pos hz_pos] at htri
    have htail : |∑ i ∈ range n, P.coeff i * z ^ i| ≤ S * z ^ (n - 1) := by
      refine le_trans (abs_sum_le_sum_abs _ _) ?_
      calc ∑ i ∈ range n, |P.coeff i * z ^ i|
          ≤ ∑ i ∈ range n, |P.coeff i| * z ^ (n - 1) := by
            refine sum_le_sum fun i hi => ?_
            have hi' : i ≤ n - 1 := by have := mem_range.mp hi; omega
            rw [abs_mul, abs_pow, abs_of_pos hz_pos]
            exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hz1 hi') (abs_nonneg _)
        _ = S * z ^ (n - 1) := (sum_mul _ _ _).symm
    linarith
  have hup := hbound z hzZ
  have hzd : z ^ d ≤ z ^ (n - 1) := pow_le_pow_right₀ hz1 (by omega)
  have hzn : z ^ n = z * z ^ (n - 1) := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
  have hzn1_pos : 0 < z ^ (n - 1) := pow_pos hz_pos _
  have h1 : |P.coeff n| * z * z ^ (n - 1) ≤ (S + C) * z ^ (n - 1) := by
    have hCzd : C * z ^ d ≤ C * z ^ (n - 1) := mul_le_mul_of_nonneg_left hzd hC
    rw [hzn] at hlow
    nlinarith
  have h2 : |P.coeff n| * z ≤ S + C := le_of_mul_le_mul_right h1 hzn1_pos
  have h3 : 2 * (S + C) < |P.coeff n| * z := by
    have := (div_lt_iff₀ hlc_pos).mp hz_big
    linarith
  linarith

private lemma poly_eval_abs_le_pow (P : Polynomial ℝ) {z : ℝ} (hz : 1 ≤ z) :
    |P.eval z| ≤ (∑ i ∈ range (P.natDegree + 1), |P.coeff i|) * z ^ P.natDegree := by
  rw [Polynomial.eval_eq_sum_range]
  refine le_trans (abs_sum_le_sum_abs _ _) ?_
  calc ∑ i ∈ range (P.natDegree + 1), |P.coeff i * z ^ i|
      ≤ ∑ i ∈ range (P.natDegree + 1), |P.coeff i| * z ^ P.natDegree := by
        refine sum_le_sum fun i hi => ?_
        have hi' : i ≤ P.natDegree := Nat.lt_succ_iff.mp (mem_range.mp hi)
        rw [abs_mul, abs_pow, abs_of_pos (by linarith : 0 < z)]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hz hi') (abs_nonneg _)
    _ = (∑ i ∈ range (P.natDegree + 1), |P.coeff i|) * z ^ P.natDegree :=
        (sum_mul _ _ _).symm

private lemma DPoly_natDegree_le (K : ℕ) : (DPoly K).natDegree ≤ K := by
  unfold DPoly
  refine le_trans (natDegree_prod_le _ _) ?_
  calc ∑ a : Fin K, (1 - C (q0 ^ (2 * (a.1 + 1))) * X).natDegree
      ≤ ∑ _a : Fin K, 1 := by
        refine sum_le_sum fun a _ => ?_
        refine le_trans (natDegree_sub_le _ _) ?_
        simp only [Polynomial.natDegree_one, max_le_iff, zero_le, true_and]
        refine le_trans (natDegree_mul_le) ?_
        simp
    _ = K := by simp

private lemma DPoly_eval_rNode_eq_zero (K : ℕ) {a : ℕ} (ha : a < K) :
    (DPoly K).eval (rNode b0 a) = 0 := by
  unfold DPoly
  rw [eval_prod]
  refine prod_eq_zero (mem_univ ⟨a, ha⟩) ?_
  simp only [eval_sub, eval_one, eval_mul, eval_C,
    eval_X, rNode]
  rw [← mul_pow, mul_comm q0 b0, b0_mul_q0, one_pow, sub_self]

private lemma orth_remainder_identity (k : ℕ) (Q : Polynomial ℝ)
    (horth : ∀ j : ℕ, j < k → LReal (X ^ j * Q) (DPoly k) = 0)
    (z : ℝ) (hz : 1 < z) :
    Q.eval z * FF z - (assocTPoly Q).eval z =
      (DPoly k).eval z * LReal Q ((C z - X) * DPoly k) := by
  let HQ : Polynomial ℝ := ∑ n ∈ range (Q.natDegree + 1),
    C (Q.coeff n) *
      ∑ j ∈ range n, C (z ^ (n - 1 - j)) * X ^ j
  let HD : Polynomial ℝ := ∑ n ∈ range ((DPoly k).natDegree + 1),
    C ((DPoly k).coeff n) *
      ∑ j ∈ range n, C (z ^ (n - 1 - j)) * X ^ j
  have halg : C (Q.eval z) * DPoly k - C ((DPoly k).eval z) * Q =
      (C z - X) * (HQ * DPoly k - HD * Q) := by
    have h1 := poly_C_eval_sub_eq_mul Q z
    have h2 := poly_C_eval_sub_eq_mul (DPoly k) z
    calc C (Q.eval z) * DPoly k - C ((DPoly k).eval z) * Q
        = (C (Q.eval z) - Q) * DPoly k - (C ((DPoly k).eval z) - DPoly k) * Q := by ring
      _ = ((C z - X) * HQ) * DPoly k -
          ((C z - X) * HD) * Q := by rw [h1, h2]
      _ = (C z - X) * (HQ * DPoly k - HD * Q) := by ring
  have hpoint : ∀ m : ℕ,
      Q.eval z * ratDeriv 1 (C z - X) (q0 ^ (2 * m + 1)) -
        (DPoly k).eval z * ratDeriv Q ((C z - X) * DPoly k) (q0 ^ (2 * m + 1)) =
      ratDeriv HQ 1 (q0 ^ (2 * m + 1)) - ratDeriv (HD * Q) (DPoly k) (q0 ^ (2 * m + 1)) := by
    intro m
    set x : ℝ := q0 ^ (2 * m + 1)
    have hx0 : 0 ≤ x := pow_nonneg (le_of_lt q0_pos) _
    have hxq : x ≤ q0 := by
      simpa only [pow_one] using pow_le_pow_of_le_one (le_of_lt q0_pos) (le_of_lt q0_lt_one) (by omega : 1 ≤ 2 * m + 1)
    have hDne : (DPoly k).eval x ≠ 0 := by linarith [(DPoly_bounds k hx0 hxq).1]
    have hzne : (C z - X).eval x ≠ 0 := by
      simp only [eval_sub, eval_C, eval_X]
      linarith [q0_lt_one]
    have hlhs : ratDeriv (C (Q.eval z) * DPoly k - C ((DPoly k).eval z) * Q)
          ((C z - X) * DPoly k) x =
        Q.eval z * ratDeriv 1 (C z - X) x -
          (DPoly k).eval z * ratDeriv Q ((C z - X) * DPoly k) x := by
      rw [sub_eq_add_neg, ← neg_one_mul, ← Polynomial.C_1, ← Polynomial.C_neg,
        ratDeriv_add, ratDeriv_C_mul, ratDeriv_C_mul, ratDeriv_C_mul]
      have hc1 : ratDeriv (DPoly k) ((C z - X) * DPoly k) x =
          ratDeriv 1 (C z - X) x := by
        have := ratDeriv_mul_cancel_left 1 (C z - X) (DPoly k) x hzne hDne
        rw [mul_one, mul_comm (DPoly k) (C z - X)] at this
        exact this
      rw [hc1, Polynomial.C_1]; ring
    have hrhs : ratDeriv ((C z - X) * (HQ * DPoly k - HD * Q))
          ((C z - X) * DPoly k) x =
        ratDeriv HQ 1 x - ratDeriv (HD * Q) (DPoly k) x := by
      rw [ratDeriv_mul_cancel_left (HQ * DPoly k - HD * Q) (DPoly k) (C z - X)
        x hDne hzne]
      rw [sub_eq_add_neg, ← neg_one_mul, ← Polynomial.C_1, ← Polynomial.C_neg,
        ratDeriv_add, ratDeriv_C_mul]
      have hc2 : ratDeriv (HQ * DPoly k) (DPoly k) x = ratDeriv HQ 1 x := by
        have := ratDeriv_mul_cancel_left HQ 1 (DPoly k) x (by simp) hDne
        rw [mul_one, mul_comm (DPoly k) HQ] at this
        exact this
      rw [hc2, Polynomial.C_1]; ring
    rw [← hlhs, halg, hrhs]
  have htsum_eq : Q.eval z * FF z - (DPoly k).eval z * LReal Q ((C z - X) * DPoly k) =
      LReal HQ 1 - LReal (HD * Q) (DPoly k) := by
    have hs1 := (LReal_C_sub_X_summable hz 1).mul_left (Q.eval z)
    have hs2 := (LReal_C_sub_X_mul_DPoly_summable k hz Q).mul_left ((DPoly k).eval z)
    have hs3 := LReal_summable_one HQ
    have hs4 := LReal_DPoly_summable k (HD * Q)
    unfold FF LReal
    rw [← tsum_mul_left, ← tsum_mul_left, ← hs1.tsum_sub hs2, ← hs3.tsum_sub hs4]
    refine tsum_congr fun m => ?_
    have hp := hpoint m
    calc Q.eval z * ((-1 : ℝ) ^ m * q0 ^ (2 * m + 1) * ratDeriv 1 (C z - X) (q0 ^ (2 * m + 1))) -
          (DPoly k).eval z * ((-1 : ℝ) ^ m * q0 ^ (2 * m + 1) *
            ratDeriv Q ((C z - X) * DPoly k) (q0 ^ (2 * m + 1)))
        = (-1 : ℝ) ^ m * q0 ^ (2 * m + 1) *
            (Q.eval z * ratDeriv 1 (C z - X) (q0 ^ (2 * m + 1)) -
              (DPoly k).eval z * ratDeriv Q ((C z - X) * DPoly k) (q0 ^ (2 * m + 1))) := by ring
      _ = (-1 : ℝ) ^ m * q0 ^ (2 * m + 1) *
            (ratDeriv HQ 1 (q0 ^ (2 * m + 1)) - ratDeriv (HD * Q) (DPoly k) (q0 ^ (2 * m + 1))) := by rw [hp]
      _ = _ := by ring
  have hHQ_eq : LReal HQ 1 = (assocTPoly Q).eval z := by
    rw [LReal_poly_one]
    dsimp only [HQ]
    unfold assocTPoly
    rw [eval_finsetSum, polySum_mu_sum]
    refine sum_congr rfl fun n _ => ?_
    rw [eval_mul, eval_C, eval_finsetSum, polySum_mu_C_mul]
    congr 1
    rw [polySum_mu_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [polySum_mu_C_mul, polySum_mu_X_pow]
    simp only [eval_mul, eval_C, eval_pow, eval_X]
    ring
  have hHD_zero : LReal (HD * Q) (DPoly k) = 0 := by
    have hDdeg : (DPoly k).natDegree ≤ k := DPoly_natDegree_le k
    dsimp only [HD]
    rw [sum_mul, LReal_DPoly_sum]
    refine sum_eq_zero fun n hn => ?_
    have hn' : n ≤ (DPoly k).natDegree := Nat.lt_succ_iff.mp (mem_range.mp hn)
    rw [mul_assoc, LReal_DPoly_C_mul, sum_mul, LReal_DPoly_sum]
    have hinner : ∑ j ∈ range n,
        LReal (C (z ^ (n - 1 - j)) * X ^ j * Q) (DPoly k) = 0 := by
      refine sum_eq_zero fun j hj => ?_
      have hj' : j < n := mem_range.mp hj
      rw [mul_assoc, LReal_DPoly_C_mul, horth j (by omega), mul_zero]
    rw [hinner, mul_zero]
  linarith

private lemma orth_remainder_decay (k : ℕ) (Q : Polynomial ℝ)
    (horth : ∀ j : ℕ, j < k → LReal (X ^ j * Q) (DPoly k) = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℝ, 2 ≤ z →
      |(DPoly k).eval z * LReal Q ((Polynomial.C z - X) * DPoly k)| ≤ C / z := by
  have hq0 : 0 < q0 := q0_pos
  set P : Polynomial ℝ := X ^ k * Q
  set D : Polynomial ℝ := DPoly k
  set MP : ℝ := ∑ i ∈ range (P.natDegree + 1), |P.coeff i|
  set MP' : ℝ := ∑ i ∈ range (P.derivative.natDegree + 1), |P.derivative.coeff i|
  set MD : ℝ := ∑ i ∈ range (D.natDegree + 1), |D.coeff i|
  set MD' : ℝ := ∑ i ∈ range (D.derivative.natDegree + 1), |D.derivative.coeff i|
  have hS_q0 : 0 ≤ ∑' m : ℕ, q0 ^ (2 * m + 1) := tsum_nonneg fun _ => by positivity
  set C_num : ℝ := 16 * (MP' * MD + MP * (MD + MD')) * (∑' m : ℕ, q0 ^ (2 * m + 1))
  refine ⟨MD * C_num, by positivity, fun z hz => ?_⟩
  have hz1 : 1 < z := by linarith
  have hzpos : 0 < z := by linarith
  have hshift_zk : z ^ k * LReal Q ((Polynomial.C z - X) * D) =
      LReal P ((Polynomial.C z - X) * D) := by
    let G : Polynomial ℝ := ∑ j ∈ range k, Polynomial.C (z ^ (k - 1 - j)) * X ^ j
    have hpoly : Polynomial.C (z ^ k) * Q =
        (Polynomial.C z - X) * (G * Q) + P := by
      have h := X_sub_C_mul_geom_add z k
      have h1 : Polynomial.C (z ^ k) = (Polynomial.C z - X) * G + X ^ k := by
        have : X ^ k - Polynomial.C (z ^ k) = (X - Polynomial.C z) * G := by
          rw [← h]; ring
        linear_combination -this
      dsimp only [P]; rw [h1]; ring
    have hpoint : ∀ m : ℕ,
        z ^ k * ratDeriv Q ((Polynomial.C z - X) * D) (q0 ^ (2 * m + 1)) =
          ratDeriv (G * Q) D (q0 ^ (2 * m + 1)) +
          ratDeriv P ((Polynomial.C z - X) * D) (q0 ^ (2 * m + 1)) := by
      intro m
      set x : ℝ := q0 ^ (2 * m + 1)
      have hx0 : 0 ≤ x := pow_nonneg (le_of_lt q0_pos) _
      have hxq : x ≤ q0 := by
        simpa only [pow_one] using pow_le_pow_of_le_one (le_of_lt q0_pos) (le_of_lt q0_lt_one) (by omega : 1 ≤ 2 * m + 1)
      have hDne : D.eval x ≠ 0 := by linarith [(DPoly_bounds k hx0 hxq).1]
      have hzne : (Polynomial.C z - X).eval x ≠ 0 := by
        simp only [eval_sub, eval_C, eval_X]
        linarith [q0_lt_one]
      calc z ^ k * ratDeriv Q ((Polynomial.C z - X) * D) x
          = ratDeriv (Polynomial.C (z ^ k) * Q) ((Polynomial.C z - X) * D) x :=
            (ratDeriv_C_mul _ _ _ _).symm
        _ = ratDeriv ((Polynomial.C z - X) * (G * Q) + P)
              ((Polynomial.C z - X) * D) x := by rw [hpoly]
        _ = ratDeriv ((Polynomial.C z - X) * (G * Q))
              ((Polynomial.C z - X) * D) x +
            ratDeriv P ((Polynomial.C z - X) * D) x := ratDeriv_add _ _ _ _
        _ = ratDeriv (G * Q) D x + ratDeriv P ((Polynomial.C z - X) * D) x := by
            rw [ratDeriv_mul_cancel_left (G * Q) D (Polynomial.C z - X) x hDne hzne]
    have htsum : z ^ k * LReal Q ((Polynomial.C z - X) * D) =
        LReal (G * Q) D + LReal P ((Polynomial.C z - X) * D) := by
      have hs1 := LReal_DPoly_summable k (G * Q)
      have hs2 := LReal_C_sub_X_mul_DPoly_summable k hz1 P
      unfold LReal
      rw [← tsum_mul_left, ← hs1.tsum_add hs2]
      refine tsum_congr fun m => ?_
      rw [← mul_add, ← hpoint m]; ring
    have hGQ0 : LReal (G * Q) D = 0 := by
      dsimp only [G, D]
      rw [sum_mul, LReal_DPoly_sum]
      refine sum_eq_zero fun j hj => ?_
      rw [mul_assoc, LReal_DPoly_C_mul, horth j (mem_range.mp hj), mul_zero]
    rw [htsum, hGQ0, zero_add]
  have hD_le : |D.eval z| / z ^ k ≤ MD := by
    have h1 := poly_eval_abs_le_pow D (by linarith : (1 : ℝ) ≤ z)
    have h2 : z ^ D.natDegree ≤ z ^ k := pow_le_pow_right₀ (by linarith) (DPoly_natDegree_le k)
    rw [div_le_iff₀ (pow_pos hzpos k)]
    exact le_trans h1 (mul_le_mul_of_nonneg_left h2 (sum_nonneg fun _ _ => abs_nonneg _))
  have hL_le : |LReal P ((Polynomial.C z - X) * D)| ≤ C_num / z := by
    have hterm_le : ∀ m : ℕ,
        |(-1 : ℝ) ^ m * q0 ^ (2 * m + 1) *
          ratDeriv P ((Polynomial.C z - X) * D) (q0 ^ (2 * m + 1))| ≤
        (16 * (MP' * MD + MP * (MD + MD')) / z) * q0 ^ (2 * m + 1) := by
      intro m
      set x : ℝ := q0 ^ (2 * m + 1)
      have hx0 : 0 ≤ x := pow_nonneg (le_of_lt q0_pos) _
      have hxq : x ≤ q0 := by
        simpa only [pow_one] using pow_le_pow_of_le_one (le_of_lt q0_pos) (le_of_lt q0_lt_one) (by omega : 1 ≤ 2 * m + 1)
      have hx1 : x ≤ 1 := le_trans hxq (le_of_lt q0_lt_one)
      have hDge : (1 : ℝ) / 2 ≤ D.eval x := (DPoly_bounds k hx0 hxq).1
      have hQge : z / 4 ≤ |((Polynomial.C z - X) * D).eval x| := by
        simp only [eval_mul, eval_sub, eval_C, eval_X, abs_mul]
        rw [abs_of_pos (by linarith), abs_of_pos (by linarith)]
        have hz_half : z / 2 ≤ z - x := by linarith
        nlinarith
      have hQle : |((Polynomial.C z - X) * D).eval x| ≤ z * MD := by
        simp only [eval_mul, eval_sub, eval_C, eval_X, abs_mul]
        rw [abs_of_pos (by linarith)]
        exact mul_le_mul (by linarith) (poly_eval_abs_le_on_unit D hx0 hx1) (abs_nonneg _) (by linarith)
      have hQ'le : |((Polynomial.C z - X) * D).derivative.eval x| ≤ z * (MD + MD') := by
        rw [derivative_mul, derivative_sub, derivative_C,
          derivative_X, zero_sub, eval_add, eval_mul,
          eval_mul, eval_neg, eval_one, eval_sub,
          eval_C, eval_X]
        refine le_trans (abs_add_le _ _) ?_
        rw [abs_mul, abs_neg, abs_one, one_mul, abs_mul, abs_of_pos (by linarith : 0 < z - x)]
        have h1 : |D.eval x| ≤ MD := poly_eval_abs_le_on_unit D hx0 hx1
        have h2 : |D.derivative.eval x| ≤ MD' := poly_eval_abs_le_on_unit D.derivative hx0 hx1
        have hMD_nn : 0 ≤ MD := sum_nonneg fun _ _ => abs_nonneg _
        have hMD'_nn : 0 ≤ MD' := sum_nonneg fun _ _ => abs_nonneg _
        have h1' : |D.eval x| ≤ z * MD := le_trans h1 (le_mul_of_one_le_left hMD_nn (by linarith))
        have h2' : (z - x) * |D.derivative.eval x| ≤ z * MD' :=
          mul_le_mul (by linarith) h2 (abs_nonneg _) (by linarith)
        linarith
      have hP_le : |P.eval x| ≤ MP := poly_eval_abs_le_on_unit P hx0 hx1
      have hP'_le : |P.derivative.eval x| ≤ MP' := poly_eval_abs_le_on_unit P.derivative hx0 hx1
      have hrat : |ratDeriv P ((Polynomial.C z - X) * D) x| ≤
          16 * (MP' * MD + MP * (MD + MD')) / z := by
        unfold ratDeriv
        rw [abs_div, abs_pow]
        have hnum : |P.derivative.eval x * ((Polynomial.C z - X) * D).eval x -
            P.eval x * ((Polynomial.C z - X) * D).derivative.eval x| ≤
            z * (MP' * MD + MP * (MD + MD')) := by
          refine le_trans (abs_sub _ _) ?_
          rw [abs_mul, abs_mul]
          have h1 := mul_le_mul hP'_le hQle (abs_nonneg _) (sum_nonneg fun _ _ => abs_nonneg _)
          have h2 := mul_le_mul hP_le hQ'le (abs_nonneg _) (sum_nonneg fun _ _ => abs_nonneg _)
          linarith
        have hden : (z / 4) ^ 2 ≤ |((Polynomial.C z - X) * D).eval x| ^ 2 :=
          pow_le_pow_left₀ (by positivity) hQge 2
        calc |P.derivative.eval x * ((Polynomial.C z - X) * D).eval x -
              P.eval x * ((Polynomial.C z - X) * D).derivative.eval x| /
              |((Polynomial.C z - X) * D).eval x| ^ 2
            ≤ (z * (MP' * MD + MP * (MD + MD'))) / (z / 4) ^ 2 :=
              div_le_div₀ (by positivity) hnum (by positivity) hden
          _ = 16 * (MP' * MD + MP * (MD + MD')) / z := by field_simp; ring
      rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos (pow_pos q0_pos _)]
      have := mul_le_mul_of_nonneg_left hrat (le_of_lt (pow_pos q0_pos (2 * m + 1)))
      linarith
    have hnorm_summ : Summable (fun m : ℕ =>
        ‖(-1 : ℝ) ^ m * q0 ^ (2 * m + 1) *
          ratDeriv P ((Polynomial.C z - X) * D) (q0 ^ (2 * m + 1))‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
        (fun m => by rw [Real.norm_eq_abs]; exact hterm_le m)
        (summable_q0_odd_pow.mul_left _)
    unfold LReal
    calc |∑' m : ℕ, (-1 : ℝ) ^ m * q0 ^ (2 * m + 1) *
            ratDeriv P ((Polynomial.C z - X) * D) (q0 ^ (2 * m + 1))|
        ≤ ∑' m : ℕ, ‖(-1 : ℝ) ^ m * q0 ^ (2 * m + 1) *
            ratDeriv P ((Polynomial.C z - X) * D) (q0 ^ (2 * m + 1))‖ := by
          simpa [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hnorm_summ
      _ ≤ ∑' m : ℕ, (16 * (MP' * MD + MP * (MD + MD')) / z) * q0 ^ (2 * m + 1) :=
          hnorm_summ.tsum_le_tsum (fun m => by rw [Real.norm_eq_abs]; exact hterm_le m)
            (summable_q0_odd_pow.mul_left _)
      _ = C_num / z := by rw [tsum_mul_left]; dsimp only [C_num]; ring
  have heq : D.eval z * LReal Q ((Polynomial.C z - X) * D) =
      (D.eval z / z ^ k) * LReal P ((Polynomial.C z - X) * D) := by
    rw [← hshift_zk]; field_simp [ne_of_gt (pow_pos hzpos k)]
  rw [heq, abs_mul, abs_div, abs_of_pos (pow_pos hzpos k)]
  calc |D.eval z| / z ^ k * |LReal P ((Polynomial.C z - X) * D)|
      ≤ MD * (C_num / z) := mul_le_mul hD_le hL_le (abs_nonneg _) (sum_nonneg fun _ _ => abs_nonneg _)
    _ = MD * C_num / z := by ring

/-- Infinite nonvanishing of `DeltaVal b0 xi0 K`: for every `K₀`, there exists `K ≥ K₀`
with `DeltaVal b0 xi0 K ≠ 0`. -/
private lemma exists_DeltaVal_b0_xi0_ne_zero (K₀ : ℕ) :
    ∃ K : ℕ, K₀ ≤ K ∧ DeltaVal b0 xi0 K ≠ 0 := by
  by_contra hall
  push Not at hall
  let K₁ : ℕ := max K₀ 1
  have hK₁_ge : K₀ ≤ K₁ := le_max_left _ _
  have hK₁_pos : 1 ≤ K₁ := le_max_right _ _
  -- Step 1: For every k ≥ K₁, construct nonzero Q_k of degree < k orthogonal to X^j w.r.t. LReal _ (DPoly k).
  have horth_exists : ∀ k : ℕ, K₁ ≤ k →
      ∃ Q : Polynomial ℝ, Q ≠ 0 ∧ Q.natDegree < k ∧
        ∀ j : ℕ, j < k → LReal (Polynomial.X ^ j * Q) (DPoly k) = 0 := by
    intro k hk
    let M : Matrix (Fin k) (Fin k) ℝ :=
      Matrix.of fun i j : Fin k => LReal (Polynomial.X ^ (i.1 + j.1)) (DPoly k)
    have hdetM : M.det = 0 := by
      have hDel0 : DeltaVal b0 xi0 k = 0 := hall k (le_trans hK₁_ge hk)
      have hmat_eq : M = ((-1 : ℝ) ^ k * b0 ^ (k * (k + 1))) •
          Matrix.of (fun i j : Fin k => LPoly b0 xi0 k (Polynomial.X ^ (i.1 + j.1))) := by
        refine Matrix.ext fun i j => ?_
        simp only [M, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
        exact LReal_DPoly_eq_mul_LPoly k _
      rw [hmat_eq, Matrix.det_smul, Fintype.card_fin]
      unfold DeltaVal at hDel0
      rw [mul_pow, ← pow_mul, ← pow_mul]
      have hpow_eq : k * (k + 1) * k = k * k * (k + 1) := by ring
      rw [hpow_eq]
      exact hDel0
    rcases (Matrix.exists_mulVec_eq_zero_iff).mpr hdetM with ⟨v, hv_ne, hMv⟩
    let Q : Polynomial ℝ := ∑ j : Fin k, Polynomial.C (v j) * Polynomial.X ^ j.1
    have hQ_coeff : ∀ j : ℕ, Q.coeff j = if h : j < k then v ⟨j, h⟩ else 0 := by
      intro j
      dsimp only [Q]
      rw [finsetSum_coeff]
      split_ifs with hj
      · rw [sum_eq_single ⟨j, hj⟩]
        · simp [coeff_C_mul]
        · intro b _ hb
          have hne : b.1 ≠ j := fun h => hb (Fin.ext h)
          simp [coeff_C_mul, coeff_X_pow, Ne.symm hne]
        · intro hnot; exact absurd (mem_univ _) hnot
      · refine sum_eq_zero fun b _ => ?_
        have hne : j ≠ b.1 := fun h => hj (h ▸ b.2)
        simp [coeff_C_mul, coeff_X_pow, hne]
    have hQ_ne : Q ≠ 0 := by
      intro hQ0
      apply hv_ne
      funext j
      have hc := hQ_coeff j.1
      rw [hQ0, coeff_zero, dif_pos j.2] at hc
      exact hc.symm
    have hQ_deg : Q.natDegree < k := by
      by_contra hge
      push Not at hge
      have hlc : Q.coeff Q.natDegree ≠ 0 := leadingCoeff_ne_zero.mpr hQ_ne
      rw [hQ_coeff Q.natDegree, dif_neg (by omega)] at hlc
      exact hlc rfl
    refine ⟨Q, hQ_ne, hQ_deg, fun j hj => ?_⟩
    have hmul : Polynomial.X ^ j * Q =
        ∑ l : Fin k, Polynomial.C (v l) * Polynomial.X ^ (j + l.1) := by
      dsimp only [Q]
      rw [mul_sum]
      refine sum_congr rfl fun l _ => ?_
      rw [pow_add]; ring
    rw [hmul, LReal_DPoly_sum]
    have hrow := congrFun hMv ⟨j, hj⟩
    simp only [M, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply] at hrow
    simp_rw [LReal_DPoly_C_mul]
    calc ∑ l : Fin k, v l * LReal (Polynomial.X ^ (j + l.1)) (DPoly k)
        = ∑ l : Fin k, LReal (Polynomial.X ^ (j + l.1)) (DPoly k) * v l :=
          sum_congr rfl fun l _ => mul_comm _ _
      _ = 0 := hrow
  have hE_identity := orth_remainder_identity
  have hE_decay := orth_remainder_decay
  -- Step 3: Choose Q_k for every k ≥ K₁, and prove T_k * Q_{K₁} = T_{K₁} * Q_k for all k ≥ K₁.
  let Qseq : ∀ k : ℕ, K₁ ≤ k → Polynomial ℝ := fun k hk => Classical.choose (horth_exists k hk)
  have hQseq_spec : ∀ (k : ℕ) (hk : K₁ ≤ k),
      Qseq k hk ≠ 0 ∧ (Qseq k hk).natDegree < k ∧
        ∀ j : ℕ, j < k → LReal (Polynomial.X ^ j * Qseq k hk) (DPoly k) = 0 :=
    fun k hk => Classical.choose_spec (horth_exists k hk)
  have hstep : ∀ (k : ℕ) (hk : K₁ ≤ k),
      assocTPoly (Qseq (k + 1) (by omega)) * Qseq k hk =
        assocTPoly (Qseq k hk) * Qseq (k + 1) (by omega) := by
    intro k hk
    set Qk := Qseq k hk
    set Qk1 := Qseq (k + 1) (by omega)
    set H : Polynomial ℝ := assocTPoly Qk1 * Qk - assocTPoly Qk * Qk1
    have hQk_deg : Qk.natDegree < k := (hQseq_spec k hk).2.1
    have hQk1_deg : Qk1.natDegree < k + 1 := (hQseq_spec (k + 1) (by omega)).2.1
    have hQk_orth := (hQseq_spec k hk).2.2
    have hQk1_orth := (hQseq_spec (k + 1) (by omega)).2.2
    rcases hE_decay k Qk hQk_orth with ⟨Ck, hCk, hdec_k⟩
    rcases hE_decay (k + 1) Qk1 hQk1_orth with ⟨Ck1, hCk1, hdec_k1⟩
    have hH_eval : ∀ z : ℝ, 1 < z →
        H.eval z =
          Qk1.eval z * ((DPoly k).eval z * LReal Qk ((Polynomial.C z - Polynomial.X) * DPoly k)) -
          Qk.eval z * ((DPoly (k + 1)).eval z * LReal Qk1 ((Polynomial.C z - Polynomial.X) * DPoly (k + 1))) := by
      intro z hz
      have h1 := hE_identity k Qk hQk_orth z hz
      have h2 := hE_identity (k + 1) Qk1 hQk1_orth z hz
      dsimp only [H]
      simp only [eval_sub, eval_mul]
      linear_combination Qk1.eval z * h1 - Qk.eval z * h2
    have hH_deg : H.natDegree ≤ k - 1 := by
      set MK1 := ∑ i ∈ range (Qk1.natDegree + 1), |Qk1.coeff i|
      set MK := ∑ i ∈ range (Qk.natDegree + 1), |Qk.coeff i|
      refine poly_natDegree_le_of_eventually_le H (k - 1) (C := MK1 * Ck + MK * Ck1) (Z₀ := 2)
        (by positivity) fun z hz => ?_
      have hz1 : 1 < z := by linarith
      have hzpos : 0 < z := by linarith
      rw [hH_eval z hz1]
      refine le_trans (abs_sub _ _) ?_
      rw [abs_mul (Qk1.eval z), abs_mul (Qk.eval z)]
      have h1 : |Qk1.eval z| * |(DPoly k).eval z * LReal Qk ((Polynomial.C z - Polynomial.X) * DPoly k)| ≤
          MK1 * Ck * z ^ (k - 1) := by
        have hq := poly_eval_abs_le_pow Qk1 (by linarith : (1 : ℝ) ≤ z)
        have hpow : z ^ Qk1.natDegree ≤ z ^ k := pow_le_pow_right₀ (by linarith) (by omega)
        have hq' : |Qk1.eval z| ≤ MK1 * z ^ k := le_trans hq (mul_le_mul_of_nonneg_left hpow (sum_nonneg fun _ _ => abs_nonneg _))
        have hmul := mul_le_mul hq' (hdec_k z hz) (abs_nonneg _) (by positivity)
        have hzk : z ^ k / z = z ^ (k - 1) := by
          have hk1 : 1 ≤ k := le_trans hK₁_pos hk
          conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
          field_simp [ne_of_gt hzpos]
        calc _ ≤ (MK1 * z ^ k) * (Ck / z) := hmul
          _ = MK1 * Ck * (z ^ k / z) := by ring
          _ = MK1 * Ck * z ^ (k - 1) := by rw [hzk]
      have h2 : |Qk.eval z| * |(DPoly (k + 1)).eval z * LReal Qk1 ((Polynomial.C z - Polynomial.X) * DPoly (k + 1))| ≤
          MK * Ck1 * z ^ (k - 1) := by
        have hq := poly_eval_abs_le_pow Qk (by linarith : (1 : ℝ) ≤ z)
        have hpow : z ^ Qk.natDegree ≤ z ^ k := pow_le_pow_right₀ (by linarith) (by omega)
        have hq' : |Qk.eval z| ≤ MK * z ^ k := le_trans hq (mul_le_mul_of_nonneg_left hpow (sum_nonneg fun _ _ => abs_nonneg _))
        have hmul := mul_le_mul hq' (hdec_k1 z hz) (abs_nonneg _) (by positivity)
        have hzk : z ^ k / z = z ^ (k - 1) := by
          have hk1 : 1 ≤ k := le_trans hK₁_pos hk
          conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
          field_simp [ne_of_gt hzpos]
        calc _ ≤ (MK * z ^ k) * (Ck1 / z) := hmul
          _ = MK * Ck1 * (z ^ k / z) := by ring
          _ = MK * Ck1 * z ^ (k - 1) := by rw [hzk]
      linarith
    have hH_roots : ∀ a : Fin k, H.eval (rNode b0 a.1) = 0 := by
      intro a
      have hr1 : 1 < rNode b0 a.1 := one_lt_pow₀ b0_gt_one (by omega)
      rw [hH_eval (rNode b0 a.1) hr1, DPoly_eval_rNode_eq_zero k a.2,
        DPoly_eval_rNode_eq_zero (k + 1) (by omega)]
      ring
    have hdvd : FPoly b0 k ∣ H :=
      poly_prod_X_sub_C_dvd_of_roots Finset.univ (fun a : Fin k => rNode b0 a.1)
        (fun a _ b _ h => Fin.ext (rNode_b0_injective h)) H (fun a _ => hH_roots a)
    have hH0 : H = 0 := by
      by_contra hne
      have hle := natDegree_le_of_dvd hdvd hne
      rw [FPoly_natDegree] at hle
      have hk1 : 1 ≤ k := le_trans hK₁_pos hk
      omega
    exact sub_eq_zero.mp hH0
  have hconst : ∀ (k : ℕ) (hk : K₁ ≤ k),
      assocTPoly (Qseq k hk) * Qseq K₁ le_rfl = assocTPoly (Qseq K₁ le_rfl) * Qseq k hk := by
    intro k hk
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hk
    induction n with
    | zero => simp
    | succ n ih =>
      have hk_le : K₁ ≤ K₁ + n := Nat.le_add_right _ _
      have hs := hstep (K₁ + n) hk_le
      have hih := ih hk_le
      have hQne : Qseq (K₁ + n) hk_le ≠ 0 := (hQseq_spec (K₁ + n) hk_le).1
      have hmul : (assocTPoly (Qseq (K₁ + n + 1) (by omega)) * Qseq K₁ le_rfl) * Qseq (K₁ + n) hk_le =
          (assocTPoly (Qseq K₁ le_rfl) * Qseq (K₁ + n + 1) (by omega)) * Qseq (K₁ + n) hk_le := by
        calc (assocTPoly (Qseq (K₁ + n + 1) (by omega)) * Qseq K₁ le_rfl) * Qseq (K₁ + n) hk_le
            = (assocTPoly (Qseq (K₁ + n + 1) (by omega)) * Qseq (K₁ + n) hk_le) * Qseq K₁ le_rfl := by ring
          _ = (assocTPoly (Qseq (K₁ + n) hk_le) * Qseq (K₁ + n + 1) (by omega)) * Qseq K₁ le_rfl := by rw [hs]
          _ = (assocTPoly (Qseq (K₁ + n) hk_le) * Qseq K₁ le_rfl) * Qseq (K₁ + n + 1) (by omega) := by ring
          _ = (assocTPoly (Qseq K₁ le_rfl) * Qseq (K₁ + n) hk_le) * Qseq (K₁ + n + 1) (by omega) := by rw [hih]
          _ = _ := by ring
      exact mul_right_cancel₀ hQne hmul
  -- Step 4: First nonzero Laurent coefficient of E = Q * FF - T gives degree bound and root contradiction.
  set Q : Polynomial ℝ := Qseq K₁ le_rfl
  have hQne : Q ≠ 0 := (hQseq_spec K₁ le_rfl).1
  let e : ℕ → ℝ := fun m => ∑ j ∈ range (Q.natDegree + 1), Q.coeff j * muVal b0 (m + j)
  have hex_e : ∃ m : ℕ, e m ≠ 0 := exists_laurent_coeff_ne_zero Q hQne
  classical
  let m₀ : ℕ := Nat.find hex_e
  have hm₀_ne : e m₀ ≠ 0 := Nat.find_spec hex_e
  have hm₀_min : ∀ m : ℕ, m < m₀ → e m = 0 := fun m hm => by
    by_contra hne; exact Nat.find_min hex_e hm hne
  set CQ : ℝ := ∑ j ∈ range (Q.natDegree + 1), |Q.coeff j|
  have hCQ_nn : 0 ≤ CQ := sum_nonneg fun _ _ => abs_nonneg _
  have he_le : ∀ m : ℕ, |e m| ≤ CQ := by
    intro m
    dsimp only [e]
    refine le_trans (abs_sum_le_sum_abs _ _) ?_
    refine sum_le_sum fun j _ => ?_
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_muVal_b0_le_one (m + j))
  have hE_lower : ∃ Z₀ : ℝ, 2 ≤ Z₀ ∧ ∀ z : ℝ, Z₀ ≤ z →
      |e m₀| / 2 / z ^ (m₀ + 1) ≤ |Q.eval z * FF z - (assocTPoly Q).eval z| := by
    have hem₀_pos : 0 < |e m₀| := abs_pos.mpr hm₀_ne
    refine ⟨max 2 (4 * CQ / |e m₀| + 1), le_max_left _ _, fun z hz => ?_⟩
    have hz2 : 2 ≤ z := le_trans (le_max_left _ _) hz
    have hz1 : 1 < z := by linarith
    have hzpos : 0 < z := by linarith
    have hzbig : 4 * CQ / |e m₀| < z := lt_of_lt_of_le (by linarith) (le_trans (le_max_right _ _) hz)
    have hsumm : Summable (fun m : ℕ => e m / z ^ (m + 1)) := by
      have hgeo : Summable (fun m : ℕ => CQ * (z⁻¹) ^ m * z⁻¹) :=
        ((summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hz1)).mul_left CQ).mul_right _
      refine Summable.of_norm_bounded hgeo fun m => ?_
      rw [Real.norm_eq_abs, abs_div, abs_pow, abs_of_pos hzpos, pow_succ, div_eq_mul_inv,
        mul_inv, ← inv_pow, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (he_le m) (by positivity)) (by positivity)
    rw [laurent_expansion_assocTPoly Q hz1]
    change |e m₀| / 2 / z ^ (m₀ + 1) ≤ |∑' m : ℕ, e m / z ^ (m + 1)|
    rw [← hsumm.sum_add_tsum_nat_add (m₀ + 1), sum_range_succ]
    have hpre : ∑ m ∈ range m₀, e m / z ^ (m + 1) = 0 :=
      sum_eq_zero fun m hm => by rw [hm₀_min m (mem_range.mp hm), zero_div]
    rw [hpre, zero_add]
    have htail_le : |∑' n : ℕ, e (n + (m₀ + 1)) / z ^ (n + (m₀ + 1) + 1)| ≤
        2 * CQ / z ^ (m₀ + 2) := by
      have hgeo : Summable (fun n : ℕ => (CQ / z ^ (m₀ + 2)) * ((1 : ℝ) / 2) ^ n) :=
        (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
      have hterm : ∀ n : ℕ,
          ‖e (n + (m₀ + 1)) / z ^ (n + (m₀ + 1) + 1)‖ ≤
            (CQ / z ^ (m₀ + 2)) * ((1 : ℝ) / 2) ^ n := by
        intro n
        rw [Real.norm_eq_abs, abs_div, abs_pow, abs_of_pos hzpos]
        have hexp : n + (m₀ + 1) + 1 = (m₀ + 2) + n := by omega
        rw [hexp, pow_add, ← div_div, div_eq_mul_inv (|e (n + (m₀ + 1))| / z ^ (m₀ + 2)), ← inv_pow]
        have hinv : (z⁻¹) ^ n ≤ ((1 : ℝ) / 2) ^ n :=
          pow_le_pow_left₀ (by positivity) (by rw [one_div]; exact inv_anti₀ (by norm_num) hz2) n
        exact mul_le_mul (div_le_div_of_nonneg_right (he_le _) (by positivity)) hinv
          (by positivity) (by positivity)
      have hns : Summable (fun n : ℕ => ‖e (n + (m₀ + 1)) / z ^ (n + (m₀ + 1) + 1)‖) :=
        Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm hgeo
      calc |∑' n : ℕ, e (n + (m₀ + 1)) / z ^ (n + (m₀ + 1) + 1)|
          ≤ ∑' n : ℕ, ‖e (n + (m₀ + 1)) / z ^ (n + (m₀ + 1) + 1)‖ := by
            simpa [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hns
        _ ≤ ∑' n : ℕ, (CQ / z ^ (m₀ + 2)) * ((1 : ℝ) / 2) ^ n :=
            hns.tsum_le_tsum hterm hgeo
        _ = (CQ / z ^ (m₀ + 2)) * (1 - (1 : ℝ) / 2)⁻¹ := by
            rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
        _ = 2 * CQ / z ^ (m₀ + 2) := by ring
    have htri := abs_sub_abs_le_abs_sub (e m₀ / z ^ (m₀ + 1))
      (-(∑' n : ℕ, e (n + (m₀ + 1)) / z ^ (n + (m₀ + 1) + 1)))
    rw [sub_neg_eq_add, abs_neg, abs_div, abs_pow, abs_of_pos hzpos] at htri
    have htail_half : 2 * CQ / z ^ (m₀ + 2) ≤ |e m₀| / 2 / z ^ (m₀ + 1) := by
      have h1 : 4 * CQ ≤ |e m₀| * z := by
        have := (div_lt_iff₀ hem₀_pos).mp hzbig
        linarith
      rw [show m₀ + 2 = (m₀ + 1) + 1 by omega, pow_succ, div_le_div_iff₀ (by positivity) (by positivity)]
      have hzp : 0 < z ^ (m₀ + 1) := pow_pos hzpos _
      nlinarith
    have hhalf : |e m₀| / z ^ (m₀ + 1) - |e m₀| / 2 / z ^ (m₀ + 1) = |e m₀| / 2 / z ^ (m₀ + 1) := by ring
    linarith
  rcases hE_lower with ⟨Z₀, hZ₀2, hE_low⟩
  -- Pick A₀ large enough that rNode b0 a ≥ Z₀ for all a ≥ A₀.
  let A₀ : ℕ := Nat.ceil Z₀ + 1
  let k_big : ℕ := max K₁ (A₀ + Q.natDegree + m₀ + 2)
  have hk_ge : K₁ ≤ k_big := le_max_left _ _
  set Qk := Qseq k_big hk_ge
  have hQk_ne : Qk ≠ 0 := (hQseq_spec k_big hk_ge).1
  have hQk_orth := (hQseq_spec k_big hk_ge).2.2
  have hrel : ∀ z : ℝ, 1 < z →
      Qk.eval z * (Q.eval z * FF z - (assocTPoly Q).eval z) =
        Q.eval z * ((DPoly k_big).eval z * LReal Qk ((Polynomial.C z - Polynomial.X) * DPoly k_big)) := by
    intro z hz
    have h1 := hE_identity k_big Qk hQk_orth z hz
    have hc := congrArg (Polynomial.eval z) (hconst k_big hk_ge)
    simp only [eval_mul] at hc
    calc Qk.eval z * (Q.eval z * FF z - (assocTPoly Q).eval z)
        = Q.eval z * (Qk.eval z * FF z) - (assocTPoly Q).eval z * Qk.eval z := by ring
      _ = Q.eval z * (Qk.eval z * FF z) - (assocTPoly Qk).eval z * Q.eval z := by rw [← hc]
      _ = Q.eval z * (Qk.eval z * FF z - (assocTPoly Qk).eval z) := by ring
      _ = _ := by rw [h1]
  have hQk_deg_le : Qk.natDegree ≤ Q.natDegree + m₀ := by
    rcases hE_decay k_big Qk hQk_orth with ⟨Ck, hCk, hdec_k⟩
    have hem₀_pos : 0 < |e m₀| := abs_pos.mpr hm₀_ne
    refine poly_natDegree_le_of_eventually_le Qk (Q.natDegree + m₀)
      (C := 2 * CQ * Ck / |e m₀|) (Z₀ := Z₀) (by positivity) fun z hz => ?_
    have hz2 : 2 ≤ z := le_trans hZ₀2 hz
    have hz1 : 1 < z := by linarith
    have hzpos : 0 < z := by linarith
    have hlow := hE_low z hz
    have hprod := congrArg abs (hrel z hz1)
    rw [abs_mul, abs_mul] at hprod
    have hQev := poly_eval_abs_le_pow Q (by linarith : (1 : ℝ) ≤ z)
    have hup : |Qk.eval z| * (|e m₀| / 2 / z ^ (m₀ + 1)) ≤ CQ * z ^ Q.natDegree * (Ck / z) := by
      calc |Qk.eval z| * (|e m₀| / 2 / z ^ (m₀ + 1))
          ≤ |Qk.eval z| * |Q.eval z * FF z - (assocTPoly Q).eval z| :=
            mul_le_mul_of_nonneg_left hlow (abs_nonneg _)
        _ = |Q.eval z| * |(DPoly k_big).eval z * LReal Qk ((Polynomial.C z - Polynomial.X) * DPoly k_big)| := hprod
        _ ≤ (CQ * z ^ Q.natDegree) * (Ck / z) :=
            mul_le_mul hQev (hdec_k z hz2) (abs_nonneg _) (by positivity)
    have hfactor : |e m₀| / 2 / z ^ (m₀ + 1) > 0 := by positivity
    calc |Qk.eval z|
        ≤ (CQ * z ^ Q.natDegree * (Ck / z)) / (|e m₀| / 2 / z ^ (m₀ + 1)) :=
          (le_div_iff₀ hfactor).mpr hup
      _ = (2 * CQ * Ck / |e m₀|) * z ^ (Q.natDegree + m₀) := by
          rw [pow_succ, pow_add]
          field_simp [ne_of_gt hem₀_pos, ne_of_gt hzpos, ne_of_gt (pow_pos hzpos m₀)]
  have hQk_roots : ∀ a ∈ Ico A₀ (A₀ + Q.natDegree + m₀ + 1),
      Qk.eval (rNode b0 a) = 0 := by
    intro a ha
    rcases mem_Ico.mp ha with ⟨ha1, ha2⟩
    have ha_lt : a < k_big := by
      have : A₀ + Q.natDegree + m₀ + 2 ≤ k_big := le_max_right _ _
      omega
    have hr_ge : Z₀ ≤ rNode b0 a := by
      unfold rNode
      have h2a : (a : ℝ) ≤ b0 ^ (2 * (a + 1)) := by
        calc (a : ℝ) ≤ (2 : ℝ) ^ a := nat_le_two_pow a
          _ ≤ (2 : ℝ) ^ (2 * (a + 1)) := pow_le_pow_right₀ (by norm_num) (by omega)
          _ ≤ b0 ^ (2 * (a + 1)) := pow_le_pow_left₀ (by norm_num) (le_of_lt b0_gt_two) _
      have haZ : Z₀ ≤ (a : ℝ) := by
        have h1 : (A₀ : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha1
        have h2 : Z₀ ≤ (Nat.ceil Z₀ : ℝ) := Nat.le_ceil Z₀
        dsimp only [A₀] at h1; push_cast at h1; linarith
      linarith
    have hr1 : 1 < rNode b0 a := by linarith
    have hrel_a := hrel (rNode b0 a) hr1
    rw [DPoly_eval_rNode_eq_zero k_big ha_lt, zero_mul, mul_zero] at hrel_a
    have hEne : Q.eval (rNode b0 a) * FF (rNode b0 a) - (assocTPoly Q).eval (rNode b0 a) ≠ 0 := by
      have hlow := hE_low (rNode b0 a) hr_ge
      have hpos : 0 < |e m₀| / 2 / rNode b0 a ^ (m₀ + 1) := by
        have hem₀_pos : 0 < |e m₀| := abs_pos.mpr hm₀_ne
        have hrpos : 0 < rNode b0 a := by linarith
        positivity
      exact abs_pos.mp (lt_of_lt_of_le hpos hlow)
    exact (mul_eq_zero.mp hrel_a).resolve_right hEne
  have hdvd : (∏ a ∈ Ico A₀ (A₀ + Q.natDegree + m₀ + 1),
      (Polynomial.X - Polynomial.C (rNode b0 a))) ∣ Qk :=
    poly_prod_X_sub_C_dvd_of_roots _ (rNode b0) (fun _ _ _ _ h => rNode_b0_injective h) Qk hQk_roots
  have hdeg_ge := natDegree_le_of_dvd hdvd hQk_ne
  rw [natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)] at hdeg_ge
  simp only [natDegree_X_sub_C, sum_const, Nat.card_Ico, smul_eq_mul, mul_one] at hdeg_ge
  omega

private lemma exists_evalBivar_PK_b0_xi0_ne_zero (K₀ : ℕ) :
    ∃ K : ℕ, K₀ ≤ K ∧ evalBivar (PK K) b0 xi0 ≠ 0 := by
  rcases exists_DeltaVal_b0_xi0_ne_zero K₀ with ⟨K, hK, hDel⟩
  refine ⟨K, hK, fun h0 => ?_⟩
  have hspec := evalBivar_PK_b0 K xi0
  rw [h0, mul_zero] at hspec
  exact mul_ne_zero (rawCK_eval_b0_ne_zero K) hDel hspec.symm

/-! ### Quadratic Norm Integrality and Final Contradiction -/

private lemma exists_int_pair_pow_b0_q0 (n : ℕ) :
    ∃ α β : ℤ, b0 ^ n = (α : ℝ) + (β : ℝ) * b0 ∧ q0 ^ n = (α : ℝ) + (β : ℝ) * q0 := by
  induction n with
  | zero => exact ⟨1, 0, by simp, by simp⟩
  | succ n ih =>
    rcases ih with ⟨α, β, hb, hq⟩
    refine ⟨-β, α + 3 * β, ?_, ?_⟩
    · rw [pow_succ, hb]; push_cast; linear_combination (β : ℝ) * b0_sq
    · rw [pow_succ, hq]; push_cast; linear_combination (β : ℝ) * q0_sq

private lemma exists_int_pair_poly_b0_q0 (p : Polynomial ℤ) :
    ∃ α β : ℤ,
      p.eval₂ (Int.castRingHom ℝ) b0 = (α : ℝ) + (β : ℝ) * b0 ∧
      p.eval₂ (Int.castRingHom ℝ) q0 = (α : ℝ) + (β : ℝ) * q0 := by
  have hrec : ∀ n : ℕ, ∃ α β : ℤ,
      (∑ i ∈ range n, (p.coeff i : ℝ) * b0 ^ i) = (α : ℝ) + (β : ℝ) * b0 ∧
      (∑ i ∈ range n, (p.coeff i : ℝ) * q0 ^ i) = (α : ℝ) + (β : ℝ) * q0 := by
    intro n
    induction n with
    | zero => exact ⟨0, 0, by simp, by simp⟩
    | succ n ih =>
      rcases ih with ⟨α₁, β₁, hb₁, hq₁⟩
      rcases exists_int_pair_pow_b0_q0 n with ⟨α₂, β₂, hb₂, hq₂⟩
      refine ⟨α₁ + p.coeff n * α₂, β₁ + p.coeff n * β₂, ?_, ?_⟩
      · rw [sum_range_succ, hb₁, hb₂]; push_cast; ring
      · rw [sum_range_succ, hq₁, hq₂]; push_cast; ring
  rcases hrec (p.natDegree + 1) with ⟨α, β, hb, hq⟩
  refine ⟨α, β, ?_, ?_⟩
  · rw [Polynomial.eval₂_eq_sum_range]; simpa using hb
  · rw [Polynomial.eval₂_eq_sum_range]; simpa using hq

private lemma exists_int_pair_linear_pow (u v : ℤ) (m : ℕ) :
    ∃ α β : ℤ,
      ((u : ℝ) + (v : ℝ) * b0) ^ m = (α : ℝ) + (β : ℝ) * b0 ∧
      ((u : ℝ) + (v : ℝ) * q0) ^ m = (α : ℝ) + (β : ℝ) * q0 := by
  induction m with
  | zero => exact ⟨1, 0, by simp, by simp⟩
  | succ m ih =>
    rcases ih with ⟨α, β, hb, hq⟩
    refine ⟨α * u - β * v, α * v + β * u + 3 * β * v, ?_, ?_⟩
    · rw [pow_succ, hb]; push_cast; linear_combination ((β : ℝ) * (v : ℝ)) * b0_sq
    · rw [pow_succ, hq]; push_cast; linear_combination ((β : ℝ) * (v : ℝ)) * q0_sq

private lemma exists_int_pair_evalBivar_PK (K D : ℕ) (u v : ℤ) (X Y : ℝ)
    (hX : (D : ℝ) * X = (u : ℝ) + (v : ℝ) * b0)
    (hY : (D : ℝ) * Y = (u : ℝ) + (v : ℝ) * q0) :
    ∃ A B : ℤ,
      (D : ℝ) ^ K * evalBivar (PK K) b0 X = (A : ℝ) + (B : ℝ) * b0 ∧
      (D : ℝ) ^ K * evalBivar (PK K) q0 Y = (A : ℝ) + (B : ℝ) * q0 := by
  have hrec : ∀ N : ℕ, N ≤ K + 1 → ∃ A B : ℤ,
      (∑ m ∈ range N,
        (D : ℝ) ^ (K - m) * ((PK K).coeff m).eval₂ (Int.castRingHom ℝ) b0 * ((D : ℝ) * X) ^ m) =
        (A : ℝ) + (B : ℝ) * b0 ∧
      (∑ m ∈ range N,
        (D : ℝ) ^ (K - m) * ((PK K).coeff m).eval₂ (Int.castRingHom ℝ) q0 * ((D : ℝ) * Y) ^ m) =
        (A : ℝ) + (B : ℝ) * q0 := by
    intro N hN
    induction N with
    | zero => exact ⟨0, 0, by simp, by simp⟩
    | succ N ih =>
      rcases ih (by omega) with ⟨A₁, B₁, hb₁, hq₁⟩
      rcases exists_int_pair_poly_b0_q0 ((PK K).coeff N) with ⟨α₁, β₁, hp_b, hp_q⟩
      rcases exists_int_pair_linear_pow u v N with ⟨α₂, β₂, hx_b, hx_q⟩
      let c : ℤ := (D : ℤ) ^ (K - N)
      refine ⟨A₁ + c * (α₁ * α₂ - β₁ * β₂), B₁ + c * (α₁ * β₂ + β₁ * α₂ + 3 * β₁ * β₂), ?_, ?_⟩
      · rw [sum_range_succ, hb₁, hp_b, hX, hx_b]
        dsimp only [c]; push_cast
        linear_combination ((D : ℝ) ^ (K - N) * (β₁ : ℝ) * (β₂ : ℝ)) * b0_sq
      · rw [sum_range_succ, hq₁, hp_q, hY, hx_q]
        dsimp only [c]; push_cast
        linear_combination ((D : ℝ) ^ (K - N) * (β₁ : ℝ) * (β₂ : ℝ)) * q0_sq
  rcases hrec (K + 1) le_rfl with ⟨A, B, hb, hq⟩
  refine ⟨A, B, ?_, ?_⟩
  · rw [evalBivar_eq_sum, mul_sum]
    have hsub : range ((PK K).natDegree + 1) ⊆ range (K + 1) :=
      range_mono (Nat.succ_le_succ (PK_natDegree_le K))
    rw [sum_subset hsub]
    · rw [← hb]
      refine sum_congr rfl fun m hm => ?_
      have hm' : m ≤ K := Nat.lt_succ_iff.mp (mem_range.mp hm)
      rw [mul_pow, ← mul_assoc, mul_comm ((D : ℝ) ^ (K - m)), mul_assoc _ ((D : ℝ) ^ (K - m)),
        ← mul_assoc ((D : ℝ) ^ (K - m)), ← pow_add, Nat.sub_add_cancel hm']
      ring
    · intro m _ hm
      have hgt : (PK K).natDegree < m := by rw [mem_range] at hm; omega
      simp [coeff_eq_zero_of_natDegree_lt hgt]
  · rw [evalBivar_eq_sum, mul_sum]
    have hsub : range ((PK K).natDegree + 1) ⊆ range (K + 1) :=
      range_mono (Nat.succ_le_succ (PK_natDegree_le K))
    rw [sum_subset hsub]
    · rw [← hq]
      refine sum_congr rfl fun m hm => ?_
      have hm' : m ≤ K := Nat.lt_succ_iff.mp (mem_range.mp hm)
      rw [mul_pow, ← mul_assoc, mul_comm ((D : ℝ) ^ (K - m)), mul_assoc _ ((D : ℝ) ^ (K - m)),
        ← mul_assoc ((D : ℝ) ^ (K - m)), ← pow_add, Nat.sub_add_cancel hm']
      ring
    · intro m _ hm
      have hgt : (PK K).natDegree < m := by rw [mem_range] at hm; omega
      simp [coeff_eq_zero_of_natDegree_lt hgt]

private lemma log_le_eight_mul_eighth_root {x : ℝ} (hx : 1 ≤ x) :
    Real.log x ≤ 8 * sqrt (sqrt (sqrt x)) := by
  set u : ℝ := sqrt (sqrt (sqrt x))
  have hu_pos : 0 < u := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (by linarith)))
  have hu2 : u ^ 2 = sqrt (sqrt x) := Real.sq_sqrt (Real.sqrt_nonneg _)
  have hu4 : u ^ 4 = sqrt x := by
    calc u ^ 4 = (u ^ 2) ^ 2 := by ring
      _ = (sqrt (sqrt x)) ^ 2 := by rw [hu2]
      _ = sqrt x := Real.sq_sqrt (Real.sqrt_nonneg _)
  have hu8 : u ^ 8 = x := by
    calc u ^ 8 = (u ^ 4) ^ 2 := by ring
      _ = (sqrt x) ^ 2 := by rw [hu4]
      _ = x := Real.sq_sqrt (by linarith)
  have hlogu : Real.log u ≤ u := by linarith [Real.log_le_sub_one_of_pos hu_pos]
  rw [← hu8, Real.log_pow]
  push_cast
  linarith

/-- Main theorem: `xi0 ∉ ℚ(√5)`. -/
theorem h1_proof : OMA.R_aist_transcendence_sum_n_over_lucas_2n_R1.H1 := by
  intro a b hxi
  change xi0 = (a : ℝ) + (b : ℝ) * sqrt 5 at hxi
  let D : ℕ := a.den * b.den
  have hD_pos : 1 ≤ D := Nat.mul_pos a.pos b.pos
  have hD_posR : (0 : ℝ) < (D : ℝ) := by positivity
  let u : ℤ := a.num * (b.den : ℤ) - 3 * b.num * (a.den : ℤ)
  let v : ℤ := 2 * b.num * (a.den : ℤ)
  have hD_xi0 : (D : ℝ) * xi0 = (u : ℝ) + (v : ℝ) * b0 := by
    have ha : (a : ℝ) = (a.num : ℝ) / (a.den : ℝ) := Rat.cast_def a
    have hb : (b : ℝ) = (b.num : ℝ) / (b.den : ℝ) := Rat.cast_def b
    have hsqrt : sqrt 5 = 2 * b0 - 3 := by unfold b0; ring
    have ha_ne : (a.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt a.pos)
    have hb_ne : (b.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt b.pos)
    rw [hxi, ha, hb, hsqrt]
    dsimp only [D, u, v]
    push_cast
    field_simp [ha_ne, hb_ne]
    ring
  let Y : ℝ := ((u : ℝ) + (v : ℝ) * q0) / (D : ℝ)
  have hD_Y : (D : ℝ) * Y = (u : ℝ) + (v : ℝ) * q0 := mul_div_cancel₀ _ (ne_of_gt hD_posR)
  rcases abs_evalBivar_PK_b0_xi0_le with ⟨C1, hC1, hreal⟩
  rcases abs_evalBivar_PK_q0_le Y with ⟨C2, hC2, hconj⟩
  have hlogD : 0 ≤ Real.log (D : ℝ) := Real.log_nonneg (by exact_mod_cast hD_pos)
  set δ : ℝ := ((61 : ℝ) / 22050) * Real.log b0
  have hδ_pos : 0 < δ := mul_pos (by norm_num) (Real.log_pos b0_gt_one)
  set Ctot : ℝ := C1 + C2 + 2 * Real.log (D : ℝ)
  have hCtot_nn : 0 ≤ Ctot := by positivity
  let K₀ : ℕ := max 1 (Nat.ceil ((162 * Ctot / δ + 1) ^ 4) + 1)
  rcases exists_evalBivar_PK_b0_xi0_ne_zero K₀ with ⟨K, hK_ge, hPK_ne⟩
  have hK1_nat : 1 ≤ K := le_trans (le_max_left _ _) hK_ge
  have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK1_nat
  have hKpos : (0 : ℝ) < (K : ℝ) := by positivity
  -- Lower bound 1 ≤ D^(2K) * |P_K(b0, xi0)| * |P_K(q0, Y)| from quadratic norm integrality.
  rcases exists_int_pair_evalBivar_PK K D u v xi0 Y hD_xi0 hD_Y with ⟨A, B, hAb, hAq⟩
  have hnorm_prod : (D : ℝ) ^ (2 * K) * (evalBivar (PK K) b0 xi0 * evalBivar (PK K) q0 Y) =
      ((A ^ 2 + 3 * A * B + B ^ 2 : ℤ) : ℝ) := by
    have hmul : ((D : ℝ) ^ K * evalBivar (PK K) b0 xi0) * ((D : ℝ) ^ K * evalBivar (PK K) q0 Y) =
        ((A : ℝ) + (B : ℝ) * b0) * ((A : ℝ) + (B : ℝ) * q0) := by rw [hAb, hAq]
    have hlhs : ((D : ℝ) ^ K * evalBivar (PK K) b0 xi0) * ((D : ℝ) ^ K * evalBivar (PK K) q0 Y) =
        (D : ℝ) ^ (2 * K) * (evalBivar (PK K) b0 xi0 * evalBivar (PK K) q0 Y) := by
      rw [two_mul, pow_add]; ring
    have hrhs : ((A : ℝ) + (B : ℝ) * b0) * ((A : ℝ) + (B : ℝ) * q0) =
        ((A ^ 2 + 3 * A * B + B ^ 2 : ℤ) : ℝ) := by
      push_cast
      linear_combination (A : ℝ) * (B : ℝ) * b0_add_q0 + (B : ℝ) ^ 2 * b0_mul_q0
    linarith
  have hAb_ne : (A : ℝ) + (B : ℝ) * b0 ≠ 0 := by
    rw [← hAb]
    exact mul_ne_zero (pow_ne_zero _ (ne_of_gt hD_posR)) hPK_ne
  have hAq_ne : (A : ℝ) + (B : ℝ) * q0 ≠ 0 := by
    intro h0
    by_cases hB : B = 0
    · subst hB
      simp only [Int.cast_zero, zero_mul, add_zero] at h0 hAb_ne
      exact hAb_ne h0
    · have hq_rat : q0 = (((-A : ℤ) / (B : ℤ) : ℚ) : ℝ) := by
        push_cast
        have hB_ne : (B : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hB
        field_simp [hB_ne]
        linarith
      exact q0_ne_rat ((-A : ℤ) / (B : ℤ)) hq_rat
  have hint_ne : (A ^ 2 + 3 * A * B + B ^ 2 : ℤ) ≠ 0 := by
    intro h0
    have h0R : ((A ^ 2 + 3 * A * B + B ^ 2 : ℤ) : ℝ) = 0 := by exact_mod_cast h0
    have hprod : ((A : ℝ) + (B : ℝ) * b0) * ((A : ℝ) + (B : ℝ) * q0) = 0 := by
      push_cast at h0R
      linear_combination (A : ℝ) * (B : ℝ) * b0_add_q0 + (B : ℝ) ^ 2 * b0_mul_q0 + h0R
    exact mul_ne_zero hAb_ne hAq_ne hprod
  have hlow_one : (1 : ℝ) ≤ (D : ℝ) ^ (2 * K) * |evalBivar (PK K) b0 xi0| * |evalBivar (PK K) q0 Y| := by
    have h1 : (1 : ℤ) ≤ |A ^ 2 + 3 * A * B + B ^ 2| := Int.one_le_abs hint_ne
    have h1R : (1 : ℝ) ≤ |((A ^ 2 + 3 * A * B + B ^ 2 : ℤ) : ℝ)| := by exact_mod_cast h1
    rw [← hnorm_prod, abs_mul, abs_mul, abs_pow, abs_of_pos hD_posR, ← mul_assoc] at h1R
    exact h1R
  -- Upper bound from Sections 4 & 5.
  have hlog2K : 0 ≤ Real.log (2 * (K : ℝ)) := Real.log_nonneg (by linarith)
  have hsqrtK : 1 ≤ sqrt (K : ℝ) := by rw [Real.one_le_sqrt]; exact hK1
  have hD_exp : (D : ℝ) ^ (2 * K) = Real.exp (2 * Real.log (D : ℝ) * (K : ℝ)) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos hD_posR]
    congr 1; push_cast; ring
  have hup_exp : (D : ℝ) ^ (2 * K) * |evalBivar (PK K) b0 xi0| * |evalBivar (PK K) q0 Y| ≤
      Real.exp (-δ * (K : ℝ) ^ 3 +
        Ctot * (K : ℝ) ^ 2 * sqrt (K : ℝ) * (Real.log (2 * (K : ℝ)) + 1) ^ 2) := by
    have h1 := hreal K hK1_nat
    have h2 := hconj K hK1_nat
    have hprod := mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
    have hprod2 := mul_le_mul_of_nonneg_left hprod (pow_nonneg (le_of_lt hD_posR) (2 * K))
    rw [← mul_assoc] at hprod2
    refine le_trans hprod2 ?_
    rw [hD_exp, ← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hfac1 : 1 ≤ sqrt (K : ℝ) * (Real.log (2 * (K : ℝ)) + 1) :=
      one_le_mul_of_one_le_of_one_le hsqrtK (by linarith)
    have hfac2 : 1 ≤ (K : ℝ) * sqrt (K : ℝ) * (Real.log (2 * (K : ℝ)) + 1) ^ 2 := by
      have ha : 1 ≤ (Real.log (2 * (K : ℝ)) + 1) ^ 2 := one_le_pow₀ (by linarith)
      have hb : 1 ≤ (K : ℝ) * sqrt (K : ℝ) := one_le_mul_of_one_le_of_one_le hK1 hsqrtK
      exact one_le_mul_of_one_le_of_one_le hb ha
    have hterm_D : 2 * Real.log (D : ℝ) * (K : ℝ) ≤
        2 * Real.log (D : ℝ) * (K : ℝ) ^ 2 * sqrt (K : ℝ) * (Real.log (2 * (K : ℝ)) + 1) ^ 2 := by
      have hnn : 0 ≤ 2 * Real.log (D : ℝ) * (K : ℝ) := by positivity
      calc 2 * Real.log (D : ℝ) * (K : ℝ)
          ≤ (2 * Real.log (D : ℝ) * (K : ℝ)) * ((K : ℝ) * sqrt (K : ℝ) * (Real.log (2 * (K : ℝ)) + 1) ^ 2) :=
            le_mul_of_one_le_right hnn hfac2
        _ = 2 * Real.log (D : ℝ) * (K : ℝ) ^ 2 * sqrt (K : ℝ) * (Real.log (2 * (K : ℝ)) + 1) ^ 2 := by ring
    have hterm_C1 : C1 * (K : ℝ) ^ 2 * (Real.log (2 * (K : ℝ)) + 1) ≤
        C1 * (K : ℝ) ^ 2 * sqrt (K : ℝ) * (Real.log (2 * (K : ℝ)) + 1) ^ 2 := by
      have hnn : 0 ≤ C1 * (K : ℝ) ^ 2 * (Real.log (2 * (K : ℝ)) + 1) := by positivity
      calc C1 * (K : ℝ) ^ 2 * (Real.log (2 * (K : ℝ)) + 1)
          ≤ (C1 * (K : ℝ) ^ 2 * (Real.log (2 * (K : ℝ)) + 1)) * (sqrt (K : ℝ) * (Real.log (2 * (K : ℝ)) + 1)) :=
            le_mul_of_one_le_right hnn hfac1
        _ = C1 * (K : ℝ) ^ 2 * sqrt (K : ℝ) * (Real.log (2 * (K : ℝ)) + 1) ^ 2 := by ring
    have hsum : Ctot * (K : ℝ) ^ 2 * sqrt (K : ℝ) * (Real.log (2 * (K : ℝ)) + 1) ^ 2 =
        C1 * (K : ℝ) ^ 2 * sqrt (K : ℝ) * (Real.log (2 * (K : ℝ)) + 1) ^ 2 +
        C2 * (K : ℝ) ^ 2 * sqrt (K : ℝ) * (Real.log (2 * (K : ℝ)) + 1) ^ 2 +
        2 * Real.log (D : ℝ) * (K : ℝ) ^ 2 * sqrt (K : ℝ) * (Real.log (2 * (K : ℝ)) + 1) ^ 2 := by
      dsimp only [Ctot]; ring
    have hδ_eq : -δ * (K : ℝ) ^ 3 = -((61 : ℝ) / 22050) * Real.log b0 * (K : ℝ) ^ 3 := by
      dsimp only [δ]; ring
    linarith
  have hexp_nonneg : 0 ≤ -δ * (K : ℝ) ^ 3 +
      Ctot * (K : ℝ) ^ 2 * sqrt (K : ℝ) * (Real.log (2 * (K : ℝ)) + 1) ^ 2 := by
    have h1 : Real.exp 0 ≤ Real.exp (-δ * (K : ℝ) ^ 3 +
        Ctot * (K : ℝ) ^ 2 * sqrt (K : ℝ) * (Real.log (2 * (K : ℝ)) + 1) ^ 2) := by
      rw [Real.exp_zero]
      exact le_trans hlow_one hup_exp
    exact Real.exp_le_exp.mp h1
  -- Asymptotic contradiction using s = K^(1/4).
  set s : ℝ := sqrt (sqrt (K : ℝ))
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hKpos)
  have hs2 : s ^ 2 = sqrt (K : ℝ) := Real.sq_sqrt (Real.sqrt_nonneg _)
  have hs4 : s ^ 4 = (K : ℝ) := by
    calc s ^ 4 = (s ^ 2) ^ 2 := by ring
      _ = (sqrt (K : ℝ)) ^ 2 := by rw [hs2]
      _ = (K : ℝ) := Real.sq_sqrt (by linarith)
  have hlog_bound : (Real.log (2 * (K : ℝ)) + 1) ^ 2 ≤ 162 * s := by
    set u : ℝ := sqrt (sqrt (sqrt (2 * (K : ℝ))))
    have hu1 : 1 ≤ u := by
      rw [Real.one_le_sqrt, Real.one_le_sqrt, Real.one_le_sqrt]; linarith
    have hlu : Real.log (2 * (K : ℝ)) + 1 ≤ 9 * u := by
      linarith [log_le_eight_mul_eighth_root (by linarith : (1 : ℝ) ≤ 2 * (K : ℝ))]
    have hu2 : u ^ 2 = sqrt (sqrt (2 * (K : ℝ))) := Real.sq_sqrt (Real.sqrt_nonneg _)
    have hsq2 : sqrt (sqrt (2 * (K : ℝ))) ≤ 2 * s := by
      have h2 : sqrt (2 * (K : ℝ)) ≤ 4 * sqrt (K : ℝ) := by
        rw [Real.sqrt_mul (by norm_num)]
        have hrt2 : sqrt 2 ≤ 4 := by
          rw [Real.sqrt_le_iff]; norm_num
        exact mul_le_mul_of_nonneg_right hrt2 (Real.sqrt_nonneg _)
      calc sqrt (sqrt (2 * (K : ℝ)))
          ≤ sqrt (4 * sqrt (K : ℝ)) := Real.sqrt_le_sqrt h2
        _ = sqrt 4 * sqrt (sqrt (K : ℝ)) := Real.sqrt_mul (by norm_num) _
        _ = 2 * s := by
            have h4 : sqrt 4 = 2 := by
              rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
            rw [h4]
    calc (Real.log (2 * (K : ℝ)) + 1) ^ 2 ≤ (9 * u) ^ 2 :=
          pow_le_pow_left₀ (by linarith) hlu 2
      _ = 81 * u ^ 2 := by ring
      _ = 81 * sqrt (sqrt (2 * (K : ℝ))) := by rw [hu2]
      _ ≤ 81 * (2 * s) := mul_le_mul_of_nonneg_left hsq2 (by norm_num)
      _ = 162 * s := by ring
  have hs_ineq : δ * s ^ 12 ≤ 162 * Ctot * s ^ 11 := by
    have h1 : δ * (K : ℝ) ^ 3 ≤
        Ctot * (K : ℝ) ^ 2 * sqrt (K : ℝ) * (162 * s) := by
      have hmul := mul_le_mul_of_nonneg_left hlog_bound
        (by positivity : 0 ≤ Ctot * (K : ℝ) ^ 2 * sqrt (K : ℝ))
      linarith
    have hk3 : (K : ℝ) ^ 3 = s ^ 12 := by rw [← hs4]; ring
    have hk2 : (K : ℝ) ^ 2 * sqrt (K : ℝ) * (162 * s) = 162 * s ^ 11 := by
      rw [← hs2, ← hs4]; ring
    rw [hk3, mul_assoc Ctot, mul_assoc Ctot, hk2] at h1
    linarith
  have hs_le : δ * s ≤ 162 * Ctot := by
    have hs11 : 0 < s ^ 11 := pow_pos hs_pos 11
    have h1 : (δ * s) * s ^ 11 ≤ (162 * Ctot) * s ^ 11 := by
      calc (δ * s) * s ^ 11 = δ * s ^ 12 := by ring
        _ ≤ 162 * Ctot * s ^ 11 := hs_ineq
    exact le_of_mul_le_mul_right h1 hs11
  have hs_gt : 162 * Ctot / δ + 1 < s := by
    have hK_gt : (162 * Ctot / δ + 1) ^ 4 < (K : ℝ) := by
      have h1 : Nat.ceil ((162 * Ctot / δ + 1) ^ 4) + 1 ≤ K := le_trans (le_max_right _ _) hK_ge
      have h2 : (Nat.ceil ((162 * Ctot / δ + 1) ^ 4) : ℝ) + 1 ≤ (K : ℝ) := by exact_mod_cast h1
      linarith [Nat.le_ceil ((162 * Ctot / δ + 1) ^ 4)]
    rw [← hs4] at hK_gt
    by_contra hle
    push Not at hle
    have hpow : s ^ 4 ≤ (162 * Ctot / δ + 1) ^ 4 := pow_le_pow_left₀ (le_of_lt hs_pos) hle 4
    linarith
  have hs_mul : 162 * Ctot + δ < δ * s := by
    have h1 := mul_lt_mul_of_pos_left hs_gt hδ_pos
    have h2 : δ * (162 * Ctot / δ + 1) = 162 * Ctot + δ := by
      field_simp [ne_of_gt hδ_pos]
    linarith
  linarith

end OMA.P_aist_transcendence_sum_n_over_lucas_2n_R1_H1

theorem OMA.solution : OMA.R_aist_transcendence_sum_n_over_lucas_2n_R1.H1 :=
  OMA.P_aist_transcendence_sum_n_over_lucas_2n_R1_H1.h1_proof
