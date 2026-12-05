import OMAStatements.S_arxiv_2211_09209

/-!
# Disproof of Conjecture A of arXiv:2211.09209

Refutes `OMA.S_arxiv_2211_09209.main` (`OMA.disproof`) using Example 1.1 of Ash and Catoiu
(arXiv:2209.04095) at order `n = 2` with nodes `![2, 4, 8]` and weights `![1/6, -1/4, 1/12]`.
Since `1 ∉ {2, 4, 8}`, these nodes are not Gaussian, yet two geometric telescoping sums from
`r(t) = f(x + t) - c₀ - c₁ t - (L/2) t^2` and `d(t) = r(2t) - 2 r(t)` prove that `PeanoDiff 1 f x`
and `GenRiemannDiff exA f x` imply `PeanoDiff 2 f x`.
-/

open Filter
open OMA.S_arxiv_2211_09209

private noncomputable def exA : GRData 2 where
  weights := ![1 / 6, -1 / 4, 1 / 12]
  nodes := ![2, 4, 8]
  weights_ne_zero := by
    intro k
    fin_cases k <;> norm_num
  nodes_inj := by
    intro a b h
    fin_cases a <;> fin_cases b <;> try rfl
    all_goals norm_num at h
  vandermonde := by
    intro j
    fin_cases j <;> simp [Fin.sum_univ_three] <;> norm_num

private lemma not_gaussian_exA : ¬ IsGaussianNodes 2 (Set.range exA.nodes) := by
  rintro ⟨q, _, _, _, h | h⟩
  · have h1 : (1 : ℝ) ∈ Set.range exA.nodes := by
      rw [h]
      right
      exact ⟨0, Set.mem_univ _, pow_zero q⟩
    rcases h1 with ⟨k, hk⟩
    fin_cases k <;> simp [exA] at hk
  · have h1 : (1 : ℝ) ∈ Set.range exA.nodes := by
      rw [h]
      exact ⟨0, Set.mem_univ _, pow_zero q⟩
    rcases h1 with ⟨k, hk⟩
    fin_cases k <;> simp [exA] at hk

private lemma sum_half_pow_le (N : ℕ) : ∑ j ∈ Finset.range N, ((1 / 2 : ℝ) ^ j) ≤ 2 := by
  have htel : ∑ j ∈ Finset.range N, (2 * (1 / 2 : ℝ) ^ j - 2 * (1 / 2 : ℝ) ^ (j + 1)) =
      2 - 2 * (1 / 2 : ℝ) ^ N := by
    rw [Finset.sum_range_sub' (fun j => 2 * (1 / 2 : ℝ) ^ j) N]
    simp
  have hterm : ∑ j ∈ Finset.range N, (2 * (1 / 2 : ℝ) ^ j - 2 * (1 / 2 : ℝ) ^ (j + 1)) =
      ∑ j ∈ Finset.range N, ((1 / 2 : ℝ) ^ j) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [pow_succ']
    ring
  rw [hterm] at htel
  linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) N]

private lemma sum_quarter_pow_le (N : ℕ) : ∑ j ∈ Finset.range N, ((1 / 4 : ℝ) ^ j) ≤ 4 / 3 := by
  have htel : ∑ j ∈ Finset.range N, (4 * (1 / 4 : ℝ) ^ j - 4 * (1 / 4 : ℝ) ^ (j + 1)) =
      4 - 4 * (1 / 4 : ℝ) ^ N := by
    rw [Finset.sum_range_sub' (fun j => 4 * (1 / 4 : ℝ) ^ j) N]
    simp
  have hterm : ∑ j ∈ Finset.range N, (4 * (1 / 4 : ℝ) ^ j - 4 * (1 / 4 : ℝ) ^ (j + 1)) =
      3 * ∑ j ∈ Finset.range N, ((1 / 4 : ℝ) ^ j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [pow_succ']
    ring
  rw [hterm] at htel
  linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4) N]

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2211_09209.main) := by
  intro hmain
  have h1 := hmain.1 2 (by norm_num) exA not_gaussian_exA
  apply h1
  intro f x hpeano1 hgrd
  rcases hpeano1 with ⟨c, hc0, hc_lim⟩
  rcases hgrd with ⟨L, hL⟩
  let c0 : ℝ := c 0
  let c1 : ℝ := c 1
  let r : ℝ → ℝ := fun t => f (x + t) - c0 - c1 * t - (L / 2) * t ^ 2
  let d : ℝ → ℝ := fun t => r (2 * t) - 2 * r t
  have hr_o1 : ∀ η > 0, ∃ δ > 0, ∀ t : ℝ, |t| < δ → |r t| ≤ η * |t| := by
    intro η hη
    obtain ⟨δ₁, hδ₁, hδ₁_bd⟩ := hc_lim (η / 2) (by positivity)
    let δ₂ : ℝ := η / (2 * (|L / 2| + 1))
    have hδ₂ : 0 < δ₂ := div_pos hη (by positivity)
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun t ht => ?_⟩
    have ht1 : |t| < δ₁ := lt_of_lt_of_le ht (min_le_left _ _)
    have ht2 : |t| < δ₂ := lt_of_lt_of_le ht (min_le_right _ _)
    have hpeano_bd := hδ₁_bd t ht1
    have hsum_c : ∑ k : Fin 2, c k * t ^ (k : ℕ) / (Nat.factorial k : ℝ) = c0 + c1 * t := by
      simp [Fin.sum_univ_two, c0, c1]
    rw [hsum_c] at hpeano_bd
    have hpeano_bd' : |f (x + t) - c0 - c1 * t| ≤ (η / 2) * |t| := by
      simpa [sub_sub, pow_one] using hpeano_bd
    have hL_bd : |(L / 2) * t ^ 2| ≤ (η / 2) * |t| := by
      rw [abs_mul, abs_pow]
      have h_mul : |L / 2| * |t| ≤ η / 2 := by
        have hlt : |t| * (|L / 2| + 1) < η / 2 := by
          have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * (|L / 2| + 1))).mp ht2
          linarith
        nlinarith [abs_nonneg t, abs_nonneg (L / 2)]
      calc |L / 2| * |t| ^ 2 = (|L / 2| * |t|) * |t| := by ring
        _ ≤ (η / 2) * |t| := mul_le_mul_of_nonneg_right h_mul (abs_nonneg t)
    calc |r t| = |(f (x + t) - c0 - c1 * t) - (L / 2) * t ^ 2| := rfl
      _ ≤ |f (x + t) - c0 - c1 * t| + |(L / 2) * t ^ 2| := abs_sub _ _
      _ ≤ (η / 2) * |t| + (η / 2) * |t| := add_le_add hpeano_bd' hL_bd
      _ = η * |t| := by ring
  have hr_tendsto : ∀ t : ℝ, Tendsto (fun N : ℕ => (2 : ℝ) ^ N * r (t / 2 ^ N)) atTop (nhds 0) := by
    intro t
    rw [Metric.tendsto_atTop]
    intro η hη
    obtain ⟨δ, hδ, hr_bd⟩ := hr_o1 (η / (2 * (|t| + 1))) (by positivity)
    have hpow : Tendsto (fun N : ℕ => (1 / 2 : ℝ) ^ N) atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    rw [Metric.tendsto_atTop] at hpow
    obtain ⟨N₀, hN₀⟩ := hpow (δ / (|t| + 1)) (by positivity)
    refine ⟨N₀, fun N hN => ?_⟩
    have hpow_lt : (1 / 2 : ℝ) ^ N < δ / (|t| + 1) := by
      have h1 := hN₀ N hN
      simpa [Real.dist_eq, abs_of_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) N)] using h1
    have h2N : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
    have ht_lt : |t / (2 : ℝ) ^ N| < δ := by
      rw [abs_div, abs_of_pos h2N, div_eq_mul_inv, ← one_div, ← one_div_pow]
      have hmul : |t| * (1 / 2 : ℝ) ^ N ≤ (|t| + 1) * (1 / 2 : ℝ) ^ N :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have hmul2 : (|t| + 1) * (1 / 2 : ℝ) ^ N < (|t| + 1) * (δ / (|t| + 1)) :=
        mul_lt_mul_of_pos_left hpow_lt (by positivity)
      have hne : |t| + 1 ≠ 0 := by positivity
      have hsimp : (|t| + 1) * (δ / (|t| + 1)) = δ := by field_simp
      linarith
    have h_abs := hr_bd (t / (2 : ℝ) ^ N) ht_lt
    rw [Real.dist_eq, sub_zero, abs_mul, abs_of_pos h2N]
    calc (2 : ℝ) ^ N * |r (t / (2 : ℝ) ^ N)|
        ≤ (2 : ℝ) ^ N * (η / (2 * (|t| + 1)) * |t / (2 : ℝ) ^ N|) :=
            mul_le_mul_of_nonneg_left h_abs h2N.le
      _ = η / (2 * (|t| + 1)) * |t| := by
            rw [abs_div, abs_of_pos h2N]
            have h2N_ne : (2 : ℝ) ^ N ≠ 0 := h2N.ne'
            field_simp
      _ ≤ η / 2 := by
            rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
            nlinarith [hη]
      _ < η := half_lt_self hη
  have hr_lim0 : ∀ u : ℝ, Tendsto (fun N : ℕ => r (u / 2 ^ N)) atTop (nhds 0) := by
    intro u
    have hmul := (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)).mul (hr_tendsto u)
    rw [zero_mul] at hmul
    refine hmul.congr fun N => ?_
    have h12 : (1 / 2 : ℝ) ^ N * (2 : ℝ) ^ N = 1 := by
      rw [← mul_pow]
      norm_num
    rw [← mul_assoc, h12, one_mul]
  have hd_tendsto : ∀ t : ℝ, Tendsto (fun N : ℕ => d (t / 2 ^ N)) atTop (nhds 0) := by
    intro t
    have h_eq : (fun N : ℕ => d (t / 2 ^ N)) =
        fun N : ℕ => r ((2 * t) / 2 ^ N) - 2 * r (t / 2 ^ N) := by
      ext N
      dsimp [d]
      rw [mul_div_assoc']
    rw [h_eq]
    simpa using (hr_lim0 (2 * t)).sub ((hr_lim0 t).const_mul 2)
  have hdiff_id : ∀ h : ℝ,
      d (4 * h) - d (2 * h) =
        12 * ((∑ k : Fin 3, exA.weights k * f (x + exA.nodes k * h)) - L * h ^ 2) := by
    intro h
    dsimp [d, r]
    simp [Fin.sum_univ_three, exA]
    have h4 : (2 : ℝ) * (4 * h) = 8 * h := by ring
    have h2 : (2 : ℝ) * (2 * h) = 4 * h := by ring
    rw [h4, h2]
    ring
  refine ⟨![c 0, c 1, L], hc0, fun ε hε => ?_⟩
  rw [Metric.tendsto_nhdsWithin_nhds] at hL
  obtain ⟨δ₁, hδ₁, hL_bd⟩ := hL (ε / 48) (by positivity)
  refine ⟨2 * δ₁, by positivity, fun t ht => ?_⟩
  have h_step : ∀ s : ℝ, s ≠ 0 → |s| < 2 * δ₁ → |d (2 * s) - d s| ≤ (ε / 16) * s ^ 2 := by
    intro s hs0 hs_lt
    let h : ℝ := s / 2
    have hh0 : h ≠ 0 := by dsimp [h]; exact div_ne_zero hs0 (by norm_num)
    have hh_lt : dist h 0 < δ₁ := by
      rw [Real.dist_eq, sub_zero]
      dsimp [h]
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    have hL_ineq := hL_bd hh0 hh_lt
    rw [Real.dist_eq] at hL_ineq
    have hh2_pos : 0 < h ^ 2 := sq_pos_of_ne_zero hh0
    have hmul := mul_le_mul_of_nonneg_right hL_ineq.le hh2_pos.le
    have h_abs_eq : |(∑ k : Fin 3, exA.weights k * f (x + exA.nodes k * h)) / h ^ 2 - L| * h ^ 2 =
        |(∑ k : Fin 3, exA.weights k * f (x + exA.nodes k * h)) - L * h ^ 2| := by
      calc |(∑ k : Fin 3, exA.weights k * f (x + exA.nodes k * h)) / h ^ 2 - L| * h ^ 2
          = |(∑ k : Fin 3, exA.weights k * f (x + exA.nodes k * h)) / h ^ 2 - L| * |h ^ 2| := by
              rw [abs_of_pos hh2_pos]
        _ = |((∑ k : Fin 3, exA.weights k * f (x + exA.nodes k * h)) / h ^ 2 - L) * h ^ 2| := by
              rw [← abs_mul]
        _ = |(∑ k : Fin 3, exA.weights k * f (x + exA.nodes k * h)) - L * h ^ 2| := by
              rw [sub_mul, div_mul_cancel₀ _ hh2_pos.ne']
    rw [h_abs_eq] at hmul
    have hid : d (2 * s) - d s =
        12 * ((∑ k : Fin 3, exA.weights k * f (x + exA.nodes k * h)) - L * h ^ 2) := by
      have hs2 : 4 * h = 2 * s := by dsimp [h]; ring
      have hs1 : 2 * h = s := by dsimp [h]; ring
      rw [← hs2, ← hs1]
      exact hdiff_id h
    rw [hid, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 12)]
    calc 12 * |(∑ k : Fin 3, exA.weights k * f (x + exA.nodes k * h)) - L * h ^ 2|
        ≤ 12 * ((ε / 48) * h ^ 2) := mul_le_mul_of_nonneg_left hmul (by norm_num)
      _ = (ε / 16) * s ^ 2 := by dsimp [h]; ring
  have hd_bound : ∀ t' : ℝ, |t'| < 2 * δ₁ → |d t'| ≤ (ε / 48) * t' ^ 2 := by
    intro t' ht'
    by_cases ht'0 : t' = 0
    · subst ht'0
      dsimp [d, r, c0]
      rw [hc0]
      simp
    have hN_le : ∀ N : ℕ, |d t' - d (t' / 2 ^ N)| ≤ (ε / 48) * t' ^ 2 := by
      intro N
      have htel : d t' - d (t' / 2 ^ N) =
          ∑ j ∈ Finset.range N, (d (t' / 2 ^ j) - d (t' / 2 ^ (j + 1))) := by
        simpa only [pow_zero, div_one] using
          (Finset.sum_range_sub' (fun j => d (t' / 2 ^ j)) N).symm
      rw [htel]
      have htri : |∑ j ∈ Finset.range N, (d (t' / 2 ^ j) - d (t' / 2 ^ (j + 1)))| ≤
          ∑ j ∈ Finset.range N, |d (t' / 2 ^ j) - d (t' / 2 ^ (j + 1))| :=
        Finset.abs_sum_le_sum_abs _ _
      have hsum_bd : ∑ j ∈ Finset.range N, |d (t' / 2 ^ j) - d (t' / 2 ^ (j + 1))| ≤
          ∑ j ∈ Finset.range N, ((ε / 64) * t' ^ 2) * (1 / 4 : ℝ) ^ j := by
        refine Finset.sum_le_sum fun j _ => ?_
        let s : ℝ := t' / 2 ^ (j + 1)
        have hs0 : s ≠ 0 := div_ne_zero ht'0 (pow_ne_zero _ (by norm_num))
        have hs_lt : |s| < 2 * δ₁ := by
          dsimp [s]
          rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (j + 1))]
          have hpow1 : (1 : ℝ) ≤ (2 : ℝ) ^ (j + 1) := by exact_mod_cast Nat.one_le_two_pow
          calc |t'| / (2 : ℝ) ^ (j + 1) ≤ |t'| / 1 :=
                div_le_div_of_nonneg_left (abs_nonneg _) zero_lt_one hpow1
            _ = |t'| := div_one _
            _ < 2 * δ₁ := ht'
        have h2s : 2 * s = t' / 2 ^ j := by
          dsimp [s]
          rw [pow_succ']
          have h2j : (2 : ℝ) ^ j ≠ 0 := by positivity
          field_simp
        have hst := h_step s hs0 hs_lt
        rw [h2s] at hst
        calc |d (t' / 2 ^ j) - d s|
            ≤ (ε / 16) * s ^ 2 := hst
          _ = ((ε / 64) * t' ^ 2) * (1 / 4 : ℝ) ^ j := by
              dsimp [s]
              rw [div_pow, ← pow_mul, mul_comm (j + 1) 2, pow_mul]
              have h2sq : ((2 : ℝ) ^ 2) ^ (j + 1) = 4 * (4 : ℝ) ^ j := by
                have h4 : (2 : ℝ) ^ 2 = 4 := by norm_num
                rw [h4, pow_succ']
              have h14 : (1 / 4 : ℝ) ^ j = 1 / (4 : ℝ) ^ j := one_div_pow _ _
              rw [h2sq, h14]
              have h4j : (4 : ℝ) ^ j ≠ 0 := by positivity
              field_simp
              ring
      have hgeom : ∑ j ∈ Finset.range N, ((ε / 64) * t' ^ 2) * (1 / 4 : ℝ) ^ j ≤
          (ε / 48) * t' ^ 2 := by
        rw [← Finset.mul_sum]
        calc ((ε / 64) * t' ^ 2) * ∑ j ∈ Finset.range N, (1 / 4 : ℝ) ^ j
            ≤ ((ε / 64) * t' ^ 2) * (4 / 3) :=
                mul_le_mul_of_nonneg_left (sum_quarter_pow_le N) (by positivity)
          _ = (ε / 48) * t' ^ 2 := by ring
      exact htri.trans (hsum_bd.trans hgeom)
    have htend : Tendsto (fun N : ℕ => |d t' - d (t' / 2 ^ N)|) atTop (nhds |d t'|) := by
      have h := (tendsto_const_nhds (x := d t')).sub (hd_tendsto t')
      rw [sub_zero] at h
      exact h.abs
    exact le_of_tendsto htend (Eventually.of_forall hN_le)
  have hr_bound : |r t| ≤ ε * |t| ^ 2 := by
    by_cases ht0 : t = 0
    · subst ht0
      dsimp [r, c0]
      rw [hc0]
      simp
    have hN_le : ∀ N : ℕ, |r t - (2 : ℝ) ^ N * r (t / 2 ^ N)| ≤ (ε / 96) * t ^ 2 := by
      intro N
      have htel : r t - (2 : ℝ) ^ N * r (t / 2 ^ N) =
          ∑ j ∈ Finset.range N, ((2 : ℝ) ^ j * r (t / 2 ^ j) - (2 : ℝ) ^ (j + 1) * r (t / 2 ^ (j + 1))) := by
        simpa only [pow_zero, div_one, one_mul] using
          (Finset.sum_range_sub' (fun j => (2 : ℝ) ^ j * r (t / 2 ^ j)) N).symm
      have hterm : ∑ j ∈ Finset.range N,
          ((2 : ℝ) ^ j * r (t / 2 ^ j) - (2 : ℝ) ^ (j + 1) * r (t / 2 ^ (j + 1))) =
          ∑ j ∈ Finset.range N, ((2 : ℝ) ^ j * d (t / 2 ^ (j + 1))) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        have heq : 2 * (t / 2 ^ (j + 1)) = t / 2 ^ j := by rw [pow_succ']; field_simp
        dsimp [d]
        rw [heq, pow_succ']
        ring
      rw [htel, hterm]
      have htri : |∑ j ∈ Finset.range N, ((2 : ℝ) ^ j * d (t / 2 ^ (j + 1)))| ≤
          ∑ j ∈ Finset.range N, |(2 : ℝ) ^ j * d (t / 2 ^ (j + 1))| :=
        Finset.abs_sum_le_sum_abs _ _
      have hsum_bd : ∑ j ∈ Finset.range N, |(2 : ℝ) ^ j * d (t / 2 ^ (j + 1))| ≤
          ∑ j ∈ Finset.range N, ((ε / 192) * t ^ 2) * (1 / 2 : ℝ) ^ j := by
        refine Finset.sum_le_sum fun j _ => ?_
        have hj_lt : |t / 2 ^ (j + 1)| < 2 * δ₁ := by
          rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (j + 1))]
          have hpow1 : (1 : ℝ) ≤ (2 : ℝ) ^ (j + 1) := by exact_mod_cast Nat.one_le_two_pow
          calc |t| / (2 : ℝ) ^ (j + 1) ≤ |t| / 1 :=
                div_le_div_of_nonneg_left (abs_nonneg _) zero_lt_one hpow1
            _ = |t| := div_one _
            _ < 2 * δ₁ := ht
        have hdb := hd_bound (t / 2 ^ (j + 1)) hj_lt
        rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ j)]
        calc (2 : ℝ) ^ j * |d (t / 2 ^ (j + 1))|
            ≤ (2 : ℝ) ^ j * ((ε / 48) * (t / 2 ^ (j + 1)) ^ 2) :=
                mul_le_mul_of_nonneg_left hdb (by positivity)
          _ = ((ε / 192) * t ^ 2) * (1 / 2 : ℝ) ^ j := by
              rw [div_pow, pow_succ' (2 : ℝ) j, one_div_pow]
              have h2j : (2 : ℝ) ^ j ≠ 0 := by positivity
              field_simp
              ring
      have hgeom : ∑ j ∈ Finset.range N, ((ε / 192) * t ^ 2) * (1 / 2 : ℝ) ^ j ≤
          (ε / 96) * t ^ 2 := by
        rw [← Finset.mul_sum]
        calc ((ε / 192) * t ^ 2) * ∑ j ∈ Finset.range N, (1 / 2 : ℝ) ^ j
            ≤ ((ε / 192) * t ^ 2) * 2 :=
                mul_le_mul_of_nonneg_left (sum_half_pow_le N) (by positivity)
          _ = (ε / 96) * t ^ 2 := by ring
      exact htri.trans (hsum_bd.trans hgeom)
    have htend : Tendsto (fun N : ℕ => |r t - (2 : ℝ) ^ N * r (t / 2 ^ N)|) atTop (nhds |r t|) := by
      have h := (tendsto_const_nhds (x := r t)).sub (hr_tendsto t)
      rw [sub_zero] at h
      exact h.abs
    have h96 := le_of_tendsto htend (Eventually.of_forall hN_le)
    rw [sq_abs]
    nlinarith [sq_nonneg t]
  have hsum3 : ∑ k : Fin 3, ![c 0, c 1, L] k * t ^ (k : ℕ) / (Nat.factorial k : ℝ) =
      c0 + c1 * t + (L / 2) * t ^ 2 := by
    simp [Fin.sum_univ_three, c0, c1]
    ring
  rw [hsum3]
  simpa [r, sub_sub] using hr_bound
