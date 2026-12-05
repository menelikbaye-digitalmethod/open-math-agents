import OMAStatements.S_mo_492309

namespace MO492309Proof

open MeasureTheory Set Filter Topology OMA.S_mo_492309

/-! ### Part 1: Single-scale 1-Lipschitz bump `g` and multi-scale sum `f` -/

private abbrev P : ℝ := 10000000
private abbrev B : ℝ := 1000

private noncomputable def hy (y : ℝ) : ℝ := max 0 (1 / 2 - |y - 3 / 2|)

private lemma hy_nonneg (y : ℝ) : 0 ≤ hy y := le_max_left _ _

private lemma hy_le_half (y : ℝ) : hy y ≤ 1 / 2 := by
  unfold hy
  exact max_le (by norm_num) (by linarith [abs_nonneg (y - 3 / 2)])

private lemma hy_eq_zero_of_not_strip {y : ℝ} (h : ¬ (1 < y ∧ y < 2)) : hy y = 0 := by
  unfold hy
  apply max_eq_left
  rcases le_or_gt y 1 with h1 | h1
  · have : |y - 3 / 2| = 3 / 2 - y := by rw [abs_of_nonpos (by linarith)]; ring
    linarith
  · have h2 : 2 ≤ y := not_lt.mp (fun hlt => h ⟨h1, hlt⟩)
    have : |y - 3 / 2| = y - 3 / 2 := abs_of_nonneg (by linarith)
    linarith

private lemma hy_ge_quarter {y : ℝ} (h1 : 5 / 4 ≤ y) (h2 : y ≤ 7 / 4) : 1 / 4 ≤ hy y := by
  unfold hy
  apply le_max_of_le_right
  have : |y - 3 / 2| ≤ 1 / 4 := abs_le.mpr ⟨by linarith, by linarith⟩
  linarith

private lemma hy_lip (y₁ y₂ : ℝ) : |hy y₁ - hy y₂| ≤ |y₁ - y₂| := by
  unfold hy
  calc |max 0 (1 / 2 - |y₁ - 3 / 2|) - max 0 (1 / 2 - |y₂ - 3 / 2|)|
      ≤ |(1 / 2 - |y₁ - 3 / 2|) - (1 / 2 - |y₂ - 3 / 2|)| := by
          rw [max_comm 0, max_comm 0]; exact abs_max_sub_max_le_abs _ _ _
    _ = abs (|y₂ - 3 / 2| - |y₁ - 3 / 2|) := by congr 1; ring
    _ ≤ |(y₂ - 3 / 2) - (y₁ - 3 / 2)| := abs_abs_sub_abs_le_abs_sub _ _
    _ = |y₁ - y₂| := by rw [show (y₂ - 3 / 2) - (y₁ - 3 / 2) = -(y₁ - y₂) by ring, abs_neg]

private lemma hy_le_dist_bdry {y : ℝ} (h1 : 1 < y) (h2 : y < 2) :
    hy y ≤ y - 1 ∧ hy y ≤ 2 - y := by
  unfold hy
  constructor
  · apply max_le (by linarith)
    have : -(y - 3 / 2) ≤ |y - 3 / 2| := neg_le_abs _
    linarith
  · apply max_le (by linarith)
    have : y - 3 / 2 ≤ |y - 3 / 2| := le_abs_self _
    linarith

private noncomputable def hx (x : ℝ) : ℝ :=
  max 0 (1 - |x - P * (round (x / P) : ℝ)|)

private lemma round_eq_of_abs_sub_lt_half {t : ℝ} {n : ℤ} (h : |t - (n : ℝ)| < 1 / 2) :
    round t = n := by
  by_contra hne
  have h1 : (1 : ℝ) ≤ |((round t : ℤ) : ℝ) - (n : ℝ)| := by
    have : (1 : ℤ) ≤ |round t - n| := Int.one_le_abs (sub_ne_zero.mpr hne)
    exact_mod_cast this
  have h2 : |t - (round t : ℝ)| ≤ 1 / 2 := abs_sub_round t
  have h3 : |((round t : ℤ) : ℝ) - (n : ℝ)| ≤ |t - (round t : ℝ)| + |t - (n : ℝ)| := by
    calc |((round t : ℤ) : ℝ) - (n : ℝ)|
        = |-(t - (round t : ℝ)) + (t - (n : ℝ))| := by congr 1; ring
      _ ≤ |-(t - (round t : ℝ))| + |t - (n : ℝ)| := abs_add_le _ _
      _ = |t - (round t : ℝ)| + |t - (n : ℝ)| := by rw [abs_neg]
  linarith

private lemma hx_nonneg (x : ℝ) : 0 ≤ hx x := le_max_left _ _

private lemma hx_pos_imp {x : ℝ} (h : 0 < hx x) : ∃ n : ℤ, |x - P * (n : ℝ)| < 1 := by
  unfold hx at h
  refine ⟨round (x / P), ?_⟩
  have hlt : 0 < 1 - |x - P * (round (x / P) : ℝ)| := by
    by_contra hle
    push Not at hle
    rw [max_eq_left hle] at h
    exact lt_irrefl 0 h
  linarith

private lemma hx_ge_sub_int (x : ℝ) (n : ℤ) : 1 - |x - P * (n : ℝ)| ≤ hx x := by
  by_cases h : |x - P * (n : ℝ)| < 1
  · have hdiv : |x / P - (n : ℝ)| < 1 / 2 := by
      have hP : (0 : ℝ) < P := by norm_num
      rw [show x / P - (n : ℝ) = (x - P * (n : ℝ)) / P by field_simp [hP.ne'],
        abs_div, abs_of_pos hP]
      linarith
    have hround : round (x / P) = n := round_eq_of_abs_sub_lt_half hdiv
    unfold hx
    rw [hround]
    exact le_max_right _ _
  · push Not at h
    exact le_trans (by linarith) (hx_nonneg x)

private lemma hx_ge_half {x : ℝ} {n : ℤ} (h : |x - P * (n : ℝ)| ≤ 1 / 2) : 1 / 2 ≤ hx x := by
  linarith [hx_ge_sub_int x n]

private lemma hx_sub_le (x₁ x₂ : ℝ) : hx x₁ - hx x₂ ≤ |x₁ - x₂| := by
  by_cases h : 0 < hx x₁
  · have hmax : hx x₁ = 1 - |x₁ - P * (round (x₁ / P) : ℝ)| := by
      unfold hx at h ⊢
      have hpos : 0 < 1 - |x₁ - P * (round (x₁ / P) : ℝ)| := by
        by_contra hle; push Not at hle; rw [max_eq_left hle] at h; exact lt_irrefl 0 h
      exact max_eq_right hpos.le
    have h2 : 1 - |x₂ - P * (round (x₁ / P) : ℝ)| ≤ hx x₂ := hx_ge_sub_int x₂ (round (x₁ / P))
    have htri : |x₂ - P * (round (x₁ / P) : ℝ)| - |x₁ - P * (round (x₁ / P) : ℝ)| ≤ |x₁ - x₂| := by
      calc |x₂ - P * (round (x₁ / P) : ℝ)| - |x₁ - P * (round (x₁ / P) : ℝ)|
          ≤ |(x₂ - P * (round (x₁ / P) : ℝ)) - (x₁ - P * (round (x₁ / P) : ℝ))| :=
            (le_abs_self _).trans (abs_abs_sub_abs_le_abs_sub _ _)
        _ = |x₁ - x₂| := by
            rw [show (x₂ - P * (round (x₁ / P) : ℝ)) - (x₁ - P * (round (x₁ / P) : ℝ)) =
              -(x₁ - x₂) by ring, abs_neg]
    linarith
  · push Not at h
    have h1 : hx x₁ = 0 := le_antisymm h (hx_nonneg x₁)
    linarith [hx_nonneg x₂, abs_nonneg (x₁ - x₂)]

private lemma hx_lip (x₁ x₂ : ℝ) : |hx x₁ - hx x₂| ≤ |x₁ - x₂| := by
  rw [abs_le]
  refine ⟨?_, hx_sub_le x₁ x₂⟩
  have := hx_sub_le x₂ x₁
  rw [abs_sub_comm] at this
  linarith

private noncomputable def g (p : ℝ × ℝ) : ℝ := min (hx p.1) (hy p.2)

private lemma g_nonneg (p : ℝ × ℝ) : 0 ≤ g p := le_min (hx_nonneg _) (hy_nonneg _)

private lemma g_le_half (p : ℝ × ℝ) : g p ≤ 1 / 2 := (min_le_right _ _).trans (hy_le_half _)

private lemma g_eq_zero_of_not_strip {p : ℝ × ℝ} (h : ¬ (1 < p.2 ∧ p.2 < 2)) : g p = 0 := by
  unfold g
  rw [hy_eq_zero_of_not_strip h]
  exact min_eq_right (hx_nonneg _)

private lemma g_ge_quarter {p : ℝ × ℝ} {n : ℤ} (h1 : |p.1 - P * (n : ℝ)| ≤ 1 / 2)
    (h2 : 5 / 4 ≤ p.2) (h3 : p.2 ≤ 7 / 4) : 1 / 4 ≤ g p :=
  le_min ((by norm_num : (1 / 4 : ℝ) ≤ 1 / 2).trans (hx_ge_half h1)) (hy_ge_quarter h2 h3)

private lemma g_lip (p q : ℝ × ℝ) : |g p - g q| ≤ max |p.1 - q.1| |p.2 - q.2| := by
  have h1 : |hx p.1 - hx q.1| ≤ |p.1 - q.1| := hx_lip p.1 q.1
  have h2 : |hy p.2 - hy q.2| ≤ |p.2 - q.2| := hy_lip p.2 q.2
  have hmin : ∀ a₁ b₁ a₂ b₂ : ℝ, |min a₁ b₁ - min a₂ b₂| ≤ max |a₁ - a₂| |b₁ - b₂| := by
    intro a₁ b₁ a₂ b₂
    have ha1 : a₁ - a₂ ≤ |a₁ - a₂| := le_abs_self _
    have ha2 : -(a₁ - a₂) ≤ |a₁ - a₂| := neg_le_abs _
    have hb1 : b₁ - b₂ ≤ |b₁ - b₂| := le_abs_self _
    have hb2 : -(b₁ - b₂) ≤ |b₁ - b₂| := neg_le_abs _
    have hm1 : |a₁ - a₂| ≤ max |a₁ - a₂| |b₁ - b₂| := le_max_left _ _
    have hm2 : |b₁ - b₂| ≤ max |a₁ - a₂| |b₁ - b₂| := le_max_right _ _
    rw [abs_le]; simp only [min_def]; split_ifs <;> constructor <;> linarith
  exact (hmin _ _ _ _).trans (max_le_max h1 h2)

private noncomputable def fTerm (N : ℕ) (p : ℝ × ℝ) : ℝ :=
  B⁻¹ ^ N * g (B ^ N * p.1, B ^ N * p.2)

private noncomputable def f (p : ℝ × ℝ) : ℝ := ∑' N : ℕ, fTerm N p

private lemma strip_disjoint {N M : ℕ} {y : ℝ}
    (hN : B⁻¹ ^ N < y ∧ y < 2 * B⁻¹ ^ N) (hM : B⁻¹ ^ M < y ∧ y < 2 * B⁻¹ ^ M) : N = M := by
  by_contra hne
  have aux : ∀ {a b : ℕ}, a < b → ¬ (B⁻¹ ^ a < y ∧ y < 2 * B⁻¹ ^ b) := by
    intro a b hab ⟨ha, hb⟩
    have hstep : B⁻¹ ^ b ≤ B⁻¹ ^ (a + 1) :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) hab
    have hpow : B⁻¹ ^ (a + 1) = B⁻¹ ^ a * B⁻¹ := pow_succ B⁻¹ a
    have hpos : 0 < B⁻¹ ^ a := by positivity
    nlinarith
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact aux hlt ⟨hN.1, hM.2⟩
  · exact aux hgt ⟨hM.1, hN.2⟩

private lemma fTerm_eq_zero_of_not_strip {N : ℕ} {p : ℝ × ℝ}
    (h : ¬ (B⁻¹ ^ N < p.2 ∧ p.2 < 2 * B⁻¹ ^ N)) : fTerm N p = 0 := by
  unfold fTerm
  have hnot : ¬ (1 < B ^ N * p.2 ∧ B ^ N * p.2 < 2) := by
    intro ⟨h1, h2⟩
    have hBN : (0 : ℝ) < B ^ N := by positivity
    have hmul : B⁻¹ ^ N * B ^ N = 1 := by rw [← mul_pow, inv_mul_cancel₀ (by norm_num), one_pow]
    apply h
    constructor <;> nlinarith
  rw [g_eq_zero_of_not_strip hnot, mul_zero]

private lemma f_eq_fTerm {N : ℕ} {p : ℝ × ℝ} (hN : B⁻¹ ^ N < p.2 ∧ p.2 < 2 * B⁻¹ ^ N) :
    f p = fTerm N p := by
  unfold f
  refine tsum_eq_single N fun M hMN => fTerm_eq_zero_of_not_strip fun hM => hMN (strip_disjoint hM hN)

private lemma f_eq_zero_of_no_strip {p : ℝ × ℝ}
    (h : ∀ N : ℕ, ¬ (B⁻¹ ^ N < p.2 ∧ p.2 < 2 * B⁻¹ ^ N)) : f p = 0 := by
  unfold f
  have h0 : (fun N => fTerm N p) = fun _ => 0 := funext fun N => fTerm_eq_zero_of_not_strip (h N)
  rw [h0, tsum_zero]

private lemma f_nonneg (p : ℝ × ℝ) : 0 ≤ f p := by
  by_cases h : ∃ N : ℕ, B⁻¹ ^ N < p.2 ∧ p.2 < 2 * B⁻¹ ^ N
  · obtain ⟨N, hN⟩ := h
    rw [f_eq_fTerm hN]
    exact mul_nonneg (by positivity) (g_nonneg _)
  · rw [f_eq_zero_of_no_strip (not_exists.mp h)]

private lemma f_le_half (p : ℝ × ℝ) : f p ≤ 1 / 2 := by
  by_cases h : ∃ N : ℕ, B⁻¹ ^ N < p.2 ∧ p.2 < 2 * B⁻¹ ^ N
  · obtain ⟨N, hN⟩ := h
    rw [f_eq_fTerm hN]
    unfold fTerm
    have h1 : B⁻¹ ^ N ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
    have h2 : g (B ^ N * p.1, B ^ N * p.2) ≤ 1 / 2 := g_le_half _
    have h3 : 0 ≤ g (B ^ N * p.1, B ^ N * p.2) := g_nonneg _
    nlinarith
  · rw [f_eq_zero_of_no_strip (not_exists.mp h)]; norm_num

private lemma f_zero_y (x : ℝ) : f (x, 0) = 0 := by
  refine f_eq_zero_of_no_strip fun N hN => ?_
  have : (0 : ℝ) < B⁻¹ ^ N := by positivity
  linarith [hN.1]

private lemma f_sub_le_max (p q : ℝ × ℝ) : f p - f q ≤ max |p.1 - q.1| |p.2 - q.2| := by
  by_cases hp : ∃ N : ℕ, B⁻¹ ^ N < p.2 ∧ p.2 < 2 * B⁻¹ ^ N
  · obtain ⟨N, hN⟩ := hp
    rw [f_eq_fTerm hN]
    by_cases hq : B⁻¹ ^ N < q.2 ∧ q.2 < 2 * B⁻¹ ^ N
    · rw [f_eq_fTerm hq]
      have hBN : (0 : ℝ) < B ^ N := by positivity
      have hmul : B⁻¹ ^ N * B ^ N = 1 := by rw [← mul_pow, inv_mul_cancel₀ (by norm_num), one_pow]
      calc fTerm N p - fTerm N q
          ≤ |fTerm N p - fTerm N q| := le_abs_self _
        _ = B⁻¹ ^ N * |g (B ^ N * p.1, B ^ N * p.2) - g (B ^ N * q.1, B ^ N * q.2)| := by
            unfold fTerm; rw [← mul_sub, abs_mul, abs_of_pos (by positivity)]
        _ ≤ B⁻¹ ^ N * max |B ^ N * p.1 - B ^ N * q.1| |B ^ N * p.2 - B ^ N * q.2| := by
            gcongr; exact g_lip _ _
        _ = max |p.1 - q.1| |p.2 - q.2| := by
            rw [← mul_sub, ← mul_sub, abs_mul, abs_mul, abs_of_pos hBN, ← mul_max_of_nonneg _ _ hBN.le,
              ← mul_assoc, hmul, one_mul]
    · have hfq : 0 ≤ f q := f_nonneg q
      have hBN : (0 : ℝ) < B ^ N := by positivity
      have hmul : B⁻¹ ^ N * B ^ N = 1 := by rw [← mul_pow, inv_mul_cancel₀ (by norm_num), one_pow]
      have hstrip : 1 < B ^ N * p.2 ∧ B ^ N * p.2 < 2 := ⟨by nlinarith [hN.1], by nlinarith [hN.2]⟩
      have hbd := hy_le_dist_bdry hstrip.1 hstrip.2
      have hfp_le : fTerm N p ≤ p.2 - B⁻¹ ^ N ∧ fTerm N p ≤ 2 * B⁻¹ ^ N - p.2 := by
        have hgle : fTerm N p ≤ B⁻¹ ^ N * hy (B ^ N * p.2) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
        constructor
        · calc fTerm N p ≤ B⁻¹ ^ N * (B ^ N * p.2 - 1) :=
                hgle.trans (mul_le_mul_of_nonneg_left hbd.1 (by positivity))
            _ = p.2 - B⁻¹ ^ N := by rw [mul_sub, ← mul_assoc, hmul, one_mul, mul_one]
        · calc fTerm N p ≤ B⁻¹ ^ N * (2 - B ^ N * p.2) :=
                hgle.trans (mul_le_mul_of_nonneg_left hbd.2 (by positivity))
            _ = 2 * B⁻¹ ^ N - p.2 := by rw [mul_sub, ← mul_assoc, hmul, one_mul]; ring
      have hdist : fTerm N p ≤ |p.2 - q.2| := by
        rcases le_or_gt q.2 (B⁻¹ ^ N) with hq1 | hq1
        · calc fTerm N p ≤ p.2 - B⁻¹ ^ N := hfp_le.1
            _ ≤ p.2 - q.2 := by linarith
            _ ≤ |p.2 - q.2| := le_abs_self _
        · have hq2 : 2 * B⁻¹ ^ N ≤ q.2 := not_lt.mp (fun hlt => hq ⟨hq1, hlt⟩)
          calc fTerm N p ≤ 2 * B⁻¹ ^ N - p.2 := hfp_le.2
            _ ≤ q.2 - p.2 := by linarith
            _ = -(p.2 - q.2) := by ring
            _ ≤ |p.2 - q.2| := neg_le_abs _
      calc fTerm N p - f q ≤ fTerm N p := by linarith
        _ ≤ |p.2 - q.2| := hdist
        _ ≤ max |p.1 - q.1| |p.2 - q.2| := le_max_right _ _
  · rw [f_eq_zero_of_no_strip (not_exists.mp hp)]
    have hfq : 0 ≤ f q := f_nonneg q
    have hmax : 0 ≤ max |p.1 - q.1| |p.2 - q.2| := le_trans (abs_nonneg _) (le_max_left _ _)
    linarith

private lemma f_lip_max (p q : ℝ × ℝ) : |f p - f q| ≤ max |p.1 - q.1| |p.2 - q.2| := by
  rw [abs_le]
  refine ⟨?_, f_sub_le_max p q⟩
  have := f_sub_le_max q p
  rw [abs_sub_comm q.1 p.1, abs_sub_comm q.2 p.2] at this
  linarith

private lemma abs_fst_le_eucNorm (p : ℝ × ℝ) : |p.1| ≤ eucNorm p := by
  unfold eucNorm
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg p.2))

private lemma abs_snd_le_eucNorm (p : ℝ × ℝ) : |p.2| ≤ eucNorm p := by
  unfold eucNorm
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg p.1))

private lemma f_lip_euc (p q : ℝ × ℝ) : |f p - f q| ≤ eucNorm (p - q) :=
  (f_lip_max p q).trans (max_le (abs_fst_le_eucNorm (p - q)) (abs_snd_le_eucNorm (p - q)))

private lemma f_continuous : Continuous f := by
  rw [Metric.continuous_iff]
  intro p ε hε
  refine ⟨ε, hε, fun q hq => ?_⟩
  rw [Real.dist_eq]
  have h1 : |q.1 - p.1| < ε := (le_max_left _ _).trans_lt hq
  have h2 : |q.2 - p.2| < ε := (le_max_right _ _).trans_lt hq
  exact (f_lip_max q p).trans_lt (max_lt h1 h2)

/-! ### Part 2: Properties of the radial mollifier `mollify η f ε` -/

private lemma prod_sub_zero (t : ℝ) (w : ℝ × ℝ) : (t, (0 : ℝ)) - w = (t - w.1, -w.2) :=
  Prod.ext rfl (zero_sub w.2)

private lemma eucNorm_nonneg (p : ℝ × ℝ) : 0 ≤ eucNorm p := Real.sqrt_nonneg _

private lemma eucNorm_continuous : Continuous eucNorm := by
  unfold eucNorm
  fun_prop

private lemma eucNorm_div_pos {ε : ℝ} (hε : 0 < ε) (p : ℝ × ℝ) :
    eucNorm (p.1 / ε, p.2 / ε) = eucNorm p / ε := by
  unfold eucNorm
  rw [div_pow, div_pow, ← add_div, Real.sqrt_div (by positivity), Real.sqrt_sq hε.le]

private lemma integrable_eta {η : ℝ → ℝ} (hη : IsStandardRadialCutoff η) :
    Integrable (fun z : ℝ × ℝ => η (eucNorm z)) := by
  have hcont : Continuous (fun z : ℝ × ℝ => η (eucNorm z)) :=
    hη.1.continuous.comp eucNorm_continuous
  have hsupp : Function.support (fun z : ℝ × ℝ => η (eucNorm z)) ⊆
      Icc (-2 : ℝ) 2 ×ˢ Icc (-2 : ℝ) 2 := by
    intro z hz
    simp only [Function.mem_support] at hz
    have hlt : eucNorm z < 2 := by
      by_contra hge
      push Not at hge
      exact hz (hη.2.2.2.1 (eucNorm z) (by rwa [abs_of_nonneg (eucNorm_nonneg z)]))
    have h1 : |z.1| ≤ 2 := (abs_fst_le_eucNorm z).trans hlt.le
    have h2 : |z.2| ≤ 2 := (abs_snd_le_eucNorm z).trans hlt.le
    exact ⟨abs_le.mp h1, abs_le.mp h2⟩
  have hts : HasCompactSupport (fun z : ℝ × ℝ => η (eucNorm z)) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_Icc.prod isCompact_Icc) hsupp
  exact hcont.integrable_of_hasCompactSupport hts

private lemma one_le_C_and_le_sixteen {η : ℝ → ℝ} (hη : IsStandardRadialCutoff η) :
    1 ≤ (∫ z : ℝ × ℝ, η (eucNorm z)) ∧ (∫ z : ℝ × ℝ, η (eucNorm z)) ≤ 16 := by
  have hint := integrable_eta hη
  have hnn : ∀ z : ℝ × ℝ, 0 ≤ η (eucNorm z) := fun z => (hη.2.1 _).1
  constructor
  · let S₁ : Set (ℝ × ℝ) := Icc (-(1 / 2 : ℝ)) (1 / 2) ×ˢ Icc (-(1 / 2 : ℝ)) (1 / 2)
    have hS₁ : MeasurableSet S₁ := measurableSet_Icc.prod measurableSet_Icc
    have hle1 : (∫ z in S₁, η (eucNorm z)) ≤ ∫ z : ℝ × ℝ, η (eucNorm z) :=
      setIntegral_le_integral hint (Eventually.of_forall hnn)
    have heq1 : ∫ z in S₁, η (eucNorm z) = ∫ _ in S₁, (1 : ℝ) := by
      refine setIntegral_congr_fun hS₁ fun z hz => ?_
      have h1 : z.1 ^ 2 ≤ 1 / 4 := by
        have := hz.1; nlinarith [this.1, this.2]
      have h2 : z.2 ^ 2 ≤ 1 / 4 := by
        have := hz.2; nlinarith [this.1, this.2]
      have hlt : eucNorm z < 1 := by
        unfold eucNorm
        calc Real.sqrt (z.1 ^ 2 + z.2 ^ 2) ≤ Real.sqrt (1 / 2) := Real.sqrt_le_sqrt (by linarith)
          _ < Real.sqrt 1 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
          _ = 1 := Real.sqrt_one
      exact hη.2.2.1 (eucNorm z) (by rwa [abs_of_nonneg (eucNorm_nonneg z)])
    have hvol1 : ∫ _ in S₁, (1 : ℝ) = 1 := by
      rw [setIntegral_const, smul_eq_mul, mul_one]
      change (volume.prod volume S₁).toReal = 1
      rw [Measure.prod_prod, Real.volume_Icc]
      norm_num
    linarith
  · let S₂ : Set (ℝ × ℝ) := Icc (-2 : ℝ) 2 ×ˢ Icc (-2 : ℝ) 2
    have hS₂ : MeasurableSet S₂ := measurableSet_Icc.prod measurableSet_Icc
    have heq2 : (∫ z : ℝ × ℝ, η (eucNorm z)) = ∫ z in S₂, η (eucNorm z) := by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero]
      intro z hz
      have hge : 2 ≤ eucNorm z := by
        by_contra hlt
        push Not at hlt
        have h1 : |z.1| ≤ 2 := (abs_fst_le_eucNorm z).trans hlt.le
        have h2 : |z.2| ≤ 2 := (abs_snd_le_eucNorm z).trans hlt.le
        exact hz ⟨abs_le.mp h1, abs_le.mp h2⟩
      exact hη.2.2.2.1 (eucNorm z) (by rwa [abs_of_nonneg (eucNorm_nonneg z)])
    have hle2 : (∫ z in S₂, η (eucNorm z)) ≤ ∫ _ in S₂, (1 : ℝ) := by
      refine setIntegral_mono_on hint.integrableOn ?_ hS₂ fun z _ => (hη.2.1 _).2
      exact integrableOn_const (by
        change volume.prod volume S₂ ≠ ⊤
        rw [Measure.prod_prod, Real.volume_Icc]
        exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
    have hvol2 : ∫ _ in S₂, (1 : ℝ) = 16 := by
      rw [setIntegral_const, smul_eq_mul, mul_one]
      change (volume.prod volume S₂).toReal = 16
      rw [Measure.prod_prod, Real.volume_Icc]
      norm_num
    linarith

private lemma integrable_eta_eps {η : ℝ → ℝ} (hη : IsStandardRadialCutoff η)
    {ε : ℝ} (hε : 0 < ε) :
    Integrable (fun z : ℝ × ℝ => η (eucNorm z / ε)) := by
  have hcont : Continuous (fun z : ℝ × ℝ => η (eucNorm z / ε)) :=
    hη.1.continuous.comp (eucNorm_continuous.div_const ε)
  have hsupp : Function.support (fun z : ℝ × ℝ => η (eucNorm z / ε)) ⊆
      Icc (-(2 * ε)) (2 * ε) ×ˢ Icc (-(2 * ε)) (2 * ε) := by
    intro z hz
    simp only [Function.mem_support] at hz
    have hlt : eucNorm z < 2 * ε := by
      by_contra hge
      push Not at hge
      have hdiv : 2 ≤ eucNorm z / ε := (le_div_iff₀ hε).mpr hge
      exact hz (hη.2.2.2.1 _ (by rwa [abs_of_nonneg (div_nonneg (eucNorm_nonneg z) hε.le)]))
    have h1 : |z.1| ≤ 2 * ε := (abs_fst_le_eucNorm z).trans hlt.le
    have h2 : |z.2| ≤ 2 * ε := (abs_snd_le_eucNorm z).trans hlt.le
    exact ⟨abs_le.mp h1, abs_le.mp h2⟩
  exact hcont.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact (isCompact_Icc.prod isCompact_Icc) hsupp)

private lemma integral_eta_eps {η : ℝ → ℝ} (hη : IsStandardRadialCutoff η)
    {ε : ℝ} (hε : 0 < ε) :
    let C : ℝ := ∫ z : ℝ × ℝ, η (eucNorm z)
    ∫ z : ℝ × ℝ, η (eucNorm z / ε) / (C * ε ^ 2) = 1 := by
  intro C
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one (one_le_C_and_le_sixteen hη).1
  rw [integral_div]
  have hscale : (∫ z : ℝ × ℝ, η (eucNorm z / ε)) = ε ^ 2 * C := by
    have hint1 : Integrable (fun z : ℝ × ℝ => η (eucNorm z / ε)) (volume.prod volume) :=
      integrable_eta_eps hη hε
    have hint0 : Integrable (fun z : ℝ × ℝ => η (eucNorm z)) (volume.prod volume) :=
      integrable_eta hη
    change ∫ z : ℝ × ℝ, η (eucNorm z / ε) ∂(volume.prod volume) =
      ε ^ 2 * ∫ z : ℝ × ℝ, η (eucNorm z) ∂(volume.prod volume)
    rw [integral_prod _ hint1, integral_prod _ hint0]
    have hinner : ∀ u : ℝ, (∫ v : ℝ, η (eucNorm (u, v) / ε)) =
        ε * ∫ v' : ℝ, η (eucNorm (u / ε, v')) := by
      intro u
      have hfun : (fun v : ℝ => η (eucNorm (u, v) / ε)) =
          (fun v : ℝ => η (eucNorm (u / ε, v / ε))) := by
        funext v; rw [← eucNorm_div_pos hε (u, v)]
      rw [hfun, Measure.integral_comp_div (fun v' => η (eucNorm (u / ε, v'))) ε,
        abs_of_pos hε, smul_eq_mul]
    simp_rw [hinner]
    rw [integral_const_mul, Measure.integral_comp_div (fun u' => ∫ v' : ℝ, η (eucNorm (u', v'))) ε,
      abs_of_pos hε, smul_eq_mul]
    ring
  rw [hscale]
  field_simp [hC.ne', hε.ne']

private lemma integrable_mollify_integrand {η : ℝ → ℝ} (hη : IsStandardRadialCutoff η)
    {ε : ℝ} (hε : 0 < ε) (p : ℝ × ℝ) :
    let C : ℝ := ∫ z : ℝ × ℝ, η (eucNorm z)
    Integrable (fun z : ℝ × ℝ => f (p - z) * (η (eucNorm z / ε) / (C * ε ^ 2))) := by
  intro C
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one (one_le_C_and_le_sixteen hη).1
  have hcont : Continuous (fun z : ℝ × ℝ => f (p - z) * (η (eucNorm z / ε) / (C * ε ^ 2))) :=
    (f_continuous.comp (continuous_const.sub continuous_id)).mul
      ((hη.1.continuous.comp (eucNorm_continuous.div_const ε)).div_const _)
  have hint_ker : Integrable (fun z : ℝ × ℝ => (1 / 2) * (η (eucNorm z / ε) / (C * ε ^ 2))) :=
    ((integrable_eta_eps hη hε).div_const _).const_mul _
  refine hint_ker.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (f_nonneg _),
    abs_of_nonneg (div_nonneg (hη.2.1 _).1 (by positivity))]
  exact mul_le_mul_of_nonneg_right (f_le_half _) (div_nonneg (hη.2.1 _).1 (by positivity))

private lemma integrable_conv_integrand {η : ℝ → ℝ} (hη : IsStandardRadialCutoff η)
    {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    let C : ℝ := ∫ z : ℝ × ℝ, η (eucNorm z)
    Integrable (fun w : ℝ × ℝ => f w * (η (eucNorm (t - w.1, -w.2) / ε) / (C * ε ^ 2))) := by
  intro C
  have hsub := (integrable_mollify_integrand hη hε (t, 0)).comp_sub_left (t, 0)
  refine hsub.congr (Eventually.of_forall fun w => ?_)
  have h1 : (t, (0 : ℝ)) - ((t, (0 : ℝ)) - w) = w := by ext <;> simp
  change f ((t, 0) - ((t, 0) - w)) * (η (eucNorm ((t, 0) - w) / ε) / (C * ε ^ 2)) = _
  rw [h1, prod_sub_zero]

private lemma mollify_eq_conv (η : ℝ → ℝ) (ε t : ℝ) :
    let C : ℝ := ∫ z : ℝ × ℝ, η (eucNorm z)
    mollify η f ε (t, 0) =
      ∫ w : ℝ × ℝ, f w * (η (eucNorm (t - w.1, -w.2) / ε) / (C * ε ^ 2)) := by
  intro C
  unfold mollify
  change ∫ z : ℝ × ℝ, f ((t, 0) - z) * (η (eucNorm z / ε) / (C * ε ^ 2)) = _
  have hsub := MeasureTheory.integral_sub_left_eq_self
    (fun w : ℝ × ℝ => f w * (η (eucNorm (t - w.1, -w.2) / ε) / (C * ε ^ 2)))
    (volume : Measure (ℝ × ℝ)) (t, 0)
  rw [← hsub]
  congr 1; funext z
  have h1 : (t - ((t, (0 : ℝ)) - z).1, -((t, (0 : ℝ)) - z).2) = z := by
    ext <;> simp
  rw [h1]

private lemma mollify_x_lip {η : ℝ → ℝ} (hη : IsStandardRadialCutoff η)
    {ε : ℝ} (hε : 0 < ε) (t₁ t₂ : ℝ) :
    |mollify η f ε (t₁, 0) - mollify η f ε (t₂, 0)| ≤ |t₁ - t₂| := by
  set C : ℝ := ∫ z : ℝ × ℝ, η (eucNorm z)
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one (one_le_C_and_le_sixteen hη).1
  unfold mollify
  dsimp only
  rw [← integral_sub (integrable_mollify_integrand hη hε (t₁, 0))
    (integrable_mollify_integrand hη hε (t₂, 0))]
  have hker_nn : ∀ z : ℝ × ℝ, 0 ≤ η (eucNorm z / ε) / (C * ε ^ 2) := fun z =>
    div_nonneg (hη.2.1 _).1 (by positivity)
  have hker_int : Integrable (fun z : ℝ × ℝ => |t₁ - t₂| * (η (eucNorm z / ε) / (C * ε ^ 2))) :=
    ((integrable_eta_eps hη hε).div_const _).const_mul _
  calc |∫ z : ℝ × ℝ, (f ((t₁, 0) - z) * (η (eucNorm z / ε) / (C * ε ^ 2)) -
          f ((t₂, 0) - z) * (η (eucNorm z / ε) / (C * ε ^ 2)))|
      ≤ ∫ z : ℝ × ℝ, |f ((t₁, 0) - z) * (η (eucNorm z / ε) / (C * ε ^ 2)) -
          f ((t₂, 0) - z) * (η (eucNorm z / ε) / (C * ε ^ 2))| :=
        abs_integral_le_integral_abs
    _ ≤ ∫ z : ℝ × ℝ, |t₁ - t₂| * (η (eucNorm z / ε) / (C * ε ^ 2)) := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _) hker_int
          (Eventually.of_forall fun z => ?_)
        dsimp only
        rw [← sub_mul, abs_mul, abs_of_nonneg (hker_nn z)]
        refine mul_le_mul_of_nonneg_right ?_ (hker_nn z)
        have hlip := f_lip_max ((t₁, 0) - z) ((t₂, 0) - z)
        simpa [sub_sub_sub_cancel_right] using hlip
    _ = |t₁ - t₂| * ∫ z : ℝ × ℝ, η (eucNorm z / ε) / (C * ε ^ 2) := integral_const_mul _ _
    _ = |t₁ - t₂| := by rw [integral_eta_eps hη hε, mul_one]

private lemma abs_deriv_mollify_le_one {η : ℝ → ℝ} (hη : IsStandardRadialCutoff η)
    {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    |deriv (fun x => mollify η f ε (x, 0)) t| ≤ 1 := by
  have hlip : LipschitzWith 1 (fun x => mollify η f ε (x, 0)) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    simpa [Real.dist_eq] using mollify_x_lip hη hε x y
  simpa [Real.norm_eq_abs] using norm_deriv_le_of_lipschitz (x₀ := t) hlip

private noncomputable def radialDeriv (η : ℝ → ℝ) (ε u v t : ℝ) : ℝ :=
  if eucNorm (t - u, -v) = 0 then 0
  else deriv η (eucNorm (t - u, -v) / ε) * ((t - u) / (eucNorm (t - u, -v) * ε))

private lemma hasDerivAt_radial {η : ℝ → ℝ} (hη : IsStandardRadialCutoff η)
    {ε : ℝ} (hε : 0 < ε) (u v t : ℝ) :
    HasDerivAt (fun x => η (eucNorm (x - u, -v) / ε)) (radialDeriv η ε u v t) t := by
  by_cases hlt : eucNorm (t - u, -v) < ε
  · have hcont : Continuous (fun x : ℝ => eucNorm (x - u, -v)) :=
      eucNorm_continuous.comp ((continuous_id.sub continuous_const).prodMk continuous_const)
    have hev : ∀ᶠ x in 𝓝 t, η (eucNorm (x - u, -v) / ε) = 1 := by
      filter_upwards [hcont.continuousAt.eventually (Iio_mem_nhds hlt)] with x hx
      have hdiv : |eucNorm (x - u, -v) / ε| < 1 := by
        rw [abs_of_nonneg (div_nonneg (eucNorm_nonneg _) hε.le), div_lt_one hε]
        exact hx
      exact hη.2.2.1 _ hdiv
    have hd0 : HasDerivAt (fun x => η (eucNorm (x - u, -v) / ε)) 0 t :=
      (hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq hev
    have hval0 : radialDeriv η ε u v t = 0 := by
      unfold radialDeriv
      split_ifs with h0
      · rfl
      · have hdiv : |eucNorm (t - u, -v) / ε| < 1 := by
          rw [abs_of_nonneg (div_nonneg (eucNorm_nonneg _) hε.le), div_lt_one hε]
          exact hlt
        have hev_eta : ∀ᶠ r in 𝓝 (eucNorm (t - u, -v) / ε), η r = 1 := by
          filter_upwards [(continuous_abs.continuousAt.eventually (Iio_mem_nhds hdiv))] with r hr
          exact hη.2.2.1 r hr
        have hdη : deriv η (eucNorm (t - u, -v) / ε) = 0 :=
          ((hasDerivAt_const _ (1 : ℝ)).congr_of_eventuallyEq hev_eta).deriv
        rw [hdη, zero_mul]
    rwa [hval0]
  · push Not at hlt
    have hpos : 0 < eucNorm (t - u, -v) := hε.trans_le hlt
    have hsqpos : (t - u) ^ 2 + (-v) ^ 2 ≠ 0 := by
      intro h0
      have : eucNorm (t - u, -v) = 0 := by unfold eucNorm; rw [h0, Real.sqrt_zero]
      linarith
    have h1 : HasDerivAt (fun x : ℝ => (x - u) ^ 2 + (-v) ^ 2) (2 * (t - u)) t := by
      have ha : HasDerivAt (fun x : ℝ => x - u) 1 t := (hasDerivAt_id t).sub_const u
      simpa using (ha.pow 2).add_const ((-v) ^ 2)
    have h2 : HasDerivAt (fun x : ℝ => eucNorm (x - u, -v)) ((t - u) / eucNorm (t - u, -v)) t := by
      have hsq : HasDerivAt (fun x : ℝ => eucNorm (x - u, -v))
          (2 * (t - u) / (2 * eucNorm (t - u, -v))) t := h1.sqrt hsqpos
      exact hsq.congr_deriv (by field_simp [hpos.ne'])
    have h3 : HasDerivAt (fun x : ℝ => eucNorm (x - u, -v) / ε)
        ((t - u) / (eucNorm (t - u, -v) * ε)) t :=
      (h2.div_const ε).congr_deriv (by rw [div_div])
    have h4 : HasDerivAt η (deriv η (eucNorm (t - u, -v) / ε)) (eucNorm (t - u, -v) / ε) :=
      (hη.1.differentiable (by simp) _).hasDerivAt
    have h5 := h4.comp t h3
    have hne : eucNorm (t - u, -v) ≠ 0 := hpos.ne'
    simpa [radialDeriv, hne, Function.comp_def] using h5

private lemma abs_radialDeriv_le {η : ℝ → ℝ} (hη : IsStandardRadialCutoff η)
    {ε : ℝ} (hε : 0 < ε) (u v t : ℝ) :
    |radialDeriv η ε u v t| ≤ 2 / ε := by
  unfold radialDeriv
  split_ifs with h0
  · rw [abs_zero]; positivity
  · have hpos : 0 < eucNorm (t - u, -v) := lt_of_le_of_ne (eucNorm_nonneg _) (Ne.symm h0)
    rw [abs_mul, abs_div, abs_of_pos (mul_pos hpos hε)]
    have h1 : |deriv η (eucNorm (t - u, -v) / ε)| ≤ 2 := hη.2.2.2.2 _
    have h2 : |t - u| / (eucNorm (t - u, -v) * ε) ≤ 1 / ε := by
      rw [div_le_div_iff₀ (mul_pos hpos hε) hε]
      have hle : |t - u| ≤ eucNorm (t - u, -v) := abs_fst_le_eucNorm (t - u, -v)
      nlinarith
    calc |deriv η (eucNorm (t - u, -v) / ε)| * (|t - u| / (eucNorm (t - u, -v) * ε))
        ≤ 2 * (1 / ε) := mul_le_mul h1 h2 (by positivity) (by norm_num)
      _ = 2 / ε := by ring

private lemma radialDeriv_eq_zero_of_gt {η : ℝ → ℝ} (hη : IsStandardRadialCutoff η)
    {ε : ℝ} (hε : 0 < ε) {u v t : ℝ} (hgt : 2 * ε < eucNorm (t - u, -v)) :
    radialDeriv η ε u v t = 0 := by
  unfold radialDeriv
  split_ifs with h0
  · rfl
  · have hdiv : 2 < |eucNorm (t - u, -v) / ε| := by
      rw [abs_of_nonneg (div_nonneg (eucNorm_nonneg _) hε.le), lt_div_iff₀ hε]
      exact hgt
    have hev : ∀ᶠ r in 𝓝 (eucNorm (t - u, -v) / ε), η r = 0 := by
      filter_upwards [continuous_abs.continuousAt.eventually (Ioi_mem_nhds hdiv)] with r hr
      exact hη.2.2.2.1 r hr.le
    have hdη : deriv η (eucNorm (t - u, -v) / ε) = 0 :=
      ((hasDerivAt_const _ (0 : ℝ)).congr_of_eventuallyEq hev).deriv
    rw [hdη, zero_mul]

private lemma differentiableAt_mollify_x {η : ℝ → ℝ} (hη : IsStandardRadialCutoff η)
    {ε : ℝ} (hε : 0 < ε) (x₀ : ℝ) :
    DifferentiableAt ℝ (fun t => mollify η f ε (t, 0)) x₀ := by
  set C : ℝ := ∫ z : ℝ × ℝ, η (eucNorm z)
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one (one_le_C_and_le_sixteen hη).1
  have hfun : (fun t => mollify η f ε (t, 0)) =
      fun t => ∫ w : ℝ × ℝ, f w * (η (eucNorm (t - w.1, -w.2) / ε) / (C * ε ^ 2)) := by
    funext t; exact mollify_eq_conv η ε t
  rw [hfun]
  let F : ℝ → ℝ × ℝ → ℝ := fun t w => f w * (η (eucNorm (t - w.1, -w.2) / ε) / (C * ε ^ 2))
  let F' : ℝ → ℝ × ℝ → ℝ := fun t w => f w * (radialDeriv η ε w.1 w.2 t / (C * ε ^ 2))
  let box : Set (ℝ × ℝ) := Icc (x₀ - 1 - 3 * ε) (x₀ + 1 + 3 * ε) ×ˢ Icc (-(3 * ε)) (3 * ε)
  let bound : ℝ × ℝ → ℝ := box.indicator (fun _ => (1 / 2 : ℝ) * ((2 / ε) / (C * ε ^ 2)))
  have hbox : MeasurableSet box := measurableSet_Icc.prod measurableSet_Icc
  have hF_meas : ∀ t : ℝ, AEStronglyMeasurable (F t) volume := fun t => by
    have hcont : Continuous (F t) :=
      f_continuous.mul ((hη.1.continuous.comp
        ((eucNorm_continuous.comp ((continuous_const.sub continuous_fst).prodMk continuous_snd.neg)).div_const ε)).div_const _)
    exact hcont.aestronglyMeasurable
  have hF_int : Integrable (F x₀) volume := integrable_conv_integrand hη hε x₀
  have hF'_meas : AEStronglyMeasurable (F' x₀) volume := by
    have h1 : Measurable (fun w : ℝ × ℝ => eucNorm (x₀ - w.1, -w.2)) :=
      (eucNorm_continuous.comp ((continuous_const.sub continuous_fst).prodMk continuous_snd.neg)).measurable
    have hη' : Continuous (deriv η) := hη.1.continuous_deriv (by simp)
    have h2 : Measurable (fun w : ℝ × ℝ => radialDeriv η ε w.1 w.2 x₀) := by
      unfold radialDeriv
      refine Measurable.ite (measurableSet_eq_fun h1 measurable_const) measurable_const ?_
      exact (hη'.measurable.comp (h1.div_const ε)).mul
        ((measurable_const.sub measurable_fst).div (h1.mul_const ε))
    exact (f_continuous.measurable.mul (h2.div_const _)).aestronglyMeasurable
  have hbound_int : Integrable bound volume := by
    refine integrable_indicator_iff hbox |>.mpr (integrableOn_const ?_)
    change volume.prod volume box ≠ ⊤
    rw [Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hbound : ∀ᵐ w : ℝ × ℝ ∂volume, ∀ t ∈ Ioo (x₀ - 1) (x₀ + 1), ‖F' t w‖ ≤ bound w := by
    refine Eventually.of_forall fun w t ht => ?_
    by_cases hw : w ∈ box
    · simp only [bound, indicator_of_mem hw, F', Real.norm_eq_abs, abs_mul, abs_div,
        abs_of_nonneg (f_nonneg w), abs_of_pos (mul_pos hC (sq_pos_of_pos hε))]
      exact mul_le_mul (f_le_half w)
        (div_le_div_of_nonneg_right (abs_radialDeriv_le hη hε w.1 w.2 t) (by positivity))
        (by positivity) (by norm_num)
    · simp only [bound, indicator_of_notMem hw, F', Real.norm_eq_abs]
      have hgt : 2 * ε < eucNorm (t - w.1, -w.2) := by
        by_contra hle
        push Not at hle
        have h1 : |t - w.1| ≤ 2 * ε := (abs_fst_le_eucNorm _).trans hle
        have h2 : |(-w.2)| ≤ 2 * ε := (abs_snd_le_eucNorm _).trans hle
        rw [abs_neg] at h2
        rw [abs_le] at h1 h2
        exact hw ⟨⟨by linarith [ht.1, h1.2], by linarith [ht.2, h1.1]⟩,
          ⟨by linarith [h2.1], by linarith [h2.2]⟩⟩
      rw [radialDeriv_eq_zero_of_gt hη hε hgt, zero_div, mul_zero, abs_zero]
  have hdiff : ∀ᵐ w : ℝ × ℝ ∂volume, ∀ t ∈ Ioo (x₀ - 1) (x₀ + 1), HasDerivAt (F · w) (F' t w) t := by
    refine Eventually.of_forall fun w t _ => ?_
    exact ((hasDerivAt_radial hη hε w.1 w.2 t).div_const (C * ε ^ 2)).const_mul (f w)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Ioo_mem_nhds (by linarith) (by linarith))
    (Eventually.of_forall hF_meas) hF_int hF'_meas hbound hbound_int hdiff).2.differentiableAt

/-! ### Part 3: Uniform variation bound for all `0 < ε ≤ 3` -/

private lemma exists_scale {ε : ℝ} (hε0 : 0 < ε) (hε3 : ε ≤ 3) :
    ∃ N : ℕ, 3 * B⁻¹ ^ N ≤ ε ∧ ε ≤ 3000 * B⁻¹ ^ N := by
  have hex : ∃ n : ℕ, 3 * B⁻¹ ^ n ≤ ε := by
    have htend : Tendsto (fun n : ℕ => 3 * B⁻¹ ^ n) atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : (0 : ℝ) ≤ B⁻¹)
        (by norm_num)).const_mul 3
    obtain ⟨N, hN⟩ := (htend.eventually (gt_mem_nhds hε0)).exists_forall_of_atTop
    exact ⟨N, (hN N le_rfl).le⟩
  classical
  let N := Nat.find hex
  have hN : 3 * B⁻¹ ^ N ≤ ε := Nat.find_spec hex
  refine ⟨N, hN, ?_⟩
  rcases Nat.eq_zero_or_pos N with hN0 | hNpos
  · rw [hN0]; norm_num; linarith
  · have hprev : ¬ (3 * B⁻¹ ^ (N - 1) ≤ ε) := Nat.find_min hex (Nat.sub_lt hNpos zero_lt_one)
    push Not at hprev
    have hpow : B⁻¹ ^ (N - 1) = 1000 * B⁻¹ ^ N := by
      have : N = (N - 1) + 1 := (Nat.sub_add_cancel hNpos).symm
      conv_rhs => rw [this, pow_succ]
      ring
    linarith

private lemma mollify_lower_at_peak {η : ℝ → ℝ} (hη : IsStandardRadialCutoff η)
    {ε : ℝ} (hε0 : 0 < ε) {N : ℕ} (hN_lo : 3 * B⁻¹ ^ N ≤ ε) (n : ℤ) :
    let C : ℝ := ∫ z : ℝ × ℝ, η (eucNorm z)
    let x₀ : ℝ := P * B⁻¹ ^ N * (n : ℝ)
    (1 / (C * ε ^ 2)) * (1 / 8) * B⁻¹ ^ (3 * N) ≤ mollify η f ε (x₀, 0) := by
  intro C x₀
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one (one_le_C_and_le_sixteen hη).1
  rw [mollify_eq_conv η ε x₀]
  have hint : Integrable (fun w : ℝ × ℝ => f w * (η (eucNorm (x₀ - w.1, -w.2) / ε) / (C * ε ^ 2))) :=
    integrable_conv_integrand hη hε0 x₀
  have hnn : ∀ w : ℝ × ℝ, 0 ≤ f w * (η (eucNorm (x₀ - w.1, -w.2) / ε) / (C * ε ^ 2)) := fun w =>
    mul_nonneg (f_nonneg w) (div_nonneg (hη.2.1 _).1 (by positivity))
  let s : ℝ := B⁻¹ ^ N
  have hs : 0 < s := by positivity
  have hs_lo : 3 * s ≤ ε := hN_lo
  have hBN : (0 : ℝ) < B ^ N := by positivity
  have hmul : s * B ^ N = 1 := by simp only [s]; rw [← mul_pow, inv_mul_cancel₀ (by norm_num), one_pow]
  let B₀ : Set (ℝ × ℝ) := Icc (x₀ - (1 / 2) * s) (x₀ + (1 / 2) * s) ×ˢ Icc ((5 / 4) * s) ((7 / 4) * s)
  have hB₀ : MeasurableSet B₀ := measurableSet_Icc.prod measurableSet_Icc
  have hB₀_fin : volume B₀ ≠ ⊤ := by
    change volume.prod volume B₀ ≠ ⊤
    rw [Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hconst_le : (∫ _ in B₀, (1 / 4) * s * (1 / (C * ε ^ 2))) ≤
      ∫ w in B₀, f w * (η (eucNorm (x₀ - w.1, -w.2) / ε) / (C * ε ^ 2)) := by
    refine setIntegral_mono_on (integrableOn_const hB₀_fin) hint.integrableOn hB₀ fun w hw => ?_
    have hstrip : s < w.2 ∧ w.2 < 2 * s := ⟨by linarith [hw.2.1], by linarith [hw.2.2]⟩
    have hfw : (1 / 4) * s ≤ f w := by
      rw [f_eq_fTerm hstrip]
      unfold fTerm
      rw [mul_comm (1 / 4 : ℝ) s]
      refine mul_le_mul_of_nonneg_left ?_ hs.le
      have hx1 : |B ^ N * w.1 - P * (n : ℝ)| ≤ 1 / 2 := by
        have hdiff : B ^ N * w.1 - P * (n : ℝ) = B ^ N * (w.1 - x₀) := by
          have hBN_mul : B ^ N * B⁻¹ ^ N = 1 := by rw [mul_comm]; exact hmul
          calc B ^ N * w.1 - P * (n : ℝ)
              = B ^ N * w.1 - (B ^ N * B⁻¹ ^ N) * (P * (n : ℝ)) := by rw [hBN_mul, one_mul]
            _ = B ^ N * (w.1 - x₀) := by simp only [x₀]; ring
        rw [hdiff, abs_mul, abs_of_pos hBN]
        have hwx : |w.1 - x₀| ≤ (1 / 2) * s := abs_le.mpr ⟨by linarith [hw.1.1], by linarith [hw.1.2]⟩
        calc B ^ N * |w.1 - x₀| ≤ B ^ N * ((1 / 2) * s) := mul_le_mul_of_nonneg_left hwx hBN.le
          _ = (1 / 2) * (s * B ^ N) := by ring
          _ = 1 / 2 := by rw [hmul, mul_one]
      have hy1 : 5 / 4 ≤ B ^ N * w.2 := by
        calc (5 / 4 : ℝ) = (5 / 4) * (s * B ^ N) := by rw [hmul, mul_one]
          _ = B ^ N * ((5 / 4) * s) := by ring
          _ ≤ B ^ N * w.2 := mul_le_mul_of_nonneg_left hw.2.1 hBN.le
      have hy2 : B ^ N * w.2 ≤ 7 / 4 := by
        calc B ^ N * w.2 ≤ B ^ N * ((7 / 4) * s) := mul_le_mul_of_nonneg_left hw.2.2 hBN.le
          _ = (7 / 4) * (s * B ^ N) := by ring
          _ = 7 / 4 := by rw [hmul, mul_one]
      exact g_ge_quarter hx1 hy1 hy2
    have heta1 : η (eucNorm (x₀ - w.1, -w.2) / ε) = 1 := by
      apply hη.2.2.1
      rw [abs_of_nonneg (div_nonneg (eucNorm_nonneg _) hε0.le), div_lt_one hε0]
      unfold eucNorm
      have h1 : (x₀ - w.1) ^ 2 ≤ ((1 / 2) * s) ^ 2 := by
        have h1a : |x₀ - w.1| ≤ (1 / 2) * s := abs_le.mpr ⟨by linarith [hw.1.2], by linarith [hw.1.1]⟩
        nlinarith [sq_abs (x₀ - w.1), abs_nonneg (x₀ - w.1)]
      have h2 : (-w.2) ^ 2 ≤ ((7 / 4) * s) ^ 2 := by
        rw [neg_sq]; nlinarith [hw.2.1, hw.2.2]
      have hsum : (x₀ - w.1) ^ 2 + (-w.2) ^ 2 < ε ^ 2 := by nlinarith [hs, hs_lo]
      calc Real.sqrt ((x₀ - w.1) ^ 2 + (-w.2) ^ 2) < Real.sqrt (ε ^ 2) :=
            Real.sqrt_lt_sqrt (by positivity) hsum
        _ = ε := Real.sqrt_sq hε0.le
    rw [heta1]
    exact mul_le_mul_of_nonneg_right hfw (by positivity)
  have hvol : (∫ _ in B₀, (1 / 4) * s * (1 / (C * ε ^ 2))) =
      (1 / (C * ε ^ 2)) * (1 / 8) * B⁻¹ ^ (3 * N) := by
    rw [setIntegral_const, smul_eq_mul, Measure.real_def]
    have hvolB₀ : (volume B₀).toReal = (1 / 2) * s ^ 2 := by
      change (volume.prod volume B₀).toReal = (1 / 2) * s ^ 2
      rw [Measure.prod_prod, Real.volume_Icc, Real.volume_Icc, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal (by linarith)]
      ring
    rw [hvolB₀, show B⁻¹ ^ (3 * N) = s ^ 3 by simp only [s]; rw [pow_mul']]
    ring
  calc (1 / (C * ε ^ 2)) * (1 / 8) * B⁻¹ ^ (3 * N)
      = ∫ _ in B₀, (1 / 4) * s * (1 / (C * ε ^ 2)) := hvol.symm
    _ ≤ ∫ w in B₀, f w * (η (eucNorm (x₀ - w.1, -w.2) / ε) / (C * ε ^ 2)) := hconst_le
    _ ≤ ∫ w : ℝ × ℝ, f w * (η (eucNorm (x₀ - w.1, -w.2) / ε) / (C * ε ^ 2)) :=
        setIntegral_le_integral hint (Eventually.of_forall hnn)

private lemma mollify_upper_at_valley {η : ℝ → ℝ} (hη : IsStandardRadialCutoff η)
    {ε : ℝ} (hε0 : 0 < ε) {N : ℕ} (hN_hi : ε ≤ 3000 * B⁻¹ ^ N) (n : ℤ) :
    let C : ℝ := ∫ z : ℝ × ℝ, η (eucNorm z)
    let x₁ : ℝ := (P * (n : ℝ) + P / 2) * B⁻¹ ^ N
    mollify η f ε (x₁, 0) ≤ (1 / (C * ε ^ 2)) * (24 / 2000) * B⁻¹ ^ (3 * N) := by
  intro C x₁
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one (one_le_C_and_le_sixteen hη).1
  rw [mollify_eq_conv η ε x₁]
  have hint : Integrable (fun w : ℝ × ℝ => f w * (η (eucNorm (x₁ - w.1, -w.2) / ε) / (C * ε ^ 2))) :=
    integrable_conv_integrand hη hε0 x₁
  let s : ℝ := B⁻¹ ^ N
  have hs : 0 < s := by positivity
  let R₁ : Set (ℝ × ℝ) := Icc (x₁ - 2 * ε) (x₁ + 2 * ε) ×ˢ Icc 0 ((2 / 1000) * s)
  have hR₁ : MeasurableSet R₁ := measurableSet_Icc.prod measurableSet_Icc
  have hR₁_fin : volume R₁ ≠ ⊤ := by
    change volume.prod volume R₁ ≠ ⊤
    rw [Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hkey : ∀ w : ℝ × ℝ,
      f w * (η (eucNorm (x₁ - w.1, -w.2) / ε) / (C * ε ^ 2)) ≠ 0 →
      w ∈ R₁ ∧ f w ≤ (1 / 2000) * s := by
    intro w hne
    have hfw_ne : f w ≠ 0 := left_ne_zero_of_mul hne
    have heta_ne : η (eucNorm (x₁ - w.1, -w.2) / ε) ≠ 0 := fun h0 =>
      right_ne_zero_of_mul hne (by rw [h0, zero_div])
    have hdist_lt : eucNorm (x₁ - w.1, -w.2) < 2 * ε := by
      by_contra hge
      push Not at hge
      have hdiv : 2 ≤ |eucNorm (x₁ - w.1, -w.2) / ε| := by
        rw [abs_of_nonneg (div_nonneg (eucNorm_nonneg _) hε0.le), le_div_iff₀ hε0]
        exact hge
      exact heta_ne (hη.2.2.2.1 _ hdiv)
    have hwu : |x₁ - w.1| ≤ 2 * ε := (abs_fst_le_eucNorm _).trans hdist_lt.le
    have hwv : |w.2| ≤ 2 * ε := by
      simpa [abs_neg] using (abs_snd_le_eucNorm (x₁ - w.1, -w.2)).trans hdist_lt.le
    have hstrip_ex : ∃ k : ℕ, B⁻¹ ^ k < w.2 ∧ w.2 < 2 * B⁻¹ ^ k := by
      by_contra hno
      exact hfw_ne (f_eq_zero_of_no_strip (not_exists.mp hno))
    obtain ⟨k, hk⟩ := hstrip_ex
    have hfw_eq : f w = fTerm k w := f_eq_fTerm hk
    have hgk_pos : 0 < g (B ^ k * w.1, B ^ k * w.2) := by
      have hpos : 0 < fTerm k w :=
        lt_of_le_of_ne (by rw [← hfw_eq]; exact f_nonneg w) (by rw [← hfw_eq]; exact Ne.symm hfw_ne)
      unfold fTerm at hpos
      exact pos_of_mul_pos_right hpos (by positivity)
    have hxk_pos : 0 < hx (B ^ k * w.1) := lt_of_lt_of_le hgk_pos (min_le_left _ _)
    obtain ⟨m, hm⟩ := hx_pos_imp hxk_pos
    have hk_gt : N + 1 ≤ k := by
      by_contra hle
      push Not at hle
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hle) with hk_lt | hk_eq
      · rcases lt_or_eq_of_le (Nat.succ_le_of_lt hk_lt) with hk2 | hk1
        · have hpow : B⁻¹ ^ N ≤ B⁻¹ ^ (k + 2) :=
            pow_le_pow_of_le_one (by positivity) (by norm_num) hk2
          have hpow' : B⁻¹ ^ (k + 2) = B⁻¹ ^ k * (B⁻¹ ^ 2) := by rw [pow_add]
          have h1 : w.2 ≤ 2 * ε := (le_abs_self w.2).trans hwv
          have h2 : 2 * ε ≤ 6000 * B⁻¹ ^ N := by linarith
          have h3 : B⁻¹ ^ k < 6000 * (B⁻¹ ^ k * (1000 : ℝ)⁻¹ ^ 2) := by
            nlinarith [hk.1, h1, h2, hpow, hpow']
          have hpos : (0 : ℝ) < B⁻¹ ^ k := by positivity
          nlinarith
        · have hNk : N = k + 1 := hk1.symm
          have hBk : (0 : ℝ) < B ^ k := by positivity
          have hmulk : B ^ k * B⁻¹ ^ k = 1 := by rw [← mul_pow, mul_inv_cancel₀ (by norm_num), one_pow]
          have hx1k : B ^ k * x₁ = 10000 * (n : ℝ) + 5000 := by
            simp only [x₁, hNk, pow_succ]
            calc B ^ k * ((P * (n : ℝ) + P / 2) * (B⁻¹ ^ k * B⁻¹))
                = (B ^ k * B⁻¹ ^ k) * ((P * (n : ℝ) + P / 2) * B⁻¹) := by ring
              _ = 10000 * (n : ℝ) + 5000 := by rw [hmulk]; norm_num; ring
          have hgap : (5000 : ℝ) ≤ |B ^ k * x₁ - P * (m : ℝ)| := by
            rw [hx1k]
            have hdiff : 10000 * (n : ℝ) + 5000 - P * (m : ℝ) =
                10000 * ((n - 1000 * m : ℤ) : ℝ) + 5000 := by push_cast; norm_num; ring
            rw [hdiff]
            rcases lt_or_ge (n - 1000 * m) 0 with hlt' | hge
            · have : ((n - 1000 * m : ℤ) : ℝ) ≤ -1 := by
                have : n - 1000 * m ≤ -1 := by omega
                exact_mod_cast this
              rw [abs_of_nonpos (by linarith)]; linarith
            · have : (0 : ℝ) ≤ ((n - 1000 * m : ℤ) : ℝ) := by exact_mod_cast hge
              rw [abs_of_nonneg (by linarith)]; linarith
          have hclose : |B ^ k * x₁ - B ^ k * w.1| ≤ 6 := by
            rw [← mul_sub, abs_mul, abs_of_pos hBk]
            calc B ^ k * |x₁ - w.1| ≤ B ^ k * (2 * ε) := mul_le_mul_of_nonneg_left hwu hBk.le
              _ ≤ B ^ k * (6000 * (B⁻¹ ^ k * B⁻¹)) := by
                  refine mul_le_mul_of_nonneg_left ?_ hBk.le
                  rw [hNk, pow_succ] at hN_hi; linarith
              _ = (B ^ k * B⁻¹ ^ k) * (6000 * B⁻¹) := by ring
              _ = 6 := by rw [hmulk]; norm_num
          have htri : |B ^ k * x₁ - P * (m : ℝ)| ≤ |B ^ k * x₁ - B ^ k * w.1| + |B ^ k * w.1 - P * (m : ℝ)| := by
            calc |B ^ k * x₁ - P * (m : ℝ)|
                = |(B ^ k * x₁ - B ^ k * w.1) + (B ^ k * w.1 - P * (m : ℝ))| := by congr 1; ring
              _ ≤ _ := abs_add_le _ _
          linarith
      · subst hk_eq
        have hBk : (0 : ℝ) < B ^ k := by positivity
        have hmulk : B ^ k * B⁻¹ ^ k = 1 := by rw [← mul_pow, mul_inv_cancel₀ (by norm_num), one_pow]
        have hx1k : B ^ k * x₁ = P * (n : ℝ) + P / 2 := by
          simp only [x₁]
          calc B ^ k * ((P * (n : ℝ) + P / 2) * B⁻¹ ^ k)
              = (B ^ k * B⁻¹ ^ k) * (P * (n : ℝ) + P / 2) := by ring
            _ = P * (n : ℝ) + P / 2 := by rw [hmulk, one_mul]
        have hgap : (5000000 : ℝ) ≤ |B ^ k * x₁ - P * (m : ℝ)| := by
          rw [hx1k]
          have hdiff : P * (n : ℝ) + P / 2 - P * (m : ℝ) =
              P * ((n - m : ℤ) : ℝ) + P / 2 := by push_cast; ring
          rw [hdiff]
          rcases lt_or_ge (n - m) 0 with hlt' | hge
          · have : ((n - m : ℤ) : ℝ) ≤ -1 := by
              have : n - m ≤ -1 := by omega
              exact_mod_cast this
            rw [abs_of_nonpos (by norm_num; linarith)]; norm_num; linarith
          · have : (0 : ℝ) ≤ ((n - m : ℤ) : ℝ) := by exact_mod_cast hge
            rw [abs_of_nonneg (by norm_num; linarith)]; norm_num; linarith
        have hclose : |B ^ k * x₁ - B ^ k * w.1| ≤ 6000 := by
          rw [← mul_sub, abs_mul, abs_of_pos hBk]
          calc B ^ k * |x₁ - w.1| ≤ B ^ k * (2 * ε) := mul_le_mul_of_nonneg_left hwu hBk.le
            _ ≤ B ^ k * (6000 * B⁻¹ ^ k) := mul_le_mul_of_nonneg_left (by linarith) hBk.le
            _ = (B ^ k * B⁻¹ ^ k) * 6000 := by ring
            _ = 6000 := by rw [hmulk, one_mul]
        have htri : |B ^ k * x₁ - P * (m : ℝ)| ≤ |B ^ k * x₁ - B ^ k * w.1| + |B ^ k * w.1 - P * (m : ℝ)| := by
          calc |B ^ k * x₁ - P * (m : ℝ)|
              = |(B ^ k * x₁ - B ^ k * w.1) + (B ^ k * w.1 - P * (m : ℝ))| := by congr 1; ring
            _ ≤ _ := abs_add_le _ _
        linarith
    have hpow_le : B⁻¹ ^ k ≤ (1 / 1000) * s := by
      have h1 : B⁻¹ ^ k ≤ B⁻¹ ^ (N + 1) :=
        pow_le_pow_of_le_one (by positivity) (by norm_num) hk_gt
      rw [pow_succ] at h1
      simp only [s]; linarith
    have hwu' := abs_le.mp hwu
    refine ⟨⟨⟨by linarith [hwu'.2], by linarith [hwu'.1]⟩,
      ⟨by linarith [hk.1, show (0 : ℝ) < B⁻¹ ^ k by positivity], by linarith [hk.2, hpow_le]⟩⟩, ?_⟩
    rw [hfw_eq]
    unfold fTerm
    have hgle : g (B ^ k * w.1, B ^ k * w.2) ≤ 1 / 2 := g_le_half _
    have hgnn : 0 ≤ g (B ^ k * w.1, B ^ k * w.2) := g_nonneg _
    nlinarith
  have heq_set : (∫ w : ℝ × ℝ, f w * (η (eucNorm (x₁ - w.1, -w.2) / ε) / (C * ε ^ 2))) =
      ∫ w in R₁, f w * (η (eucNorm (x₁ - w.1, -w.2) / ε) / (C * ε ^ 2)) := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero]
    intro w hw
    by_contra hne
    exact hw (hkey w hne).1
  rw [heq_set]
  have hle_const : (∫ w in R₁, f w * (η (eucNorm (x₁ - w.1, -w.2) / ε) / (C * ε ^ 2))) ≤
      ∫ _ in R₁, ((1 / 2000) * s) * (1 / (C * ε ^ 2)) := by
    refine setIntegral_mono_on hint.integrableOn (integrableOn_const hR₁_fin) hR₁ fun w _ => ?_
    by_cases hne : f w * (η (eucNorm (x₁ - w.1, -w.2) / ε) / (C * ε ^ 2)) = 0
    · rw [hne]; positivity
    · exact mul_le_mul (hkey w hne).2
        (div_le_div_of_nonneg_right (hη.2.1 _).2 (by positivity))
        (div_nonneg (hη.2.1 _).1 (by positivity)) (by positivity)
  have hvol_val : (∫ _ in R₁, ((1 / 2000) * s) * (1 / (C * ε ^ 2))) ≤
      (1 / (C * ε ^ 2)) * (24 / 2000) * B⁻¹ ^ (3 * N) := by
    rw [setIntegral_const, smul_eq_mul, Measure.real_def]
    have hvolR₁ : (volume R₁).toReal = (4 * ε) * ((2 / 1000) * s) := by
      change (volume.prod volume R₁).toReal = _
      rw [Measure.prod_prod, Real.volume_Icc, Real.volume_Icc, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal (by linarith)]
      ring
    rw [hvolR₁, show B⁻¹ ^ (3 * N) = s ^ 3 by simp only [s]; rw [pow_mul']]
    have h4ε : 4 * ε ≤ 12000 * s := by linarith [show ε ≤ 3000 * s from hN_hi]
    have hfac : 0 ≤ ((2 / 1000) * s) * (((1 / 2000) * s) * (1 / (C * ε ^ 2))) := by positivity
    calc (4 * ε) * ((2 / 1000) * s) * (((1 / 2000) * s) * (1 / (C * ε ^ 2)))
        = (4 * ε) * (((2 / 1000) * s) * (((1 / 2000) * s) * (1 / (C * ε ^ 2)))) := by ring
      _ ≤ (12000 * s) * (((2 / 1000) * s) * (((1 / 2000) * s) * (1 / (C * ε ^ 2)))) :=
          mul_le_mul_of_nonneg_right h4ε hfac
      _ = (1 / (C * ε ^ 2)) * (24 / 2000) * s ^ 3 := by ring
  exact hle_const.trans hvol_val

private noncomputable abbrev c₀ : ℝ := 1 / (16 * 9000000 * 10)

private lemma integral_abs_deriv_ge {η : ℝ → ℝ} (hη : IsStandardRadialCutoff η)
    {ε : ℝ} (hε0 : 0 < ε) (hε3 : ε ≤ 3) :
    c₀ ≤ ∫ t in Ioc (0 : ℝ) P, |deriv (fun x => mollify η f ε (x, 0)) t| := by
  obtain ⟨N, hN_lo, hN_hi⟩ := exists_scale hε0 hε3
  set C : ℝ := ∫ z : ℝ × ℝ, η (eucNorm z)
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (one_le_C_and_le_sixteen hη).1
  have hC_le : C ≤ 16 := (one_le_C_and_le_sixteen hη).2
  let F : ℝ → ℝ := fun x => mollify η f ε (x, 0)
  have hF_diff : ∀ x : ℝ, DifferentiableAt ℝ F x := differentiableAt_mollify_x hη hε0
  have hF'_meas : AEStronglyMeasurable (deriv F) volume :=
    aestronglyMeasurable_deriv F volume
  have hF'_le : ∀ x : ℝ, |deriv F x| ≤ 1 := abs_deriv_mollify_le_one hη hε0
  have hF'_int : ∀ a b : ℝ, IntervalIntegrable (deriv F) volume a b := fun a b => by
    rw [intervalIntegrable_iff]
    refine (integrableOn_const (C := (1 : ℝ)) (hs := by
      rw [Real.volume_uIoc]; exact ENNReal.ofReal_ne_top)).mono' hF'_meas.restrict
      (Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using hF'_le x)
  have hAbs_int : ∀ a b : ℝ, IntervalIntegrable (fun t => |deriv F t|) volume a b := fun a b =>
    (hF'_int a b).abs
  let M : ℕ := 1000 ^ N
  let step : ℝ := P * B⁻¹ ^ N
  let pt : ℕ → ℝ := fun k => (k : ℝ) * step
  have hpt0 : pt 0 = 0 := by simp [pt]
  have hptM : pt M = P := by
    simp only [pt, M, step]
    push_cast
    change B ^ N * (P * B⁻¹ ^ N) = P
    rw [mul_comm (B ^ N), mul_assoc, ← mul_pow, inv_mul_cancel₀ (by norm_num), one_pow, mul_one]
  have hsub : ∀ k : ℕ, c₀ * B⁻¹ ^ N ≤ ∫ t in pt k..pt (k + 1), |deriv F t| := by
    intro k
    let x₀ : ℝ := P * B⁻¹ ^ N * ((k : ℤ) : ℝ)
    let x₁ : ℝ := (P * ((k : ℤ) : ℝ) + P / 2) * B⁻¹ ^ N
    have hx₀_eq : x₀ = pt k := by simp only [x₀, pt, step]; push_cast; ring
    have hx₁_le : x₁ ≤ pt (k + 1) := by
      simp only [x₁, pt, step]; push_cast
      have : (0 : ℝ) < B⁻¹ ^ N := by positivity
      nlinarith
    have hx₀_le_x₁ : x₀ ≤ x₁ := by
      simp only [x₀, x₁]
      have : (0 : ℝ) < B⁻¹ ^ N := by positivity
      nlinarith
    have hlo : (1 / (C * ε ^ 2)) * (1 / 8) * B⁻¹ ^ (3 * N) ≤ F x₀ :=
      mollify_lower_at_peak hη hε0 hN_lo (k : ℤ)
    have hhi : F x₁ ≤ (1 / (C * ε ^ 2)) * (24 / 2000) * B⁻¹ ^ (3 * N) :=
      mollify_upper_at_valley hη hε0 hN_hi (k : ℤ)
    have hdiff_val : c₀ * B⁻¹ ^ N ≤ F x₀ - F x₁ := by
      have h1 : (1 / (C * ε ^ 2)) * (1 / 10) * B⁻¹ ^ (3 * N) ≤ F x₀ - F x₁ := by
        have hpos_fac : 0 ≤ (1 / (C * ε ^ 2)) * B⁻¹ ^ (3 * N) := by positivity
        linarith
      have hCε : C * ε ^ 2 ≤ 16 * (9000000 * B⁻¹ ^ (2 * N)) := by
        have hε2 : ε ^ 2 ≤ 9000000 * B⁻¹ ^ (2 * N) := by
          have : (3000 * B⁻¹ ^ N) ^ 2 = 9000000 * B⁻¹ ^ (2 * N) := by
            rw [mul_pow, ← pow_mul, mul_comm N 2]; norm_num
          nlinarith [hN_hi, hε0]
        exact mul_le_mul hC_le hε2 (sq_nonneg ε) (by norm_num)
      have hCε' : C * ε ^ 2 ≤ 16 * 9000000 * B⁻¹ ^ (2 * N) := by linarith
      have hinv : 1 / (16 * 9000000 * B⁻¹ ^ (2 * N)) ≤ 1 / (C * ε ^ 2) :=
        one_div_le_one_div_of_le (mul_pos hC_pos (sq_pos_of_pos hε0)) hCε'
      have h32 : B⁻¹ ^ (3 * N) = B⁻¹ ^ (2 * N) * B⁻¹ ^ N := by
        rw [← pow_add]; congr 1; ring
      calc c₀ * B⁻¹ ^ N
          = (1 / (16 * 9000000 * B⁻¹ ^ (2 * N))) * (1 / 10) * B⁻¹ ^ (3 * N) := by
            simp only [c₀]; rw [h32]
            have h2N : (B⁻¹ ^ (2 * N)) ≠ 0 := by positivity
            field_simp [h2N]
        _ ≤ (1 / (C * ε ^ 2)) * (1 / 10) * B⁻¹ ^ (3 * N) := by gcongr
        _ ≤ F x₀ - F x₁ := h1
    have hftc : ∫ t in x₀..x₁, deriv F t = F x₁ - F x₀ :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => (hF_diff x).hasDerivAt)
        (hF'_int x₀ x₁)
    have hsub_int : F x₀ - F x₁ ≤ ∫ t in x₀..x₁, |deriv F t| := calc
      F x₀ - F x₁ = -(F x₁ - F x₀) := by ring
      _ ≤ |F x₁ - F x₀| := neg_le_abs _
      _ = |∫ t in x₀..x₁, deriv F t| := by rw [hftc]
      _ ≤ ∫ t in x₀..x₁, |deriv F t| :=
          intervalIntegral.abs_integral_le_integral_abs hx₀_le_x₁
    have hmono : ∫ t in x₀..x₁, |deriv F t| ≤ ∫ t in x₀..pt (k + 1), |deriv F t| := by
      rw [← intervalIntegral.integral_add_adjacent_intervals (hAbs_int x₀ x₁)
        (hAbs_int x₁ (pt (k + 1)))]
      have hnn2 : 0 ≤ ∫ t in x₁..pt (k + 1), |deriv F t| :=
        intervalIntegral.integral_nonneg hx₁_le fun _ _ => abs_nonneg _
      linarith
    rw [← hx₀_eq]
    exact hdiff_val.trans (hsub_int.trans hmono)
  have hsum_eq : ∑ k ∈ Finset.range M, (∫ t in pt k..pt (k + 1), |deriv F t|) =
      ∫ t in (0 : ℝ)..P, |deriv F t| := by
    rw [intervalIntegral.sum_integral_adjacent_intervals (fun k _ => hAbs_int (pt k) (pt (k + 1))),
      hpt0, hptM]
  have hsum_ge : c₀ ≤ ∑ k ∈ Finset.range M, (∫ t in pt k..pt (k + 1), |deriv F t|) := by
    calc c₀ = (M : ℝ) * (c₀ * B⁻¹ ^ N) := by
          simp only [M]; push_cast
          change c₀ = B ^ N * (c₀ * B⁻¹ ^ N)
          rw [mul_comm (B ^ N), mul_assoc, ← mul_pow, inv_mul_cancel₀ (by norm_num),
            one_pow, mul_one]
      _ = ∑ _k ∈ Finset.range M, (c₀ * B⁻¹ ^ N) := by simp
      _ ≤ ∑ k ∈ Finset.range M, (∫ t in pt k..pt (k + 1), |deriv F t|) :=
          Finset.sum_le_sum fun k _ => hsub k
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ P)] at hsum_eq
  linarith

/-! ### Part 4: Main theorem via Dominated Convergence -/

theorem solution_main :
    ∃ f : ℝ × ℝ → ℝ,
      (∀ p q : ℝ × ℝ, |f p - f q| ≤ eucNorm (p - q)) ∧
      (∀ x : ℝ, f (x, 0) = 0) ∧
      ∀ η : ℝ → ℝ, IsStandardRadialCutoff η →
        ∀ ε : ℕ → ℝ, (∀ j, 0 < ε j) → Filter.Tendsto ε Filter.atTop (nhds 0) →
          ¬ (∀ᵐ x : ℝ,
              Filter.Tendsto (fun j => deriv (fun t => mollify η f (ε j) (t, 0)) x)
                Filter.atTop (nhds (deriv (fun t => f (t, 0)) x))) := by
  refine ⟨f, f_lip_euc, f_zero_y, fun η hη ε hε_pos hε_tend hae => ?_⟩
  have hderiv_f : ∀ x : ℝ, deriv (fun t => f (t, 0)) x = 0 := fun x => by
    simp [f_zero_y]
  simp_rw [hderiv_f] at hae
  let μ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) P)
  have hmeas : ∀ j : ℕ, AEStronglyMeasurable
      (fun x => |deriv (fun t => mollify η f (ε j) (t, 0)) x|) μ := fun j =>
    (aestronglyMeasurable_deriv (fun t => mollify η f (ε j) (t, 0)) volume).norm.restrict
  have hbound : ∀ j : ℕ, ∀ᵐ x ∂μ,
      ‖|deriv (fun t => mollify η f (ε j) (t, 0)) x|‖ ≤ (1 : ℝ) := fun j =>
    Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_abs]
      exact abs_deriv_mollify_le_one hη (hε_pos j) x
  have hbound_int : Integrable (fun _ : ℝ => (1 : ℝ)) μ :=
    integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
  have hlim_ae : ∀ᵐ x ∂μ,
      Tendsto (fun j => |deriv (fun t => mollify η f (ε j) (t, 0)) x|) atTop (nhds 0) := by
    filter_upwards [ae_restrict_of_ae hae] with x hx
    simpa using hx.abs
  have htend_int : Tendsto (fun j => ∫ x in Ioc (0 : ℝ) P,
      |deriv (fun t => mollify η f (ε j) (t, 0)) x|) atTop (nhds 0) := by
    simpa using tendsto_integral_of_dominated_convergence (fun _ : ℝ => (1 : ℝ))
      hmeas hbound_int hbound hlim_ae
  have hev_le3 : ∀ᶠ j in atTop, ε j ≤ 3 :=
    hε_tend.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 3))
  have hev_small : ∀ᶠ j in atTop,
      (∫ x in Ioc (0 : ℝ) P, |deriv (fun t => mollify η f (ε j) (t, 0)) x|) < c₀ :=
    htend_int.eventually (Iio_mem_nhds (by norm_num [c₀]))
  obtain ⟨j, hj3, hjsmall⟩ := (hev_le3.and hev_small).exists
  have hge := integral_abs_deriv_ge hη (hε_pos j) hj3
  linarith

end MO492309Proof

theorem OMA.solution : type_of% @OMA.S_mo_492309.main := MO492309Proof.solution_main
