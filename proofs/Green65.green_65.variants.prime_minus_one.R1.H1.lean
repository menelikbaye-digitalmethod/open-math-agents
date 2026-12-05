import OMAReductions.R_Green65_green_65_variants_prime_minus_one_R1

-- Step Green65.green_65.variants.prime_minus_one.R1.H1: hypothesis H1 of reduction Green65.green_65.variants.prime_minus_one.R1
-- Credit: @Pawnpusher1245
-- Green, Proposition 12.1 (arXiv:2206.08001), assembled from five lemmas.

open Real Finset Filter
open scoped Pointwise

namespace G65H1

lemma L12_bern (n : ℝ) (hn : 1 ≤ n) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    p * n ^ (p - 1) ≤ n ^ p - (n - 1) ^ p := by
  have hnpos : 0 < n := by linarith
  have hs : (-1 : ℝ) ≤ -(1 / n) := by
    rw [neg_le_neg_iff, div_le_one hnpos]; exact hn
  have h := rpow_one_add_le_one_add_mul_self hs hp0 hp1
  have he : n - 1 = n * (1 + -(1 / n)) := by field_simp; ring
  rw [he, mul_rpow hnpos.le (by linarith [show 1 / n ≤ 1 from (div_le_one hnpos).2 hn]),
    rpow_sub_one hnpos.ne']
  have hnp : 0 < n ^ p := rpow_pos_of_pos hnpos p
  have := mul_le_mul_of_nonneg_left h hnp.le
  have h2 : n ^ p * (1 + p * -(1 / n)) = n ^ p - p * (n ^ p / n) := by field_simp; ring
  linarith

lemma L12_sum (p : ℝ) (hp0 : 0 < p) (hp1 : p ≤ 1) (N : ℕ) :
    ∑ n ∈ Icc 1 N, (n : ℝ) ^ (p - 1) ≤ (N : ℝ) ^ p / p := by
  induction N with
  | zero => simp [zero_rpow hp0.ne']
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have hb := L12_bern ((k + 1 : ℕ) : ℝ) (by simp) p hp0.le hp1
    push_cast at hb ⊢
    simp only [add_sub_cancel_right] at hb
    rw [le_div_iff₀ hp0] at ih ⊢
    nlinarith

/-- H1 conjunct 1 (Green Prop 12.1 item 2): lower bound for the total weight. -/
theorem L1 : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
  let M : ℝ := N
  let Y := M / (2 * log M)
  let w : ℕ → ℝ := fun n => exp (-(n / Y)) / √(n / Y)
  let e : ℝ → ℂ := fun t => Complex.exp (2 * π * Complex.I * t)
  let S := Icc 1 N
  M / log M ≤ C * ∑ n ∈ S, w n := by
  refine ⟨4 * exp 1, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 64] with N hN
  intro M Y w S
  have hM : (64 : ℝ) ≤ M := by simp only [M]; exact_mod_cast hN
  have hMpos : 0 < M := by linarith
  have hlog : 1 ≤ log M := by
    rw [← log_exp 1]
    exact log_le_log (exp_pos 1) (by linarith [exp_one_lt_d9])
  have hsq8 : 8 ≤ √M := by
    rw [le_sqrt (by norm_num) hMpos.le]; linarith
  have hlogsq : log M ≤ 2 * (√M - 1) := by
    have h1 := log_le_sub_one_of_pos (sqrt_pos.2 hMpos)
    rw [log_sqrt hMpos.le] at h1
    linarith
  have hsqsq : √M * √M = M := mul_self_sqrt hMpos.le
  have hY2 : 2 ≤ Y := by
    simp only [Y]; rw [le_div_iff₀ (by positivity)]; nlinarith
  have hYM : Y ≤ M := by
    simp only [Y]; rw [div_le_iff₀ (by positivity)]; nlinarith
  have hYpos : 0 < Y := by linarith
  set K := ⌊Y⌋₊ with hK
  have hKN : K ≤ N := Nat.floor_le_of_le (by simpa [M] using hYM)
  have hKY : (K : ℝ) ≤ Y := Nat.floor_le hYpos.le
  have hYK : Y < K + 1 := Nat.lt_floor_add_one Y
  have hwnn : ∀ n : ℕ, 0 ≤ w n := fun n => by
    simp only [w]; exact div_nonneg (exp_pos _).le (sqrt_nonneg _)
  have hsub : Icc 1 K ⊆ S := by
    intro n hn; simp only [S, Finset.mem_Icc] at hn ⊢; omega
  have h1 : ∑ n ∈ Icc 1 K, w n ≤ ∑ n ∈ S, w n :=
    sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => hwnn n)
  have h2 : ∑ n ∈ Icc 1 K, exp (-1 : ℝ) ≤ ∑ n ∈ Icc 1 K, w n := by
    apply sum_le_sum
    intro n hn
    simp only [Finset.mem_Icc] at hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn.1
    have hnK : (n : ℝ) ≤ K := by exact_mod_cast hn.2
    have hpos : 0 < (n : ℝ) / Y := div_pos (by linarith) hYpos
    have hle1 : (n : ℝ) / Y ≤ 1 := (div_le_one hYpos).2 (by linarith)
    have hsq : √((n : ℝ) / Y) ≤ 1 := sqrt_le_one.mpr hle1
    have hsqpos : 0 < √((n : ℝ) / Y) := sqrt_pos.2 hpos
    simp only [w]
    calc exp (-1 : ℝ) = exp (-1) / 1 := by ring
      _ ≤ exp (-((n : ℝ) / Y)) / √((n : ℝ) / Y) :=
          div_le_div₀ (exp_pos _).le (exp_le_exp.2 (by linarith)) hsqpos hsq
  rw [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul] at h2
  have hee : exp 1 * exp (-1) = 1 := by rw [← exp_add]; norm_num
  have hMY : M / log M = 2 * Y := by simp only [Y]; field_simp
  rw [hMY]
  have hexp : 0 < exp 1 := exp_pos 1
  calc 2 * Y ≤ 4 * K := by linarith
    _ = 4 * exp 1 * (K * exp (-1)) := by rw [mul_comm (K : ℝ), ← mul_assoc, mul_assoc 4, hee]; ring
    _ ≤ 4 * exp 1 * ∑ n ∈ S, w n := by
        apply mul_le_mul_of_nonneg_left _ (by positivity); linarith

/-- H1 conjunct 2a (Green Prop 12.1 item 1): weighted sum with n^(-σ). -/
theorem L2 : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
  let M : ℝ := N
  let Y := M / (2 * log M)
  let w : ℕ → ℝ := fun n => exp (-(n / Y)) / √(n / Y)
  let e : ℝ → ℂ := fun t => Complex.exp (2 * π * Complex.I * t)
  let S := Icc 1 N
  ∀ σ : ℝ, 0 ≤ σ → σ ≤ 1 / 48 → ∑ n ∈ S, (n : ℝ) ^ (-σ) * w n ≤ C * M ^ (1 - σ) := by
  refine ⟨3, by norm_num, ?_⟩
  filter_upwards [eventually_ge_atTop 3] with N hN
  intro M Y w S σ hσ0 hσ1
  have hM3 : (3 : ℝ) ≤ M := by simp only [M]; exact_mod_cast hN
  have hMpos : 0 < M := by linarith
  have hlog : 1 ≤ log M := by
    rw [← log_exp 1]
    exact log_le_log (exp_pos 1) (by linarith [exp_one_lt_d9])
  have hYpos : 0 < Y := by simp only [Y]; positivity
  have hYM : Y ≤ M := by
    simp only [Y]; rw [div_le_iff₀ (by positivity)]; nlinarith
  set p : ℝ := 1 / 2 - σ with hp
  have hp0 : 0 < p := by linarith
  have hp1 : p ≤ 1 := by linarith
  have key : ∀ n ∈ S, (n : ℝ) ^ (-σ) * w n ≤ √Y * (n : ℝ) ^ (p - 1) := by
    intro n hn
    simp only [S, Finset.mem_Icc] at hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn.1
    have hnpos : (0 : ℝ) < n := by linarith
    have hw : w n ≤ √Y / (n : ℝ) ^ (1 / (2 : ℝ)) := by
      simp only [w]
      have hsq : 0 < √((n : ℝ) / Y) := sqrt_pos.2 (div_pos hnpos hYpos)
      calc exp (-((n : ℝ) / Y)) / √((n : ℝ) / Y) ≤ 1 / √((n : ℝ) / Y) := by
            apply div_le_div_of_nonneg_right _ hsq.le
            rw [exp_le_one_iff]; linarith [div_pos hnpos hYpos]
        _ = √Y / (n : ℝ) ^ (1 / (2 : ℝ)) := by
            rw [sqrt_div' _ hYpos.le, one_div_div, sqrt_eq_rpow (n : ℝ)]
    calc (n : ℝ) ^ (-σ) * w n ≤ (n : ℝ) ^ (-σ) * (√Y / (n : ℝ) ^ (1 / (2 : ℝ))) :=
          mul_le_mul_of_nonneg_left hw (rpow_nonneg hnpos.le _)
      _ = √Y * ((n : ℝ) ^ (-σ) / (n : ℝ) ^ (1 / (2 : ℝ))) := by ring
      _ = √Y * (n : ℝ) ^ (p - 1) := by
          rw [← rpow_sub hnpos]; congr 2; rw [hp]; ring
  calc ∑ n ∈ S, (n : ℝ) ^ (-σ) * w n ≤ ∑ n ∈ S, √Y * (n : ℝ) ^ (p - 1) := sum_le_sum key
    _ = √Y * ∑ n ∈ Icc 1 N, (n : ℝ) ^ (p - 1) := by rw [← mul_sum]
    _ ≤ √M * (M ^ p / p) := by
        apply mul_le_mul (sqrt_le_sqrt hYM) (L12_sum p hp0 hp1 N)
          (sum_nonneg fun n _ => rpow_nonneg (Nat.cast_nonneg n) _) (sqrt_nonneg _)
    _ ≤ √M * (M ^ p * 3) := by
        apply mul_le_mul_of_nonneg_left _ (sqrt_nonneg _)
        rw [div_le_iff₀ hp0]
        have : 0 < M ^ p := rpow_pos_of_pos hMpos p
        nlinarith
    _ = 3 * M ^ (1 - σ) := by
        rw [sqrt_eq_rpow, show (1 : ℝ) - σ = 1 / 2 + p by rw [hp]; ring, rpow_add hMpos]
        ring


lemma L3_sin_lb (δ : ℝ) (h : |δ| ≤ 1 / 2) : 2 * |δ| ≤ |Real.sin (π * δ)| := by
  rcases le_total 0 δ with hd | hd
  · rw [abs_of_nonneg hd]
    have h1 := Real.mul_le_sin (x := π * δ) (by positivity) (by
      rw [abs_of_nonneg hd] at h; nlinarith [Real.pi_pos])
    have h2 : 2 / π * (π * δ) = 2 * δ := by field_simp
    rw [h2] at h1
    exact h1.trans (le_abs_self _)
  · rw [abs_of_nonpos hd]
    have h1 := Real.mul_le_sin (x := π * (-δ)) (by nlinarith [Real.pi_pos]) (by
      rw [abs_of_nonpos hd] at h; nlinarith [Real.pi_pos])
    have h2 : 2 / π * (π * (-δ)) = 2 * (-δ) := by field_simp
    have h3 : π * -δ = -(π * δ) := by ring
    rw [h2, h3, Real.sin_neg] at h1
    exact h1.trans (neg_le_abs _)

lemma L3_e_sub_one (η : ℝ) :
    4 * |η - round η| ≤ ‖Complex.exp (2 * π * Complex.I * η) - 1‖ := by
  have : (2 * π * Complex.I * η : ℂ) = Complex.I * ((2 * π * η : ℝ) : ℂ) := by
    push_cast; ring
  rw [this, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul]
  have h3 : 2 * π * η / 2 = π * (η - round η) + (round η : ℤ) * π := by ring
  rw [h3, Real.sin_add_int_mul_pi, abs_mul]
  have h1 : |((-1 : ℝ) ^ round η)| = 1 := by simp
  rw [h1, one_mul]
  have := L3_sin_lb (η - round η) (abs_sub_round η)
  rw [abs_two]; linarith

lemma L3_geom (η δ : ℝ) (hδ : 0 < δ) (hη : δ < |η - round η|) (m k : ℕ) :
    ‖∑ j ∈ range k, Complex.exp (2 * π * Complex.I * ((η * ((m + j : ℕ) : ℝ) : ℝ) : ℂ))‖ ≤
      1 / (2 * δ) := by
  set z := Complex.exp (2 * π * Complex.I * η) with hz
  have hz1 : ‖z‖ = 1 := by
    rw [hz]
    have : (2 * π * Complex.I * η : ℂ) = ((2 * π * η : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [this]; exact Complex.norm_exp_ofReal_mul_I _
  have hterm : ∀ j : ℕ, Complex.exp (2 * π * Complex.I * ((η * ((m + j : ℕ) : ℝ) : ℝ) : ℂ)) =
      z ^ m * z ^ j := by
    intro j
    rw [← pow_add, hz, ← Complex.exp_nat_mul]
    congr 1; push_cast; ring
  simp_rw [hterm, ← mul_sum]
  rw [norm_mul, norm_pow, hz1, one_pow, one_mul]
  have hg := geom_sum_mul z k
  have h4 := L3_e_sub_one η
  rw [← hz] at h4
  have hpos : 0 < ‖z - 1‖ := by linarith
  have hnum : ‖z ^ k - 1‖ ≤ 2 := by
    calc ‖z ^ k - 1‖ ≤ ‖z ^ k‖ + ‖(1:ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_pow, hz1]; norm_num
  have h5 : ‖∑ i ∈ range k, z ^ i‖ * ‖z - 1‖ ≤ 2 := by rw [← norm_mul, hg]; exact hnum
  rw [le_div_iff₀ (by positivity)]
  nlinarith [norm_nonneg (∑ i ∈ range k, z ^ i)]

lemma L3_abel (f h : ℕ → ℂ) (L : ℕ) (B : ℝ) (hB : ∀ k, ‖∑ j ∈ range k, h j‖ ≤ B) :
    ‖∑ i ∈ range L, f i * h i‖ ≤
      B * (‖f (L - 1)‖ + ∑ i ∈ range (L - 1), ‖f (i + 1) - f i‖) := by
  have := Finset.sum_range_by_parts f h L
  simp only [smul_eq_mul] at this
  rw [this]
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  calc _ ≤ ‖f (L - 1) * ∑ j ∈ range L, h j‖ +
        ‖∑ i ∈ range (L - 1), (f (i + 1) - f i) * ∑ j ∈ range (i + 1), h j‖ := norm_sub_le _ _
    _ ≤ ‖f (L - 1)‖ * B + ∑ i ∈ range (L - 1), ‖f (i + 1) - f i‖ * B := by
        gcongr
        · rw [norm_mul]; gcongr; exact hB _
        · refine (norm_sum_le _ _).trans ?_
          gcongr with i hi
          rw [norm_mul]; gcongr; exact hB _
    _ = _ := by rw [← sum_mul]; ring

lemma L3_cpow_diff (n : ℕ) (hn : 1 ≤ n) (s : ℂ) (hre : s.re ≤ 0) (hs : ‖s‖ ≤ n) :
    ‖((n + 1 : ℕ) : ℂ) ^ s - (n : ℂ) ^ s‖ ≤ 2 * ‖s‖ / n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  set u : ℝ := Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) with hu
  have hu0 : 0 ≤ u := by
    rw [hu, sub_nonneg]; apply Real.log_le_log hn0; push_cast; linarith
  have hu1 : u ≤ 1 / n := by
    rw [hu, ← Real.log_div (by positivity) hn0.ne']
    refine (Real.log_le_sub_one_of_pos (by positivity)).trans (le_of_eq ?_)
    push_cast; field_simp; ring
  have e1 : ((n + 1 : ℕ) : ℂ) ^ s = (n : ℂ) ^ s * Complex.exp ((u : ℂ) * s) := by
    rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast (Nat.succ_ne_zero n)),
      Complex.cpow_def_of_ne_zero (by exact_mod_cast (by omega : n ≠ 0)), ← Complex.exp_add]
    congr 1
    rw [hu, ← Complex.natCast_log, ← Complex.natCast_log]; push_cast; ring
  have hnorm1 : ‖(n : ℂ) ^ s‖ ≤ 1 := by
    rw [Complex.norm_natCast_cpow_of_pos (by omega)]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn) hre
  have hus : ‖(u : ℂ) * s‖ ≤ ‖s‖ / n := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hu0]
    calc u * ‖s‖ ≤ 1 / n * ‖s‖ := by gcongr
      _ = ‖s‖ / n := by ring
  have hus1 : ‖(u : ℂ) * s‖ ≤ 1 := hus.trans (by rw [div_le_one hn0]; exact hs)
  rw [e1, ← mul_sub_one, norm_mul]
  calc ‖(n : ℂ) ^ s‖ * ‖Complex.exp (↑u * s) - 1‖ ≤ 1 * (2 * ‖(u : ℂ) * s‖) := by
        gcongr
        exact Complex.norm_exp_sub_one_le hus1
    _ ≤ 1 * (2 * (‖s‖ / n)) := by gcongr
    _ = 2 * ‖s‖ / n := by ring

lemma L3_w_nonneg (Y x : ℝ) : 0 ≤ exp (-(x / Y)) / √(x / Y) := by positivity

lemma L3_w_le (Y x : ℝ) (hY : 0 < Y) (hx : 0 < x) : exp (-(x / Y)) / √(x / Y) ≤ √Y / √x := by
  have h1 : exp (-(x / Y)) ≤ 1 := by
    rw [Real.exp_le_one_iff]; have : 0 < x / Y := by positivity
    linarith
  have h2 : 0 < √(x / Y) := Real.sqrt_pos.mpr (by positivity)
  calc exp (-(x / Y)) / √(x / Y) ≤ 1 / √(x / Y) := by gcongr
    _ = √Y / √x := by
      rw [Real.sqrt_div hx.le]
      have : 0 < √x := Real.sqrt_pos.mpr hx
      have : 0 < √Y := Real.sqrt_pos.mpr hY
      field_simp

lemma L3_w_anti (Y a b : ℝ) (hY : 0 < Y) (ha : 0 < a) (hab : a ≤ b) :
    exp (-(b / Y)) / √(b / Y) ≤ exp (-(a / Y)) / √(a / Y) := by
  have h2 : 0 < √(a / Y) := Real.sqrt_pos.mpr (by positivity)
  apply div_le_div₀ (by positivity)
  · apply Real.exp_le_exp.mpr; have : a / Y ≤ b / Y := by gcongr
    linarith
  · exact h2
  · apply Real.sqrt_le_sqrt; gcongr

lemma L3_sqrt_sum (T : ℕ) : ∑ n ∈ Icc 1 T, 1 / √(n : ℝ) ≤ 2 * √(T : ℝ) := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have ha : 0 ≤ √(T : ℝ) := Real.sqrt_nonneg _
    have hb : 0 < √((T + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
    have hab : √((T + 1 : ℕ) : ℝ) ^ 2 = √(T : ℝ) ^ 2 + 1 := by
      rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]; push_cast; ring
    have key : 1 / √((T + 1 : ℕ) : ℝ) ≤ 2 * √((T + 1 : ℕ) : ℝ) - 2 * √(T : ℝ) := by
      rw [div_le_iff₀ hb]
      nlinarith [sq_nonneg (√((T + 1 : ℕ) : ℝ) - √(T : ℝ))]
    linarith

lemma L3_norm_e (t : ℝ) : ‖Complex.exp (2 * π * Complex.I * t)‖ = 1 := by
  have : (2 * π * Complex.I * t : ℂ) = ((2 * π * t : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [this]; exact Complex.norm_exp_ofReal_mul_I _

lemma L3_rpow24 (M : ℝ) (hM : 0 ≤ M) (a : ℕ) :
    M ^ ((a : ℝ) / 24) = (M ^ (1 / 24 : ℝ)) ^ a := by
  rw [← Real.rpow_mul_natCast hM]; congr 1; ring

lemma L3_x_ge (M x : ℝ) (hx0 : 0 ≤ x) (hx : x ^ 24 = M) (hM : (2 : ℝ) ^ 24 ≤ M) : 2 ≤ x := by
  by_contra h
  have : x ^ 24 < 2 ^ 24 := pow_lt_pow_left₀ (not_le.mp h) hx0 (by norm_num)
  linarith

lemma L3_sqrt_pow (x : ℝ) (hx : 0 ≤ x) (k : ℕ) : √(x ^ (2 * k)) = x ^ k := by
  rw [pow_mul', Real.sqrt_sq (by positivity)]

lemma L3_step (W : ℕ → ℝ) (s : ℂ) (n : ℕ) (hn : 1 ≤ n) (hre : s.re ≤ 0) (hs : ‖s‖ ≤ n)
    (h0 : 0 ≤ W (n + 1)) (ha : W (n + 1) ≤ W n) :
    ‖((n + 1 : ℕ) : ℂ) ^ s * (W (n + 1) : ℂ) - (n : ℂ) ^ s * (W n : ℂ)‖ ≤
      (W n - W (n + 1)) + W n * (2 * ‖s‖ / n) := by
  have e : ((n + 1 : ℕ) : ℂ) ^ s * (W (n + 1) : ℂ) - (n : ℂ) ^ s * (W n : ℂ) =
      ((n + 1 : ℕ) : ℂ) ^ s * ((W (n + 1) - W n : ℝ) : ℂ) +
        (W n : ℂ) * (((n + 1 : ℕ) : ℂ) ^ s - (n : ℂ) ^ s) := by
    push_cast; ring
  have h1 : ‖((n + 1 : ℕ) : ℂ) ^ s‖ ≤ 1 := by
    rw [Complex.norm_natCast_cpow_of_pos (by omega)]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast (by omega : 1 ≤ n + 1)) hre
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)]
  have h2 := L3_cpow_diff n hn s hre hs
  have h3 : 0 ≤ W n - W (n + 1) := by linarith
  gcongr
  · calc ‖((n + 1 : ℕ) : ℂ) ^ s‖ * -(W (n + 1) - W n) ≤ 1 * -(W (n + 1) - W n) := by
          gcongr; linarith
      _ = W n - W (n + 1) := by ring
  · linarith

/-- H1 minor-arc bound (Green Prop 12.1 item 3). -/
theorem L3 : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
  let M : ℝ := N
  let Y := M / (2 * log M)
  let w : ℕ → ℝ := fun n => exp (-(n / Y)) / √(n / Y)
  let e : ℝ → ℂ := fun t => Complex.exp (2 * π * Complex.I * t)
  let S := Icc 1 N
  ∀ σ γ η : ℝ, 0 ≤ σ → σ ≤ 1 / 48 → |γ| ≤ M ^ (1 / 8 : ℝ) →
    M ^ (-(1 / 2) : ℝ) < |η - round η| →
    ‖∑ n ∈ S, (n : ℂ) ^ (⟨-σ, γ⟩ : ℂ) * w n * e (η * n)‖ ≤ C * M ^ (11 / 12 : ℝ) := by
  refine ⟨10, by norm_num, ?_⟩
  filter_upwards [eventually_ge_atTop (2 ^ 24)] with N hN
  intro M Y w e S σ γ η hσ0 hσ1 hγ hη
  have hM : (2 : ℝ) ^ 24 ≤ M := by show (2 : ℝ) ^ 24 ≤ (N : ℝ); exact_mod_cast hN
  have hM0 : 0 ≤ M := by linarith
  set x : ℝ := M ^ (1 / 24 : ℝ) with hxdef
  have hx0 : 0 ≤ x := Real.rpow_nonneg hM0 _
  have hpow : ∀ a : ℕ, M ^ ((a : ℝ) / 24) = x ^ a := fun a => L3_rpow24 M hM0 a
  have hx24 : x ^ 24 = M := by rw [← hpow 24]; norm_num
  have hx2 : 2 ≤ x := L3_x_ge M x hx0 hx24 hM
  have hx1 : 1 ≤ x := by linarith
  have h3 : M ^ (1 / 8 : ℝ) = x ^ 3 := by rw [← hpow 3]; norm_num
  have h12 : M ^ (1 / 2 : ℝ) = x ^ 12 := by rw [← hpow 12]; norm_num
  have h22 : M ^ (11 / 12 : ℝ) = x ^ 22 := by rw [← hpow 22]; norm_num
  rw [h3] at hγ
  rw [Real.rpow_neg hM0, h12] at hη
  rw [h22]
  have hlog : 1 / 2 ≤ log M := by
    have := Real.log_le_log (by norm_num) (show (2 : ℝ) ≤ M by linarith)
    linarith [Real.log_two_gt_d9]
  have hY0 : 0 < Y := by show 0 < M / (2 * log M); apply div_pos <;> linarith
  have hYM : Y ≤ M := by
    show M / (2 * log M) ≤ M
    rw [div_le_iff₀ (by linarith)]; nlinarith
  have hsY : √Y ≤ x ^ 12 := by
    calc √Y ≤ √M := Real.sqrt_le_sqrt hYM
      _ = x ^ 12 := by rw [← hx24]; exact L3_sqrt_pow x hx0 12
  set s : ℂ := ⟨-σ, γ⟩ with hsdef
  have hre : s.re ≤ 0 := by simp only [s]; linarith
  have hsn : ‖s‖ ≤ 2 * x ^ 3 := by
    calc ‖s‖ ≤ |s.re| + |s.im| := Complex.norm_le_abs_re_add_abs_im s
      _ = σ + |γ| := by simp only [s]; rw [abs_neg, abs_of_nonneg hσ0]
      _ ≤ 2 * x ^ 3 := by have : 1 ≤ x ^ 3 := one_le_pow₀ hx1
                          linarith
  have hx3 : 2 * x ^ 3 ≤ x ^ 20 := by
    have : x ^ 4 ≤ x ^ 20 := pow_le_pow_right₀ hx1 (by norm_num)
    nlinarith [pow_pos (show 0 < x by linarith) 3]
  set T : ℕ := ⌈x ^ 20⌉₊ with hTdef
  have hT1 : x ^ 20 ≤ T := Nat.le_ceil _
  have hT2 : (T : ℝ) < x ^ 20 + 1 := Nat.ceil_lt_add_one (by positivity)
  have hx20 : x ^ 20 ≤ x ^ 24 := pow_le_pow_right₀ hx1 (by norm_num)
  have hTN : T ≤ N := Nat.ceil_le.mpr (by rw [hx24] at hx20; exact hx20)
  have hsT : √(T : ℝ) ≤ 2 * x ^ 10 := by
    rw [show 2 * x ^ 10 = √((2 * x ^ 10) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
    apply Real.sqrt_le_sqrt
    have : 1 ≤ x ^ 20 := one_le_pow₀ hx1
    nlinarith
  -- bound on w beyond T
  have hw_le : ∀ n : ℕ, x ^ 20 ≤ (n : ℝ) → w n ≤ x ^ 2 := by
    intro n hn
    have hnpos : 0 < (n : ℝ) := lt_of_lt_of_le (by positivity) hn
    have h2 : w n ≤ √Y / √(n : ℝ) := L3_w_le Y _ hY0 hnpos
    have h3 : x ^ 10 ≤ √(n : ℝ) := by
      have : √(x ^ 20) = x ^ 10 := L3_sqrt_pow x hx0 10
      rw [← this]; exact Real.sqrt_le_sqrt hn
    calc w n ≤ √Y / √(n : ℝ) := h2
      _ ≤ x ^ 12 / x ^ 10 := by gcongr
      _ = x ^ 2 := by field_simp
  -- splitting
  set F : ℕ → ℂ := fun n => (n : ℂ) ^ s * (w n : ℂ) * e (η * n) with hF
  show ‖∑ n ∈ Icc 1 N, F n‖ ≤ 10 * x ^ 22
  have hsplit : ∑ n ∈ Icc 1 N, F n =
      ∑ n ∈ Icc 1 T, F n + ∑ i ∈ range (N - T), F (T + 1 + i) := by
    rw [← Finset.Ico_add_one_right_eq_Icc 1 N,
      ← Finset.sum_Ico_consecutive F (show 1 ≤ T + 1 by omega) (show T + 1 ≤ N + 1 by omega),
      Finset.Ico_add_one_right_eq_Icc 1 T, Finset.sum_Ico_eq_sum_range F (T + 1) (N + 1),
      show N + 1 - (T + 1) = N - T by omega]
  have hhead : ‖∑ n ∈ Icc 1 T, F n‖ ≤ 4 * x ^ 22 := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ n ∈ Icc 1 T, ‖F n‖ ≤ ∑ n ∈ Icc 1 T, √Y * (1 / √(n : ℝ)) := by
          apply sum_le_sum; intro n hn
          have hn1 : 1 ≤ n := (mem_Icc.mp hn).1
          have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
          have he : ‖e (η * n)‖ = 1 := L3_norm_e _
          simp only [F, norm_mul, Complex.norm_real, Real.norm_eq_abs, he, mul_one]
          rw [abs_of_nonneg (L3_w_nonneg _ _)]
          have h1 : ‖(n : ℂ) ^ s‖ ≤ 1 := by
            rw [Complex.norm_natCast_cpow_of_pos (by omega)]
            exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn1) hre
          have h2 : w n ≤ √Y / √(n : ℝ) := L3_w_le Y _ hY0 hnpos
          calc ‖(n : ℂ) ^ s‖ * w n ≤ 1 * (√Y / √(n : ℝ)) := by
                gcongr
            _ = √Y * (1 / √(n : ℝ)) := by ring
      _ = √Y * ∑ n ∈ Icc 1 T, 1 / √(n : ℝ) := by rw [mul_sum]
      _ ≤ x ^ 12 * (2 * (2 * x ^ 10)) := by
          gcongr
          exact (L3_sqrt_sum T).trans (by linarith)
      _ = 4 * x ^ 22 := by ring
  -- tail
  set m : ℕ := T + 1 with hm
  set fT : ℕ → ℂ := fun i => ((m + i : ℕ) : ℂ) ^ s * (w (m + i) : ℂ) with hfT
  set hT : ℕ → ℂ := fun i => e (η * ((m + i : ℕ) : ℝ)) with hhT
  have htail_eq : ∑ i ∈ range (N - T), F (T + 1 + i) =
      ∑ i ∈ range (N - T), fT i * hT i := by
    apply sum_congr rfl; intro i _; rfl
  have hB : ∀ k, ‖∑ j ∈ range k, hT j‖ ≤ x ^ 12 := by
    intro k
    have hx12 : 0 < x ^ 12 := by positivity
    have := L3_geom η (1 / x ^ 12) (by positivity) (by rw [one_div]; exact hη) m k
    calc ‖∑ j ∈ range k, hT j‖ ≤ 1 / (2 * (1 / x ^ 12)) := this
      _ = x ^ 12 / 2 := by field_simp
      _ ≤ x ^ 12 := by linarith
  have hmge : ∀ i : ℕ, x ^ 20 ≤ ((m + i : ℕ) : ℝ) := by
    intro i; refine hT1.trans ?_; exact_mod_cast (by omega : T ≤ m + i)
  have hf_le : ∀ i, ‖fT i‖ ≤ x ^ 2 := by
    intro i
    simp only [fT, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_nonneg (L3_w_nonneg _ _)]
    have h1 : ‖((m + i : ℕ) : ℂ) ^ s‖ ≤ 1 := by
      rw [Complex.norm_natCast_cpow_of_pos (by omega)]
      exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast (by omega : 1 ≤ m + i)) hre
    calc ‖((m + i : ℕ) : ℂ) ^ s‖ * w (m + i) ≤ 1 * x ^ 2 := by
          gcongr
          exact hw_le _ (hmge i)
      _ = x ^ 2 := one_mul _
  have hdiff : ∀ i, ‖fT (i + 1) - fT i‖ ≤ (w (m + i) - w (m + (i + 1))) + 4 / x ^ 15 := by
    intro i
    have hn1 : 1 ≤ m + i := by omega
    have hn := hmge i
    have hnpos : (0 : ℝ) < ((m + i : ℕ) : ℝ) := lt_of_lt_of_le (by positivity) hn
    have hs : ‖s‖ ≤ ((m + i : ℕ) : ℝ) := hsn.trans (hx3.trans hn)
    have hwa : w (m + i + 1) ≤ w (m + i) :=
      L3_w_anti Y _ _ hY0 hnpos (by push_cast; linarith)
    have := L3_step w s (m + i) hn1 hre hs (L3_w_nonneg _ _) hwa
    have e1 : fT (i + 1) - fT i = ((m + i + 1 : ℕ) : ℂ) ^ s * (w (m + i + 1) : ℂ) -
        ((m + i : ℕ) : ℂ) ^ s * (w (m + i) : ℂ) := rfl
    rw [e1]
    refine this.trans ?_
    have hwn := hw_le _ hn
    have hq : 2 * ‖s‖ / ((m + i : ℕ) : ℝ) ≤ 4 * x ^ 3 / x ^ 20 :=
      div_le_div₀ (by positivity) (by linarith) (by positivity) hn
    have hx15 : 0 < x ^ 15 := by positivity
    calc w (m + i) - w (m + i + 1) + w (m + i) * (2 * ‖s‖ / ((m + i : ℕ) : ℝ))
        ≤ w (m + i) - w (m + i + 1) + x ^ 2 * (4 * x ^ 3 / x ^ 20) := by
          gcongr
      _ = (w (m + i) - w (m + (i + 1))) + 4 / x ^ 15 := by
          have hx0' : 0 < x := by linarith
          field_simp
          try ring_nf
  set L := N - T with hL
  have hL1 : ((L - 1 : ℕ) : ℝ) ≤ x ^ 24 := by
    rw [hx24]; show ((L - 1 : ℕ) : ℝ) ≤ (N : ℝ); exact_mod_cast (by omega : L - 1 ≤ N)
  have hsumdiff : ∑ i ∈ range (L - 1), ‖fT (i + 1) - fT i‖ ≤ x ^ 2 + 4 * x ^ 9 := by
    calc ∑ i ∈ range (L - 1), ‖fT (i + 1) - fT i‖
        ≤ ∑ i ∈ range (L - 1), ((w (m + i) - w (m + (i + 1))) + 4 / x ^ 15) :=
          sum_le_sum (fun i _ => hdiff i)
      _ = (w (m + 0) - w (m + (L - 1))) + ((L - 1 : ℕ) : ℝ) * (4 / x ^ 15) := by
          rw [sum_add_distrib, Finset.sum_range_sub' (fun i => w (m + i)), sum_const,
            card_range, nsmul_eq_mul]
      _ ≤ x ^ 2 + 4 * x ^ 9 := by
          have h1 := hw_le (m + 0) (hmge 0)
          have h2 := L3_w_nonneg Y ((m + (L - 1) : ℕ) : ℝ)
          have h3 : ((L - 1 : ℕ) : ℝ) * (4 / x ^ 15) ≤ x ^ 24 * (4 / x ^ 15) := by
            gcongr
          have h4 : x ^ 24 * (4 / x ^ 15) = 4 * x ^ 9 := by
            have hx0' : 0 < x := by linarith
            field_simp
            try ring_nf
          have h5 : 0 ≤ w (m + (L - 1)) := h2
          linarith
  have htail : ‖∑ i ∈ range L, fT i * hT i‖ ≤ x ^ 12 * (x ^ 2 + (x ^ 2 + 4 * x ^ 9)) :=
    (L3_abel fT hT L _ hB).trans (by gcongr; exact hf_le _)
  rw [hsplit, htail_eq]
  have h14 : x ^ 14 ≤ x ^ 22 := pow_le_pow_right₀ hx1 (by norm_num)
  have h21 : x ^ 21 ≤ x ^ 22 := pow_le_pow_right₀ hx1 (by norm_num)
  calc ‖∑ n ∈ Icc 1 T, F n + ∑ i ∈ range L, fT i * hT i‖
      ≤ ‖∑ n ∈ Icc 1 T, F n‖ + ‖∑ i ∈ range L, fT i * hT i‖ := norm_add_le _ _
    _ ≤ 4 * x ^ 22 + x ^ 12 * (x ^ 2 + (x ^ 2 + 4 * x ^ 9)) := add_le_add hhead htail
    _ ≤ 10 * x ^ 22 := by
        have : x ^ 12 * (x ^ 2 + (x ^ 2 + 4 * x ^ 9)) = 2 * x ^ 14 + 4 * x ^ 21 := by ring
        linarith


section L45_aux

open MeasureTheory Set Asymptotics
open scoped Topology ComplexConjugate

lemma L45_int (s c : ℂ) (hs : 0 < s.re) (hc : 0 < c.re) :
    IntegrableOn (fun t : ℝ => (t : ℂ) ^ (s - 1) * Complex.exp (-(c * t))) (Ioi 0) := by
  have hloc : LocallyIntegrableOn (fun t : ℝ => Complex.exp (-(c * t))) (Ioi 0) :=
    (Continuous.continuousOn (by fun_prop)).locallyIntegrableOn measurableSet_Ioi
  have hn : ∀ t : ℝ, ‖Complex.exp (-(c * t))‖ = Real.exp (-c.re * t) := by
    intro t; rw [Complex.norm_exp]; congr 1; simp
  have htop : (fun t : ℝ => Complex.exp (-(c * t))) =O[atTop] fun t => Real.exp (-c.re * t) := by
    apply isBigO_of_le; intro t; rw [hn, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have hbot : (fun t : ℝ => Complex.exp (-(c * t))) =O[𝓝[>] 0] (fun t : ℝ => t ^ (-(0:ℝ))) := by
    apply IsBigO.of_bound 1
    apply eventually_nhdsWithin_of_forall
    intro t ht
    rw [hn, neg_zero, Real.rpow_zero, norm_one, one_mul, Real.exp_le_one_iff]
    have : 0 < t := ht
    nlinarith
  have := mellinConvergent_of_isBigO_rpow_exp hc hloc htop hbot hs
  simpa [MellinConvergent, smul_eq_mul] using this


lemma L45_slit (c : ℂ) (hc : 0 < c.re) : 1 / c ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff, one_div, Complex.inv_re]
  left
  have : c ≠ 0 := by intro h; rw [h] at hc; simp at hc
  exact div_pos hc (Complex.normSq_pos.mpr this)

lemma L45_gammaInt (s c : ℂ) (hs : 0 < s.re) (hc : 0 < c.re) :
    ∫ t : ℝ in Ioi 0, (t : ℂ) ^ (s - 1) * Complex.exp (-(c * t)) = (1 / c) ^ s * Complex.Gamma s := by
  let U : Set ℂ := {c | 0 < c.re}
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  let f : ℂ → ℂ := fun c => ∫ t : ℝ in Ioi 0, (t : ℂ) ^ (s - 1) * Complex.exp (-(c * t))
  let g : ℂ → ℂ := fun c => (1 / c) ^ s * Complex.Gamma s
  have hf : DifferentiableOn ℂ f U := by
    intro c0 hc0
    have hc0' : 0 < c0.re := hc0
    apply DifferentiableAt.differentiableWithinAt
    let δ : ℝ := c0.re / 2
    have hδ : 0 < δ := by positivity
    let S : Set ℂ := {c | δ < c.re}
    have hS : S ∈ 𝓝 c0 := (isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (by show δ < c0.re; simp only [δ]; linarith)
    have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi 0))
      (F := fun c (t : ℝ) => (t : ℂ) ^ (s - 1) * Complex.exp (-(c * t)))
      (F' := fun c (t : ℝ) => (t : ℂ) ^ (s - 1) * (Complex.exp (-(c * t)) * -(1 * (t : ℂ))))
      (bound := fun (t : ℝ) => ‖(t : ℂ) ^ ((s + 1) - 1) * Complex.exp (-((δ : ℂ) * t))‖) hS
      (by
        filter_upwards [hS] with c hc
        exact (L45_int s c hs (lt_trans hδ hc)).aestronglyMeasurable)
      (L45_int s c0 hs hc0')
      (by
        apply Measurable.aestronglyMeasurable
        fun_prop)
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht c hc
        have ht' : (0:ℝ) < t := ht
        have hc' : δ < c.re := hc
        have e1 : (t : ℂ) ^ ((s + 1) - 1) = (t : ℂ) ^ (s - 1) * t := by
          rw [show (s + 1) - 1 = (s - 1) + 1 by ring, Complex.cpow_add _ _ (by exact_mod_cast ht'.ne'),
            Complex.cpow_one]
        rw [e1]
        simp only [norm_mul, norm_neg, one_mul, Complex.norm_exp, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos ht']
        have : (-(c * (t:ℂ))).re ≤ (-((δ:ℂ) * (t:ℂ))).re := by
          simp; nlinarith
        have := Real.exp_le_exp.mpr this
        have h0 : 0 ≤ ‖(t : ℂ) ^ (s - 1)‖ := norm_nonneg _
        have h1 := mul_le_mul_of_nonneg_left this (mul_nonneg h0 ht'.le)
        nlinarith [h1])
      (by
        have := (L45_int (s + 1) (δ : ℂ) (by simp; linarith) (by simpa using hδ))
        exact this.norm)
      (by
        filter_upwards with t c _
        exact (((hasDerivAt_id c).mul_const (t : ℂ)).neg.cexp).const_mul _)
    exact key.2.differentiableAt
  have hg : DifferentiableOn ℂ g U := by
    intro c hc
    have hc' : 0 < c.re := hc
    have hne : c ≠ 0 := by intro h; rw [h] at hc'; simp at hc'
    apply DifferentiableAt.differentiableWithinAt
    exact (((differentiableAt_const (1:ℂ)).div differentiableAt_id hne).cpow_const
      (L45_slit c hc')).mul_const _
  have hfreq : ∃ᶠ z in 𝓝[≠] (1:ℂ), f z = g z := by
    let u : ℕ → ℂ := fun n => ((1 + 1 / ((n:ℝ) + 1) : ℝ) : ℂ)
    have hu : Tendsto u atTop (𝓝[≠] (1:ℂ)) := by
      rw [tendsto_nhdsWithin_iff]
      constructor
      · have : Tendsto (fun n : ℕ => (1 + 1 / ((n:ℝ) + 1) : ℝ)) atTop (𝓝 (1 + 0)) :=
          tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
        rw [add_zero] at this
        have := (Complex.continuous_ofReal.tendsto 1).comp this
        simpa [u, Function.comp_def] using this
      · filter_upwards with n
        simp only [u, Set.mem_compl_iff, Set.mem_singleton_iff]
        intro h
        have h2 : (1 + 1 / ((n:ℝ) + 1) : ℝ) = 1 := by exact_mod_cast h
        have : (0:ℝ) < 1 / ((n:ℝ) + 1) := by positivity
        linarith
    apply hu.frequently
    apply Frequently.of_forall
    intro n
    have hr : (0:ℝ) < 1 + 1 / ((n:ℝ) + 1) := by positivity
    exact Complex.integral_cpow_mul_exp_neg_mul_Ioi hs hr
  have := hf.analyticOnNhd hU |>.eqOn_of_preconnected_of_frequently_eq (hg.analyticOnNhd hU)
    (convex_halfSpace_re_gt 0).isPreconnected (by simp [U]) hfreq
  exact this hc



lemma L45_gderiv (s c : ℂ) (t : ℝ) (ht : 0 < t) :
    HasDerivAt (fun u : ℝ => (u : ℂ) ^ (s - 1) * Complex.exp (-(c * u)))
      ((s - 1) * (t : ℂ) ^ (s - 1 - 1) * 1 * Complex.exp (-(c * t)) +
        (t : ℂ) ^ (s - 1) * (Complex.exp (-(c * t)) * -(c * 1))) t := by
  have h0 : ((t : ℂ)) ∈ Complex.slitPlane := Complex.ofReal_mem_slitPlane.mpr ht
  have h1 : HasDerivAt (fun u : ℝ => (u : ℂ) ^ (s - 1)) ((s - 1) * (t : ℂ) ^ (s - 1 - 1) * 1) t :=
    ((hasDerivAt_id (t : ℂ)).cpow_const (c := s - 1) h0).comp_ofReal
  have h2 : HasDerivAt (fun u : ℝ => c * (u : ℂ)) (c * 1) t :=
    ((hasDerivAt_id (t : ℂ)).const_mul c).comp_ofReal
  exact h1.mul h2.neg.cexp

lemma L45_gderiv_bound (s c : ℂ) (hs : 0 < s.re) (hs1 : s.re ≤ 1 / 2) (hc : 0 ≤ c.re)
    (u : ℝ) (hu : 1 ≤ u) :
    ‖(s - 1) * (u : ℂ) ^ (s - 1 - 1) * 1 * Complex.exp (-(c * u)) +
        (u : ℂ) ^ (s - 1) * (Complex.exp (-(c * u)) * -(c * 1))‖ ≤ ‖s - 1‖ * u⁻¹ + ‖c‖ * (√u)⁻¹ := by
  have hu0 : 0 < u := by linarith
  have he : ‖Complex.exp (-(c * u))‖ ≤ 1 := by
    rw [Complex.norm_exp]; apply Real.exp_le_one_iff.mpr; simp; positivity
  have hp1 : ‖(u : ℂ) ^ (s - 1 - 1)‖ ≤ u⁻¹ := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hu0, ← Real.rpow_neg_one]
    apply Real.rpow_le_rpow_of_exponent_le hu; simp; linarith
  have hp2 : ‖(u : ℂ) ^ (s - 1)‖ ≤ (√u)⁻¹ := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hu0, Real.sqrt_eq_rpow, ← Real.rpow_neg hu0.le]
    apply Real.rpow_le_rpow_of_exponent_le hu; simp; linarith
  calc _ ≤ ‖(s - 1) * (u : ℂ) ^ (s - 1 - 1) * 1 * Complex.exp (-(c * u))‖ +
        ‖(u : ℂ) ^ (s - 1) * (Complex.exp (-(c * u)) * -(c * 1))‖ := norm_add_le _ _
    _ ≤ ‖s - 1‖ * u⁻¹ + ‖c‖ * (√u)⁻¹ := by
      rw [norm_mul, norm_mul, norm_mul, norm_one, mul_one, norm_mul, norm_mul, norm_neg, mul_one]
      have a1 : ‖s - 1‖ * ‖(u : ℂ) ^ (s - 1 - 1)‖ * ‖Complex.exp (-(c * u))‖ ≤ ‖s - 1‖ * u⁻¹ := by
        calc _ ≤ ‖s - 1‖ * u⁻¹ * 1 := by
              apply mul_le_mul (mul_le_mul_of_nonneg_left hp1 (norm_nonneg _)) he (norm_nonneg _)
              positivity
          _ = _ := mul_one _
      have a2 : ‖(u : ℂ) ^ (s - 1)‖ * (‖Complex.exp (-(c * u))‖ * ‖c‖) ≤ ‖c‖ * (√u)⁻¹ := by
        calc _ ≤ (√u)⁻¹ * (1 * ‖c‖) := by
              apply mul_le_mul hp2 (mul_le_mul_of_nonneg_right he (norm_nonneg _)) (by positivity)
              positivity
          _ = _ := by ring
      linarith


lemma L45_iint (s c : ℂ) (hs : 0 < s.re) (hc : 0 < c.re) (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable ((fun t : ℝ => (t : ℂ) ^ (s - 1) * Complex.exp (-(c * t)))) volume a b :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2
    ((L45_int s c hs hc).mono_set (fun x hx => lt_of_le_of_lt ha hx.1))

lemma L45_term (s c : ℂ) (hs : 0 < s.re) (hs1 : s.re ≤ 1 / 2) (hc : 0 < c.re) (k : ℕ) (hk : 1 ≤ k) :
    ‖(fun t : ℝ => (t : ℂ) ^ (s - 1) * Complex.exp (-(c * t))) ((k : ℝ) + 1) - ∫ t in (k : ℝ)..((k : ℝ) + 1), (fun t : ℝ => (t : ℂ) ^ (s - 1) * Complex.exp (-(c * t))) t‖ ≤
      ‖s - 1‖ * (k : ℝ)⁻¹ + ‖c‖ * (√(k : ℝ))⁻¹ := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  set B := ‖s - 1‖ * (k : ℝ)⁻¹ + ‖c‖ * (√(k : ℝ))⁻¹ with hB
  have hmvt : ∀ t ∈ Icc (k : ℝ) (k + 1), ‖(fun t : ℝ => (t : ℂ) ^ (s - 1) * Complex.exp (-(c * t))) ((k : ℝ) + 1) - (fun t : ℝ => (t : ℂ) ^ (s - 1) * Complex.exp (-(c * t))) t‖ ≤ B := by
    intro t ht
    have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := (fun t : ℝ => (t : ℂ) ^ (s - 1) * Complex.exp (-(c * t))))
      (f' := fun u : ℝ => (s - 1) * (u : ℂ) ^ (s - 1 - 1) * 1 * Complex.exp (-(c * u)) +
        (u : ℂ) ^ (s - 1) * (Complex.exp (-(c * u)) * -(c * 1))) (C := B)
      (s := Icc (k : ℝ) (k + 1))
      (fun x hx => (L45_gderiv s c x (by linarith [hx.1])).hasDerivWithinAt)
      (fun x hx => by
        refine (L45_gderiv_bound s c hs hs1 hc.le x (by linarith [hx.1])).trans ?_
        have hx1 : (k : ℝ) ≤ x := hx.1
        have hk0 : (0 : ℝ) < k := by linarith
        have e1 : x⁻¹ ≤ (k : ℝ)⁻¹ := inv_anti₀ hk0 hx1
        have e2 : (√x)⁻¹ ≤ (√(k : ℝ))⁻¹ :=
          inv_anti₀ (Real.sqrt_pos.mpr hk0) (Real.sqrt_le_sqrt hx1)
        rw [hB]
        gcongr)
      (convex_Icc _ _) ht ⟨by linarith, le_refl _⟩
    refine this.trans ?_
    have hB0 : 0 ≤ B := by positivity
    have : ‖((k : ℝ) + 1) - t‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [ht.1, ht.2]
    nlinarith
  have hint := L45_iint s c hs hc (k : ℝ) (k + 1) (by positivity) (by linarith)
  have eq : (fun t : ℝ => (t : ℂ) ^ (s - 1) * Complex.exp (-(c * t))) ((k : ℝ) + 1) - ∫ t in (k : ℝ)..((k : ℝ) + 1), (fun t : ℝ => (t : ℂ) ^ (s - 1) * Complex.exp (-(c * t))) t =
      ∫ t in (k : ℝ)..((k : ℝ) + 1), ((fun t : ℝ => (t : ℂ) ^ (s - 1) * Complex.exp (-(c * t))) ((k : ℝ) + 1) - (fun t : ℝ => (t : ℂ) ^ (s - 1) * Complex.exp (-(c * t))) t) := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const hint, intervalIntegral.integral_const]
    simp
  rw [eq]
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (k : ℝ)) (b := (k : ℝ) + 1)
    (C := B) (f := fun t => (fun t : ℝ => (t : ℂ) ^ (s - 1) * Complex.exp (-(c * t))) ((k : ℝ) + 1) - (fun t : ℝ => (t : ℂ) ^ (s - 1) * Complex.exp (-(c * t))) t) (by
      intro x hx
      rw [Set.uIoc_of_le (by linarith)] at hx
      exact hmvt x ⟨hx.1.le, hx.2⟩)
  simpa using this

lemma L45_term0 (s c : ℂ) (hs : 0 < s.re) (hc : 0 < c.re) :
    ‖(fun t : ℝ => (t : ℂ) ^ (s - 1) * Complex.exp (-(c * t))) 1 - ∫ t in (0 : ℝ)..1, (fun t : ℝ => (t : ℂ) ^ (s - 1) * Complex.exp (-(c * t))) t‖ ≤ 1 + 1 / s.re := by
  have h1 : ‖(fun t : ℝ => (t : ℂ) ^ (s - 1) * Complex.exp (-(c * t))) 1‖ ≤ 1 := by
    simp only [Complex.ofReal_one, Complex.one_cpow, one_mul, mul_one, Complex.norm_exp]
    apply Real.exp_le_one_iff.mpr; simp; linarith
  have h2 : ‖∫ t in (0 : ℝ)..1, (fun t : ℝ => (t : ℂ) ^ (s - 1) * Complex.exp (-(c * t))) t‖ ≤ ∫ t in (0 : ℝ)..1, t ^ (s.re - 1) := by
    apply intervalIntegral.norm_integral_le_of_norm_le zero_le_one
    · filter_upwards with t ht
      have ht0 : 0 < t := ht.1
      simp only [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht0, Complex.norm_exp]
      have : Real.exp (-(c * (t : ℂ))).re ≤ 1 := by
        apply Real.exp_le_one_iff.mpr; simp; nlinarith
      have h0 : 0 ≤ t ^ (s - 1).re := by positivity
      simp only [Complex.sub_re, Complex.one_re] at h0 ⊢
      nlinarith
    · exact intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have h3 : ∫ t in (0 : ℝ)..1, t ^ (s.re - 1) = 1 / s.re := by
    rw [integral_rpow (Or.inl (by linarith))]
    simp [Real.zero_rpow hs.ne']
  calc _ ≤ ‖(fun t : ℝ => (t : ℂ) ^ (s - 1) * Complex.exp (-(c * t))) 1‖ + ‖∫ t in (0 : ℝ)..1, (fun t : ℝ => (t : ℂ) ^ (s - 1) * Complex.exp (-(c * t))) t‖ := norm_sub_le _ _
    _ ≤ _ := by linarith

lemma L45_tail (s c : ℂ) (hs : 0 < s.re) (hs1 : s.re ≤ 1) (hc : 0 < c.re) (b : ℝ) (hb : 1 ≤ b) :
    ‖∫ t in Ioi b, (fun t : ℝ => (t : ℂ) ^ (s - 1) * Complex.exp (-(c * t))) t‖ ≤ Real.exp (-c.re * b) / c.re := by
  have hI := exp_neg_integrableOn_Ioi b hc
  have h := MeasureTheory.norm_integral_le_of_norm_le (μ := volume.restrict (Ioi b))
    (f := (fun t : ℝ => (t : ℂ) ^ (s - 1) * Complex.exp (-(c * t)))) hI (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht1 : 1 < t := lt_of_le_of_lt hb ht
      have ht0 : 0 < t := by linarith
      simp only [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht0, Complex.norm_exp]
      have e1 : t ^ (s - 1).re ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos ht1.le (by simp; linarith)
      have e2 : (-(c * (t : ℂ))).re = -c.re * t := by simp
      rw [e2]
      have := Real.exp_pos (-c.re * t)
      nlinarith)
  refine h.trans (le_of_eq ?_)
  have := integral_exp_mul_Ioi (a := -c.re) (by linarith) b
  rw [this]
  field_simp

lemma L45_harm (m : ℕ) : ∑ i ∈ range m, ((i : ℝ) + 1)⁻¹ ≤ 1 + Real.log m := by
  have h := harmonic_le_one_add_log m
  have e : ((harmonic m : ℚ) : ℝ) = ∑ i ∈ range m, ((i : ℝ) + 1)⁻¹ := by
    simp [harmonic]
  linarith

lemma L45_sqrtsum (m : ℕ) : ∑ i ∈ range m, (√((i : ℝ) + 1))⁻¹ ≤ 2 * √(m : ℝ) := by
  have h : ∀ i ∈ range m, (√((i : ℝ) + 1))⁻¹ ≤ 2 * (√(((i + 1 : ℕ) : ℝ)) - √((i : ℕ) : ℝ)) := by
    intro i _
    push_cast
    have a0 : 0 ≤ √(i : ℝ) := Real.sqrt_nonneg _
    have a1 : 0 < √((i : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
    have a2 : √(i : ℝ) ≤ √((i : ℝ) + 1) := Real.sqrt_le_sqrt (by linarith)
    have a3 : √((i : ℝ) + 1) ^ 2 - √(i : ℝ) ^ 2 = 1 := by
      rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]; ring
    rw [inv_le_iff_one_le_mul₀' a1]
    nlinarith
  refine (Finset.sum_le_sum h).trans ?_
  rw [← Finset.mul_sum, Finset.sum_range_sub (fun i => √((i : ℕ) : ℝ))]
  simp

lemma L45_sumint (s c : ℂ) (hs : 0 < s.re) (hs1 : s.re ≤ 1 / 2) (hc : 0 < c.re) (N : ℕ) (hN : 1 ≤ N) :
    ‖∑ n ∈ Icc 1 N, (fun t : ℝ => (t : ℂ) ^ (s - 1) * Complex.exp (-(c * t))) (n : ℝ) - (1 / c) ^ s * Complex.Gamma s‖ ≤
      1 + 1 / s.re + ‖s - 1‖ * (1 + Real.log N) + ‖c‖ * (2 * √(N : ℝ)) +
        Real.exp (-c.re * N) / c.re := by
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
  have hI := L45_int s c hs hc
  rw [← L45_gammaInt s c hs hc]
  set G := (fun t : ℝ => (t : ℂ) ^ (s - 1) * Complex.exp (-(c * t))) with hG
  have hsplit := (intervalIntegral.integral_interval_add_Ioi hI
    (hI.mono_set (Ioi_subset_Ioi (by positivity : (0:ℝ) ≤ ((m + 1 : ℕ) : ℝ))))).symm
  have hadj := intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
    (f := G) (a := fun k : ℕ => (k : ℝ)) (n := m + 1)
    (fun k _ => by rw [hG]; exact L45_iint s c hs hc _ _ (by positivity) (by push_cast; linarith))
  have hsum : ∑ n ∈ Icc 1 (m + 1), G (n : ℝ) = ∑ k ∈ range (m + 1), G ((k : ℝ) + 1) := by
    rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
    apply Finset.sum_congr (by simp) ; intro k _; push_cast; ring_nf
  have e0 : ∫ t in Ioi (0:ℝ), (fun t : ℝ => (t : ℂ) ^ (s - 1) * Complex.exp (-(c * t))) t = ∫ t in Ioi (0:ℝ), G t := rfl
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero] at hsplit hadj ⊢
  rw [e0, hsplit, ← hadj, hsum]
  rw [show ∀ (A B : ℂ) (T : ℂ), A - (B + T) = (A - B) - T by intros; ring, ← Finset.sum_sub_distrib]
  have htail := L45_tail s c hs (by linarith) hc ((m : ℝ) + 1) (by linarith [(m.cast_nonneg : (0:ℝ) ≤ m)])
  rw [← hG] at htail
  refine (norm_sub_le _ _).trans ?_
  refine (add_le_add_right htail _).trans ?_
  suffices H : ‖∑ k ∈ range (m + 1), (G ((k : ℝ) + 1) - ∫ t in (k : ℝ)..((k : ℝ) + 1), G t)‖ ≤
      1 + 1 / s.re + ‖s - 1‖ * (1 + Real.log ((m : ℝ) + 1)) + ‖c‖ * (2 * √((m : ℝ) + 1)) by linarith
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_range_succ']
  have h0 := L45_term0 s c hs hc
  rw [← hG] at h0
  simp only [Nat.cast_zero, zero_add]
  have hterms : ∀ i ∈ range m, ‖G (((i + 1 : ℕ) : ℝ) + 1) -
      ∫ t in ((i + 1 : ℕ) : ℝ)..(((i + 1 : ℕ) : ℝ) + 1), G t‖ ≤
      ‖s - 1‖ * ((i : ℝ) + 1)⁻¹ + ‖c‖ * (√((i : ℝ) + 1))⁻¹ := by
    intro i _
    have := L45_term s c hs hs1 hc (i + 1) (by omega)
    rw [← hG] at this
    push_cast at this ⊢
    exact this
  have h1 := Finset.sum_le_sum hterms
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h1
  have hH := L45_harm m
  have hS := L45_sqrtsum m
  have hlog : Real.log (m : ℝ) ≤ Real.log ((m : ℝ) + 1) := by
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h; simp
    · exact Real.log_le_log (by exact_mod_cast h) (by linarith)
  have hsq : √(m : ℝ) ≤ √((m : ℝ) + 1) := Real.sqrt_le_sqrt (by linarith)
  have e1 : ‖s - 1‖ * ∑ i ∈ range m, ((i : ℝ) + 1)⁻¹ ≤ ‖s - 1‖ * (1 + Real.log ((m : ℝ) + 1)) := by
    gcongr; linarith
  have e2 : ‖c‖ * ∑ i ∈ range m, (√((i : ℝ) + 1))⁻¹ ≤ ‖c‖ * (2 * √((m : ℝ) + 1)) := by
    gcongr; linarith
  push_cast at h1 ⊢
  linarith


lemma L45_gamma_le_one (z : ℝ) (h1 : 1 ≤ z) (h2 : z ≤ 2) : Real.Gamma z ≤ 1 := by
  have hc := Real.convexOn_Gamma
  have := hc.2 (by norm_num : (1:ℝ) ∈ Set.Ioi 0) (by norm_num : (2:ℝ) ∈ Set.Ioi 0)
    (by linarith : (0:ℝ) ≤ 2 - z) (by linarith : (0:ℝ) ≤ z - 1) (by ring)
  simp only [smul_eq_mul, Real.Gamma_one, Real.Gamma_two] at this
  have e : (2 - z) * 1 + (z - 1) * 2 = z := by ring
  rw [e] at this; linarith

lemma L45_gamma_le_inv (x : ℝ) (hx : 0 < x) (hx1 : x ≤ 1) : Real.Gamma x ≤ 1 / x := by
  have h := Real.Gamma_add_one hx.ne'
  have h2 := L45_gamma_le_one (x + 1) (by linarith) (by linarith)
  rw [h] at h2
  rw [le_div_iff₀ hx]; linarith

lemma L45_gamma_half_sub (σ : ℝ) (h0 : 0 ≤ σ) (h1 : σ ≤ 1 / 48) :
    Real.Gamma (1 / 2 - σ) ≤ √π + 16 * σ := by
  have hc := Real.convexOn_Gamma
  have := hc.2 (by norm_num : (1/4:ℝ) ∈ Set.Ioi 0)
    (by norm_num : (1/2:ℝ) ∈ Set.Ioi 0) (by linarith : (0:ℝ) ≤ 4 * σ) (by linarith : (0:ℝ) ≤ 1 - 4 * σ)
    (by ring)
  simp only [smul_eq_mul, Real.Gamma_one_half_eq] at this
  have e : 4 * σ * (1 / 4) + (1 - 4 * σ) * (1 / 2) = 1 / 2 - σ := by ring
  rw [e] at this
  have g4 := L45_gamma_le_inv (1 / 4) (by norm_num) (by norm_num)
  have hsq : 0 ≤ √π := Real.sqrt_nonneg _
  nlinarith

lemma L45_gammaSeq_ineq (x y : ℝ) (hx : 0 < x) (hx1 : x ≤ 1 / 2) (n : ℕ) (hn : 1 ≤ n) :
    ‖Complex.GammaSeq ⟨x, y⟩ n‖ * ‖Complex.GammaSeq (1 / 2 : ℂ) n‖ ≤
      ‖Complex.GammaSeq (x : ℂ) n‖ * ‖Complex.GammaSeq ⟨1 / 2, y⟩ n‖ := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  simp only [Complex.GammaSeq, norm_div, norm_mul, norm_prod]
  have hcp : ∀ w : ℂ, ‖(n : ℂ) ^ w‖ = (n : ℝ) ^ w.re := fun w => by
    have := Complex.norm_cpow_eq_rpow_re_of_pos hn0 w
    simpa using this
  rw [hcp, hcp, hcp, hcp]
  simp only [Complex.ofReal_re, Complex.div_ofNat_re, Complex.one_re]
  set A := (n : ℝ) ^ x
  set B := (n : ℝ) ^ ((1:ℝ) / 2)
  set F := ‖((n.factorial : ℕ) : ℂ)‖
  set P1 := ∏ j ∈ range (n + 1), ‖(⟨x, y⟩ : ℂ) + j‖
  set P2 := ∏ j ∈ range (n + 1), ‖(1 / 2 : ℂ) + j‖
  set P3 := ∏ j ∈ range (n + 1), ‖(x : ℂ) + j‖
  set P4 := ∏ j ∈ range (n + 1), ‖(⟨1 / 2, y⟩ : ℂ) + j‖
  have hpos : ∀ j : ℕ, 0 < ‖(x : ℂ) + j‖ := by
    intro j; apply norm_pos_iff.mpr; intro h
    have := congrArg Complex.re h; simp at this; linarith [(j.cast_nonneg : (0:ℝ) ≤ j)]
  have hP3 : 0 < P3 := Finset.prod_pos (fun j _ => hpos j)
  have hP4 : 0 < P4 := Finset.prod_pos (fun j _ => by
    apply norm_pos_iff.mpr; intro h
    have := congrArg Complex.re h; simp at this; linarith [(j.cast_nonneg : (0:ℝ) ≤ j)])
  have hP1 : 0 < P1 := Finset.prod_pos (fun j _ => by
    apply norm_pos_iff.mpr; intro h
    have := congrArg Complex.re h; simp at this; linarith [(j.cast_nonneg : (0:ℝ) ≤ j)])
  have hP2 : 0 < P2 := Finset.prod_pos (fun j _ => by
    apply norm_pos_iff.mpr; intro h
    have := congrArg Complex.re h; simp at this; linarith [(j.cast_nonneg : (0:ℝ) ≤ j)])
  have key : P3 * P4 ≤ P1 * P2 := by
    simp only [P1, P2, P3, P4, ← Finset.prod_mul_distrib]
    apply Finset.prod_le_prod (fun j _ => by positivity)
    intro j _
    have hj : (0:ℝ) ≤ j := j.cast_nonneg
    have e1 : ‖(x : ℂ) + j‖ = x + j := by
      rw [show (x : ℂ) + j = ((x + j : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (by linarith)]
    have e2 : ‖(1 / 2 : ℂ) + j‖ = 1 / 2 + j := by
      rw [show (1 / 2 : ℂ) + j = ((1 / 2 + j : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (by linarith)]
    have e3 : ‖(⟨x, y⟩ : ℂ) + j‖ = √((x + j) ^ 2 + y ^ 2) := by
      rw [Complex.norm_def, Complex.normSq_apply]; congr 1; simp; ring
    have e4 : ‖(⟨1 / 2, y⟩ : ℂ) + j‖ = √((1 / 2 + j) ^ 2 + y ^ 2) := by
      rw [Complex.norm_def, Complex.normSq_apply]; congr 1; simp; ring
    rw [e1, e2, e3, e4]
    rw [show (x + j) * √((1 / 2 + j) ^ 2 + y ^ 2) = √((x + j) ^ 2 * ((1 / 2 + j) ^ 2 + y ^ 2)) by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by linarith)]]
    rw [show √((x + j) ^ 2 + y ^ 2) * (1 / 2 + j) = √(((x + j) ^ 2 + y ^ 2) * (1 / 2 + j) ^ 2) by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by linarith)]]
    apply Real.sqrt_le_sqrt
    have : (x + j) ^ 2 ≤ (1 / 2 + j) ^ 2 := by nlinarith
    nlinarith [sq_nonneg y]
  have hA : 0 < A := by positivity
  have hB : 0 < B := by positivity
  have hF : 0 ≤ F := norm_nonneg _
  rw [div_mul_div_comm, div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
  have : A * F * (B * F) * (P3 * P4) ≤ A * F * (B * F) * (P1 * P2) :=
    mul_le_mul_of_nonneg_left key (by positivity)
  nlinarith [this]

lemma L45_gamma_half_line (y : ℝ) :
    ‖Complex.Gamma ⟨1 / 2, y⟩‖ ^ 2 = π / Real.cosh (π * y) := by
  set h : ℂ := ⟨1 / 2, y⟩
  have h1 : 1 - h = conj h := by
    apply Complex.ext <;> simp [h] <;> norm_num
  have hr := Complex.Gamma_mul_Gamma_one_sub h
  rw [h1, Complex.Gamma_conj, Complex.mul_conj, Complex.normSq_eq_norm_sq] at hr
  have hs : Complex.sin (π * h) = (Real.cosh (π * y) : ℂ) := by
    have : (π : ℂ) * h = ((π * y : ℝ) : ℂ) * Complex.I + π / 2 := by
      apply Complex.ext <;> simp [h] <;> ring
    rw [this, Complex.sin_add_pi_div_two, Complex.cos_mul_I, Complex.ofReal_cosh]
  rw [hs] at hr
  have hr' : ((‖Complex.Gamma h‖ ^ 2 : ℝ) : ℂ) = ((π / Real.cosh (π * y) : ℝ) : ℂ) := by
    rw [hr]; push_cast; ring
  exact_mod_cast hr'

lemma L45_gamma_decay (x y : ℝ) (hx : 0 < x) (hx1 : x ≤ 1 / 2) :
    ‖Complex.Gamma ⟨x, y⟩‖ ≤ √2 * Real.Gamma x * Real.exp (-(π * |y|) / 2) := by
  have step1 : ‖Complex.Gamma ⟨x, y⟩‖ * ‖Complex.Gamma (1 / 2 : ℂ)‖ ≤
      ‖Complex.Gamma (x : ℂ)‖ * ‖Complex.Gamma ⟨1 / 2, y⟩‖ := by
    apply le_of_tendsto_of_tendsto
      (((Complex.GammaSeq_tendsto_Gamma _).norm).mul ((Complex.GammaSeq_tendsto_Gamma _).norm))
      (((Complex.GammaSeq_tendsto_Gamma _).norm).mul ((Complex.GammaSeq_tendsto_Gamma _).norm))
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact L45_gammaSeq_ineq x y hx hx1 n hn
  have e1 : ‖Complex.Gamma (1 / 2 : ℂ)‖ = √π := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring, Complex.Gamma_ofReal,
      Real.Gamma_one_half_eq, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  have hgx : 0 < Real.Gamma x := Real.Gamma_pos_of_pos hx
  have e2 : ‖Complex.Gamma (x : ℂ)‖ = Real.Gamma x := by
    rw [Complex.Gamma_ofReal, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hgx]
  rw [e1, e2] at step1
  have e3 := L45_gamma_half_line y
  have hcosh : Real.exp (π * |y|) / 2 ≤ Real.cosh (π * y) := by
    rw [← Real.cosh_abs, abs_mul, abs_of_pos Real.pi_pos, Real.cosh_eq]
    have := Real.exp_pos (-(π * |y|))
    linarith
  have hE : 0 < Real.exp (π * |y|) := Real.exp_pos _
  have hpi : 0 < π := Real.pi_pos
  have hsqpi : √π ^ 2 = π := Real.sq_sqrt hpi.le
  have hsqpi0 : 0 < √π := Real.sqrt_pos.mpr hpi
  have hG0 : 0 ≤ ‖Complex.Gamma ⟨x, y⟩‖ := norm_nonneg _
  have hcpos : 0 < Real.cosh (π * y) := Real.cosh_pos _
  -- square step1
  have sq1 : ‖Complex.Gamma ⟨x, y⟩‖ ^ 2 * π ≤ Real.Gamma x ^ 2 * (π / Real.cosh (π * y)) := by
    rw [← e3, ← hsqpi]
    have := pow_le_pow_left₀ (by positivity) step1 2
    nlinarith [this]
  have sq2 : ‖Complex.Gamma ⟨x, y⟩‖ ^ 2 ≤ Real.Gamma x ^ 2 * (2 / Real.exp (π * |y|)) := by
    have a : ‖Complex.Gamma ⟨x, y⟩‖ ^ 2 ≤ Real.Gamma x ^ 2 / Real.cosh (π * y) := by
      rw [mul_div_assoc'] at sq1
      rw [le_div_iff₀ hcpos]
      rw [le_div_iff₀ hcpos] at sq1
      nlinarith
    refine a.trans ?_
    rw [div_eq_mul_inv, div_eq_mul_inv]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [← div_eq_mul_inv, ← one_div, div_le_div_iff₀ hcpos hE]
    linarith
  apply le_of_pow_le_pow_left₀ two_ne_zero (by positivity)
  refine sq2.trans (le_of_eq ?_)
  rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), ← Real.exp_nat_mul]
  rw [show ((2:ℕ) : ℝ) * (-(π * |y|) / 2) = -(π * |y|) by push_cast; ring, Real.exp_neg]
  ring

lemma L45_cos_half (θ : ℝ) (hθ : |θ| ≤ π / 2) : 7 / 10 ≤ Real.cos (θ * (1 / 2)) := by
  rw [← Real.cos_abs, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1 / 2)]
  have h4 : Real.cos (π / 4) ≤ Real.cos (|θ| * (1 / 2)) :=
    Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos]) (by linarith)
  rw [Real.cos_pi_div_four] at h4
  have : 7 / 5 ≤ √2 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  linarith

lemma L45_arg_bound (c : ℂ) (hc : 0 < c.re) : |Complex.arg (1 / c)| < π / 2 := by
  apply Complex.abs_arg_lt_pi_div_two_iff.mpr
  left
  rw [one_div, Complex.inv_re]
  have : c ≠ 0 := by intro h; rw [h] at hc; simp at hc
  exact div_pos hc (Complex.normSq_pos.mpr this)

lemma L45_norm_inv_rpow (c : ℂ) (x : ℝ) : ‖1 / c‖ ^ x = ‖c‖ ^ (-x) := by
  rw [norm_div, norm_one, one_div, Real.inv_rpow (norm_nonneg _), Real.rpow_neg (norm_nonneg _)]

lemma L45_mainF_norm (x y : ℝ) (hx : 0 < x) (hx1 : x ≤ 1 / 2) (c : ℂ) (hc : 0 < c.re) :
    ‖(1 / c) ^ (⟨x, y⟩ : ℂ) * Complex.Gamma ⟨x, y⟩‖ ≤ √2 * Real.Gamma x * ‖c‖ ^ (-x) := by
  have hc0 : (1 / c) ≠ 0 := by
    have : c ≠ 0 := by intro h; rw [h] at hc; simp at hc
    simpa using this
  rw [norm_mul, Complex.norm_cpow_of_ne_zero hc0]
  simp only
  rw [L45_norm_inv_rpow]
  have hθ := L45_arg_bound c hc
  set θ := Complex.arg (1 / c)
  have h1 : -(θ * y) ≤ π * |y| / 2 := by
    have : |θ * y| ≤ π / 2 * |y| := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right hθ.le (abs_nonneg _)
    have := neg_abs_le (θ * y)
    nlinarith [abs_nonneg (θ * y)]
  have hd := L45_gamma_decay x y hx hx1
  have hE : 1 / Real.exp (θ * y) ≤ Real.exp (π * |y| / 2) := by
    rw [one_div, ← Real.exp_neg]; exact Real.exp_le_exp.mpr h1
  have hcx : 0 ≤ ‖c‖ ^ (-x) := by positivity
  have hg : 0 < Real.Gamma x := Real.Gamma_pos_of_pos hx
  calc ‖c‖ ^ (-x) / Real.exp (θ * y) * ‖Complex.Gamma ⟨x, y⟩‖
      ≤ (‖c‖ ^ (-x) * Real.exp (π * |y| / 2)) * (√2 * Real.Gamma x * Real.exp (-(π * |y|) / 2)) := by
        rw [div_eq_mul_one_div]
        apply mul_le_mul (mul_le_mul_of_nonneg_left hE hcx) hd (norm_nonneg _) (by positivity)
    _ = √2 * Real.Gamma x * ‖c‖ ^ (-x) * (Real.exp (π * |y| / 2) * Real.exp (-(π * |y|) / 2)) := by
        ring
    _ = √2 * Real.Gamma x * ‖c‖ ^ (-x) := by
        rw [← Real.exp_add, show π * |y| / 2 + -(π * |y|) / 2 = 0 by ring, Real.exp_zero, mul_one]

lemma L45_main_re (x : ℝ) (c : ℂ) :
    ((1 / c) ^ (x : ℂ) * Complex.Gamma (x : ℂ)).re =
      Real.Gamma x * ‖c‖ ^ (-x) * Real.cos (Complex.arg (1 / c) * x) := by
  rw [Complex.Gamma_ofReal, Complex.re_mul_ofReal, Complex.cpow_ofReal_re, L45_norm_inv_rpow]
  ring

lemma L45_ineq_i (σ r M : ℝ) (h0 : 0 ≤ σ) (h1 : σ ≤ 1 / 48) (hr : 0 < r)
    (hrM : r ≤ M ^ (-(3 / 8) : ℝ)) (hM : 1 ≤ M) :
    √2 * Real.Gamma (1 / 2 - σ) * r ^ (-(1 / 2 - σ)) ≤
      11 * M ^ (-σ / 4) * (√π * r ^ (-(1 / 2) : ℝ) * (7 / 10)) := by
  have hG := L45_gamma_le_inv (1 / 2 - σ) (by linarith) (by linarith)
  have hG0 : 0 < Real.Gamma (1 / 2 - σ) := Real.Gamma_pos_of_pos (by linarith)
  have hsplit : r ^ (-(1 / 2 - σ)) = r ^ (-(1 / 2) : ℝ) * r ^ σ := by
    rw [← Real.rpow_add hr]; congr 1; ring
  have hrs : r ^ σ ≤ M ^ (-σ / 4) := by
    calc r ^ σ ≤ (M ^ (-(3 / 8) : ℝ)) ^ σ := Real.rpow_le_rpow hr.le hrM h0
      _ = M ^ (-(3 / 8) * σ) := by rw [← Real.rpow_mul (by linarith)]
      _ ≤ M ^ (-σ / 4) := Real.rpow_le_rpow_of_exponent_le hM (by linarith)
  have hs2 : √2 ≤ 3 / 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hspi : 17 / 10 ≤ √π := by
    rw [Real.le_sqrt (by norm_num) Real.pi_pos.le]; nlinarith [Real.pi_gt_three]
  have hx : 1 / (1 / 2 - σ) ≤ 21 / 10 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  rw [hsplit]
  have a := Real.rpow_pos_of_pos hr (-(1 / 2) : ℝ)
  have b : 0 < M ^ (-σ / 4) := Real.rpow_pos_of_pos (by linarith) _
  have c0 : 0 ≤ r ^ σ := by positivity
  have : √2 * Real.Gamma (1 / 2 - σ) ≤ 11 * √π * (7 / 10) := by nlinarith
  calc √2 * Real.Gamma (1 / 2 - σ) * (r ^ (-(1 / 2) : ℝ) * r ^ σ)
      ≤ (11 * √π * (7 / 10)) * (r ^ (-(1 / 2) : ℝ) * M ^ (-σ / 4)) := by
        apply mul_le_mul this (mul_le_mul_of_nonneg_left hrs a.le) (by positivity) (by positivity)
    _ = _ := by ring

lemma L45_ineq_ii (σ θ r M : ℝ) (h0 : 0 ≤ σ) (h1 : σ ≤ 1 / 48) (hθ : |θ| ≤ π / 2) (hr : 0 < r)
    (hrM : r ≤ M ^ (-(3 / 8) : ℝ)) (hM : 1 ≤ M) (hL : 112 ≤ Real.log M) :
    Real.Gamma (1 / 2 - σ) * r ^ (-(1 / 2 - σ)) * Real.cos (θ * (1 / 2 - σ)) ≤
      M ^ (-σ / 4) * (√π * r ^ (-(1 / 2) : ℝ) * Real.cos (θ * (1 / 2))) := by
  have hM0 : 0 < M := by linarith
  have hG := L45_gamma_half_sub σ h0 h1
  have hG0 : 0 < Real.Gamma (1 / 2 - σ) := Real.Gamma_pos_of_pos (by linarith)
  have hsplit : r ^ (-(1 / 2 - σ)) = r ^ (-(1 / 2) : ℝ) * r ^ σ := by
    rw [← Real.rpow_add hr]; congr 1; ring
  have hrs : r ^ σ ≤ M ^ (-σ / 4) * M ^ (-σ / 8) := by
    rw [← Real.rpow_add hM0]
    calc r ^ σ ≤ (M ^ (-(3 / 8) : ℝ)) ^ σ := Real.rpow_le_rpow hr.le hrM h0
      _ = M ^ (-(3 / 8) * σ) := by rw [← Real.rpow_mul hM0.le]
      _ = M ^ (-σ / 4 + -σ / 8) := by congr 1; ring
  have hM8 : M ^ (-σ / 8) * (1 + 14 * σ) ≤ 1 := by
    rw [Real.rpow_def_of_pos hM0]
    have e : Real.exp (Real.log M * (-σ / 8)) ≤ Real.exp (-(14 * σ)) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have e2 : Real.exp (-(14 * σ)) * (1 + 14 * σ) ≤ 1 := by
      have := Real.add_one_le_exp (14 * σ)
      rw [Real.exp_neg]
      rw [inv_mul_le_iff₀ (Real.exp_pos _)]; linarith
    have : 0 ≤ 1 + 14 * σ := by linarith
    nlinarith
  have hspi : 16 / 10 ≤ √π := by
    rw [Real.le_sqrt (by norm_num) Real.pi_pos.le]; nlinarith [Real.pi_gt_three]
  have hGb : Real.Gamma (1 / 2 - σ) ≤ √π * (1 + 10 * σ) := by nlinarith
  have hc2 := L45_cos_half θ hθ
  have hcd : Real.cos (θ * (1 / 2 - σ)) ≤ Real.cos (θ * (1 / 2)) * (1 + 3 * σ) := by
    have := Real.abs_cos_sub_cos_le (θ * (1 / 2 - σ)) (θ * (1 / 2))
    have e : |θ * (1 / 2 - σ) - θ * (1 / 2)| ≤ 2 * σ := by
      rw [show θ * (1 / 2 - σ) - θ * (1 / 2) = -(θ * σ) by ring, abs_neg, abs_mul, abs_of_nonneg h0]
      have : π / 2 ≤ 2 := by linarith [Real.pi_lt_four]
      nlinarith
    have := (abs_le.mp this).2
    nlinarith
  rw [hsplit]
  have a := Real.rpow_pos_of_pos hr (-(1 / 2) : ℝ)
  have b : 0 < M ^ (-σ / 4) := Real.rpow_pos_of_pos hM0 _
  have b8 : 0 < M ^ (-σ / 8) := Real.rpow_pos_of_pos hM0 _
  have c0 : 0 < r ^ σ := by positivity
  have hcpos : 0 < Real.cos (θ * (1 / 2)) := by linarith
  calc Real.Gamma (1 / 2 - σ) * (r ^ (-(1 / 2) : ℝ) * r ^ σ) * Real.cos (θ * (1 / 2 - σ))
      ≤ Real.Gamma (1 / 2 - σ) * (r ^ (-(1 / 2) : ℝ) * r ^ σ) *
          (Real.cos (θ * (1 / 2)) * (1 + 3 * σ)) := by
        apply mul_le_mul_of_nonneg_left hcd (by positivity)
    _ ≤ (√π * (1 + 10 * σ)) * (r ^ (-(1 / 2) : ℝ) * (M ^ (-σ / 4) * M ^ (-σ / 8))) *
          (Real.cos (θ * (1 / 2)) * (1 + 3 * σ)) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        apply mul_le_mul hGb (mul_le_mul_of_nonneg_left hrs a.le) (by positivity) (by positivity)
    _ = (M ^ (-σ / 4) * (√π * r ^ (-(1 / 2) : ℝ) * Real.cos (θ * (1 / 2)))) *
          (M ^ (-σ / 8) * ((1 + 10 * σ) * (1 + 3 * σ))) := by ring
    _ ≤ (M ^ (-σ / 4) * (√π * r ^ (-(1 / 2) : ℝ) * Real.cos (θ * (1 / 2)))) * 1 := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have : (1 + 10 * σ) * (1 + 3 * σ) ≤ 1 + 14 * σ := by nlinarith
        calc M ^ (-σ / 8) * ((1 + 10 * σ) * (1 + 3 * σ)) ≤ M ^ (-σ / 8) * (1 + 14 * σ) :=
              mul_le_mul_of_nonneg_left this b8.le
          _ ≤ 1 := hM8
    _ = _ := mul_one _


lemma L45_rpow8 (M : ℝ) (hM : 0 < M) (n : ℕ) : (M ^ (-(1 / 8) : ℝ)) ^ n = M ^ (-(n : ℝ) / 8) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hM.le]; congr 1; ring

lemma L45_summand (σ γ η Y : ℝ) (hY : 0 < Y) (n : ℕ) (hn : 1 ≤ n) :
    (n : ℂ) ^ (⟨-σ, γ⟩ : ℂ) * ((Real.exp (-(n / Y)) / √(n / Y) : ℝ) : ℂ) *
        Complex.exp (2 * π * Complex.I * ((η * n : ℝ) : ℂ)) =
      (√Y : ℂ) * ((n : ℂ) ^ ((⟨1 / 2 - σ, γ⟩ : ℂ) - 1) *
        Complex.exp (-((⟨1 / Y, -(2 * π * (η - round η))⟩ : ℂ) * (n : ℂ)))) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  set β := η - round η with hβ
  have e1 : Complex.exp (2 * π * Complex.I * ((η * n : ℝ) : ℂ)) =
      Complex.exp (2 * π * Complex.I * ((β * n : ℝ) : ℂ)) := by
    have : 2 * π * Complex.I * ((η * n : ℝ) : ℂ) =
        2 * π * Complex.I * ((β * n : ℝ) : ℂ) + ((round η * n : ℤ) : ℂ) * (2 * π * Complex.I) := by
      rw [hβ]; push_cast; ring
    rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have e2 : -((⟨1 / Y, -(2 * π * β)⟩ : ℂ) * (n : ℂ)) =
      ((-(n / Y) : ℝ) : ℂ) + 2 * π * Complex.I * ((β * n : ℝ) : ℂ) := by
    apply Complex.ext <;> simp <;> ring
  have e3 : (⟨1 / 2 - σ, γ⟩ : ℂ) - 1 = (⟨-σ, γ⟩ : ℂ) + ((-(1 / 2) : ℝ) : ℂ) := by
    apply Complex.ext <;> simp <;> ring
  have hnc : (n : ℂ) ≠ 0 := by exact_mod_cast hn0.ne'
  have e4 : (n : ℂ) ^ (((-(1 / 2) : ℝ) : ℂ)) = (((√(n : ℝ))⁻¹ : ℝ) : ℂ) := by
    rw [show (n : ℂ) = ((n : ℝ) : ℂ) by simp, ← Complex.ofReal_cpow hn0.le, Real.sqrt_eq_rpow,
      ← Real.rpow_neg hn0.le]
  have e5 : Real.exp (-(n / Y)) / √(n / Y) = √Y * (√(n : ℝ))⁻¹ * Real.exp (-(n / Y)) := by
    rw [Real.sqrt_div hn0.le]
    have : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn0
    have : 0 < √Y := Real.sqrt_pos.mpr hY
    field_simp
  rw [e1, e2, e3, Complex.cpow_add _ _ hnc, e4, e5, Complex.exp_add]
  push_cast
  ring

lemma L45_Kre (η Y : ℝ) (N : ℕ) :
    ∑ n ∈ Icc 1 N, Real.exp (-(n / Y)) / √(n / Y) * Real.cos (2 * π * η * n) =
      (∑ n ∈ Icc 1 N, (n : ℂ) ^ (⟨-0, 0⟩ : ℂ) * ((Real.exp (-(n / Y)) / √(n / Y) : ℝ) : ℂ) *
        Complex.exp (2 * π * Complex.I * ((η * n : ℝ) : ℂ))).re := by
  rw [Complex.re_sum]
  apply Finset.sum_congr rfl
  intro n _
  have h0 : (⟨-0, 0⟩ : ℂ) = 0 := by apply Complex.ext <;> simp
  rw [h0, Complex.cpow_zero, one_mul, Complex.re_ofReal_mul]
  congr 1
  rw [show 2 * (π : ℂ) * Complex.I * ((η * n : ℝ) : ℂ) = ((2 * π * η * n : ℝ) : ℂ) * Complex.I by
    push_cast; ring, Complex.exp_ofReal_mul_I_re]

lemma L45_asymR : ∀ᶠ M : ℝ in atTop, (8 : ℝ) ^ 8 ≤ M ∧ 112 ≤ Real.log M ∧
    2 * Real.log M / M + 2 * π * M ^ (-(1 / 2) : ℝ) ≤ M ^ (-(3 / 8) : ℝ) := by
  filter_upwards [eventually_ge_atTop (max ((8 : ℝ) ^ 8) (Real.exp 112))] with M hM
  have hM1 : (8 : ℝ) ^ 8 ≤ M := le_trans (le_max_left _ _) hM
  have hM2 : Real.exp 112 ≤ M := le_trans (le_max_right _ _) hM
  have hM0 : 0 < M := by linarith [show (0:ℝ) < 8 ^ 8 by positivity]
  refine ⟨hM1, ?_, ?_⟩
  · rw [Real.le_log_iff_exp_le hM0]; exact hM2
  · set v := M ^ (-(1 / 8) : ℝ) with hv
    have hv0 : 0 < v := Real.rpow_pos_of_pos hM0 _
    have hv8 : v ≤ 1 / 8 := by
      have := Real.rpow_le_rpow_of_nonpos (by positivity : (0:ℝ) < 8 ^ 8) hM1
        (by norm_num : (-(1 / 8) : ℝ) ≤ 0)
      refine this.trans (le_of_eq ?_)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    have r3 : M ^ (-(3 / 8) : ℝ) = v ^ 3 := by rw [hv, L45_rpow8 M hM0]; norm_num
    have r4 : M ^ (-(1 / 2) : ℝ) = v ^ 4 := by rw [hv, L45_rpow8 M hM0]; norm_num
    have r6 : M ^ (-(3 / 4) : ℝ) = v ^ 6 := by rw [hv, L45_rpow8 M hM0]; norm_num
    have hlog := Real.log_le_rpow_div hM0.le (by norm_num : (0:ℝ) < 1 / 4)
    have hq : M ^ (1 / 4 : ℝ) / M = M ^ (-(3 / 4) : ℝ) := by
      rw [← Real.rpow_sub_one hM0.ne']; norm_num
    have h2 : 2 * Real.log M / M ≤ 8 * v ^ 6 := by
      rw [← r6, ← hq, div_le_iff₀ hM0]
      have : 8 * (M ^ (1 / 4 : ℝ) / M) * M = 8 * M ^ (1 / 4 : ℝ) := by field_simp
      rw [this]
      have : M ^ (1 / 4 : ℝ) / (1 / 4) = 4 * M ^ (1 / 4 : ℝ) := by ring
      linarith
    rw [r3, r4]
    have hpi := Real.pi_lt_four
    have : 8 * v ^ 6 + 2 * π * v ^ 4 ≤ v ^ 3 := by
      have a : 8 * v ^ 3 + 2 * π * v ≤ 1 := by
        have : v ^ 3 ≤ (1/8) ^ 3 := pow_le_pow_left₀ hv0.le hv8 3
        have : π * v ≤ 3.15 * (1/8) := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
        nlinarith [Real.pi_pos]
      have b : 0 < v ^ 3 := by positivity
      nlinarith
    linarith

lemma L45_err (M σ γ cn : ℝ) (hM : (8 : ℝ) ^ 8 ≤ M) (h0 : 0 ≤ σ) (h1 : σ ≤ 1 / 48)
    (hγ : |γ| ≤ M ^ (1 / 8 : ℝ)) (hcn : cn ≤ M ^ (-(3 / 8) : ℝ)) :
    √(M / (2 * Real.log M)) * (1 + 1 / (1 / 2 - σ) + ‖(⟨1 / 2 - σ, γ⟩ : ℂ) - 1‖ * (1 + Real.log M) +
      cn * (2 * √M) + Real.exp (-(1 / (M / (2 * Real.log M))) * M) / (1 / (M / (2 * Real.log M))))
      ≤ 16 * M ^ (11 / 12 : ℝ) := by
  have hM0 : 0 < M := by linarith [show (0:ℝ) < 8 ^ 8 by positivity]
  have hM1 : 1 ≤ M := by linarith [show (1:ℝ) ≤ 8 ^ 8 by norm_num]
  have hL1 : 1 ≤ Real.log M := by
    rw [Real.le_log_iff_exp_le hM0]
    have : Real.exp 1 ≤ 3 := by have := Real.exp_one_lt_d9; linarith
    linarith [show (3:ℝ) ≤ 8 ^ 8 by norm_num]
  set L := Real.log M
  set Y := M / (2 * L) with hY
  have hY0 : 0 < Y := by positivity
  have hYM : Y ≤ M := by rw [hY, div_le_iff₀ (by positivity)]; nlinarith
  set T := M ^ (1 / 8 : ℝ) with hT
  have hT1 : 1 ≤ T := Real.one_le_rpow hM1 (by norm_num)
  -- tail term
  have htail : Real.exp (-(1 / Y) * M) / (1 / Y) ≤ 1 := by
    have e : -(1 / Y) * M = -(2 * L) := by rw [hY]; field_simp
    rw [e, div_le_one (by positivity), Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by positivity)]
    rw [one_div, inv_inv, show 2 * L = L + L by ring, Real.exp_add, Real.exp_log hM0]
    nlinarith
  have hs : ‖(⟨1 / 2 - σ, γ⟩ : ℂ) - 1‖ ≤ 1 + T := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero]
    rw [abs_of_neg (by linarith)]; linarith
  have hsqM : √M = M ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow M
  have hcn2 : cn * (2 * √M) ≤ 2 * T := by
    have : M ^ (-(3 / 8) : ℝ) * M ^ (1 / 2 : ℝ) = T := by
      rw [← Real.rpow_add hM0, hT]; norm_num
    rw [hsqM]
    have hp : 0 ≤ M ^ (1 / 2 : ℝ) := by positivity
    nlinarith
  have hx : 1 / (1 / 2 - σ) ≤ 3 := by rw [div_le_iff₀ (by linarith)]; linarith
  have hE1 : 1 + 1 / (1 / 2 - σ) + ‖(⟨1 / 2 - σ, γ⟩ : ℂ) - 1‖ * (1 + L) + cn * (2 * √M) +
      Real.exp (-(1 / Y) * M) / (1 / Y) ≤ T * (9 + 2 * L) := by
    have : ‖(⟨1 / 2 - σ, γ⟩ : ℂ) - 1‖ * (1 + L) ≤ (1 + T) * (1 + L) :=
      mul_le_mul_of_nonneg_right hs (by linarith)
    nlinarith
  have hsY : √Y ≤ M ^ (1 / 2 : ℝ) := by rw [← hsqM]; exact Real.sqrt_le_sqrt hYM
  have hlog := Real.log_le_rpow_div hM0.le (by norm_num : (0:ℝ) < 7 / 24)
  have hp7 : 1 ≤ M ^ (7 / 24 : ℝ) := Real.one_le_rpow hM1 (by norm_num)
  have hfin : M ^ (1 / 2 : ℝ) * (T * (9 + 2 * L)) ≤ 16 * M ^ (11 / 12 : ℝ) := by
    have e1 : M ^ (1 / 2 : ℝ) * T = M ^ (5 / 8 : ℝ) := by rw [hT, ← Real.rpow_add hM0]; norm_num
    have e2 : M ^ (5 / 8 : ℝ) * M ^ (7 / 24 : ℝ) = M ^ (11 / 12 : ℝ) := by
      rw [← Real.rpow_add hM0]; norm_num
    have hL' : 9 + 2 * L ≤ 16 * M ^ (7 / 24 : ℝ) := by
      have : M ^ (7 / 24 : ℝ) / (7 / 24) = 24 / 7 * M ^ (7 / 24 : ℝ) := by ring
      linarith
    have hp5 : 0 ≤ M ^ (5 / 8 : ℝ) := by positivity
    calc M ^ (1 / 2 : ℝ) * (T * (9 + 2 * L)) = M ^ (5 / 8 : ℝ) * (9 + 2 * L) := by
          rw [← e1]; ring
      _ ≤ M ^ (5 / 8 : ℝ) * (16 * M ^ (7 / 24 : ℝ)) := mul_le_mul_of_nonneg_left hL' hp5
      _ = 16 * M ^ (11 / 12 : ℝ) := by rw [← e2]; ring
  have hE0 : 0 ≤ T * (9 + 2 * L) := by positivity
  calc _ ≤ √Y * (T * (9 + 2 * L)) := mul_le_mul_of_nonneg_left hE1 (Real.sqrt_nonneg _)
    _ ≤ M ^ (1 / 2 : ℝ) * (T * (9 + 2 * L)) := mul_le_mul_of_nonneg_right hsY hE0
    _ ≤ _ := hfin

end L45_aux

/-- H1 major-arc comparison with the cosine sum K (Green Prop 12.1 items 4, 5).
You may use the minor-arc bound hL3 (proved separately). -/
theorem L45 (hL3 : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
  let M : ℝ := N
  let Y := M / (2 * log M)
  let w : ℕ → ℝ := fun n => exp (-(n / Y)) / √(n / Y)
  let e : ℝ → ℂ := fun t => Complex.exp (2 * π * Complex.I * t)
  let S := Icc 1 N
  ∀ σ γ η : ℝ, 0 ≤ σ → σ ≤ 1 / 48 → |γ| ≤ M ^ (1 / 8 : ℝ) →
    M ^ (-(1 / 2) : ℝ) < |η - round η| →
    ‖∑ n ∈ S, (n : ℂ) ^ (⟨-σ, γ⟩ : ℂ) * w n * e (η * n)‖ ≤ C * M ^ (11 / 12 : ℝ)) :
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
  let M : ℝ := N
  let Y := M / (2 * log M)
  let w : ℕ → ℝ := fun n => exp (-(n / Y)) / √(n / Y)
  let e : ℝ → ℂ := fun t => Complex.exp (2 * π * Complex.I * t)
  let S := Icc 1 N
  ∀ σ γ η : ℝ, 0 ≤ σ → σ ≤ 1 / 48 → |γ| ≤ M ^ (1 / 8 : ℝ) →
    let F : ℂ := ∑ n ∈ S, (n : ℂ) ^ (⟨-σ, γ⟩ : ℂ) * w n * e (η * n)
    let K := ∑ n ∈ S, w n * cos (2 * π * η * n)
    ‖F‖ ≤ 11 * M ^ (-σ / 4) * K + C * M ^ (11 / 12 : ℝ) ∧
    (γ = 0 → F.re ≤ M ^ (-σ / 4) * K + C * M ^ (11 / 12 : ℝ)) := by
  obtain ⟨C1, hC1, hL3'⟩ := hL3
  refine ⟨12 * C1 + 192, by positivity, ?_⟩
  have hasym := tendsto_natCast_atTop_atTop.eventually L45_asymR
  filter_upwards [hL3', hasym, eventually_ge_atTop 1] with N hN hA hN1
  intro M Y w e S σ γ η h0 h1 hγ F K
  obtain ⟨hM8, hL112, hcM⟩ := hA
  have hM0 : (0 : ℝ) < M := by
    show (0:ℝ) < (N : ℝ); exact_mod_cast hN1
  have hM1 : (1 : ℝ) ≤ M := by
    show (1:ℝ) ≤ (N : ℝ); exact_mod_cast hN1
  set X := M ^ (11 / 12 : ℝ) with hX
  have hX0 : 0 ≤ X := by positivity
  set p := M ^ (-σ / 4) with hp
  have hp0 : 0 < p := by positivity
  have hp1 : p ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hM1 (by linarith)
  -- F at σ = γ = 0
  set F0 : ℂ := ∑ n ∈ S, (n : ℂ) ^ (⟨-0, 0⟩ : ℂ) * w n * e (η * n) with hF0
  have hK : K = F0.re := L45_Kre η Y N
  have hKF : -‖F0‖ ≤ K := by
    rw [hK]; have := Complex.abs_re_le_norm F0; have := neg_abs_le F0.re; linarith
  have hreF : F.re ≤ ‖F‖ := Complex.re_le_norm F
  by_cases hmin : M ^ (-(1 / 2) : ℝ) < |η - round η|
  · -- minor arc
    have hFb : ‖F‖ ≤ C1 * X := hN σ γ η h0 h1 hγ hmin
    have hF0b : ‖F0‖ ≤ C1 * X := hN 0 0 η le_rfl (by norm_num) (by simp; positivity) hmin
    have hpK : -(C1 * X) ≤ p * K := by
      have a : -(C1 * X) ≤ K := by linarith
      have hCX : 0 ≤ C1 * X := by positivity
      nlinarith
    constructor
    · nlinarith
    · intro _; nlinarith
  · -- major arc
    rw [not_lt] at hmin
    set β := η - round η with hβ
    have hL1 : 1 ≤ Real.log M := by linarith
    have hY0 : 0 < Y := by show 0 < M / (2 * Real.log M); positivity
    set c : ℂ := ⟨1 / Y, -(2 * π * β)⟩ with hcdef
    have hcre : 0 < c.re := by simp [c]; exact hY0
    have hcn : ‖c‖ ≤ M ^ (-(3 / 8) : ℝ) := by
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      have e1 : |c.re| = 2 * Real.log M / M := by
        simp only [c]; rw [abs_of_pos (by positivity : (0:ℝ) < 1 / Y)]; show 1 / (M / (2 * Real.log M)) = _; field_simp
      have e2 : |c.im| ≤ 2 * π * M ^ (-(1 / 2) : ℝ) := by
        simp only [c]; rw [abs_neg, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 * π)]
        exact mul_le_mul_of_nonneg_left hmin (by positivity)
      linarith
    have hcpos : 0 < ‖c‖ := by
      apply norm_pos_iff.mpr; intro h; rw [h] at hcre; simp at hcre
    -- sum identities
    have hFeq : F = (√Y : ℂ) * ∑ n ∈ Icc 1 N,
        (fun t : ℝ => (t : ℂ) ^ ((⟨1 / 2 - σ, γ⟩ : ℂ) - 1) * Complex.exp (-(c * t))) (n : ℝ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro n hn
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      have := L45_summand σ γ η Y hY0 n hn1
      simp only [Complex.ofReal_natCast]
      exact this
    have hF0eq : F0 = (√Y : ℂ) * ∑ n ∈ Icc 1 N,
        (fun t : ℝ => (t : ℂ) ^ ((⟨1 / 2 - 0, 0⟩ : ℂ) - 1) * Complex.exp (-(c * t))) (n : ℝ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro n hn
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      have := L45_summand 0 0 η Y hY0 n hn1
      simp only [Complex.ofReal_natCast]
      exact this
    -- errors
    have herr : ∀ (σ' γ' : ℝ), 0 ≤ σ' → σ' ≤ 1 / 48 → |γ'| ≤ M ^ (1 / 8 : ℝ) →
        √Y * ‖∑ n ∈ Icc 1 N, (fun t : ℝ => (t : ℂ) ^ ((⟨1 / 2 - σ', γ'⟩ : ℂ) - 1) *
          Complex.exp (-(c * t))) (n : ℝ) -
          (1 / c) ^ (⟨1 / 2 - σ', γ'⟩ : ℂ) * Complex.Gamma ⟨1 / 2 - σ', γ'⟩‖ ≤ 16 * X := by
      intro σ' γ' h0' h1' hγ'
      have hs := L45_sumint (⟨1 / 2 - σ', γ'⟩ : ℂ) c (by simp; linarith) (by simp; linarith) hcre N hN1
      have he := L45_err M σ' γ' ‖c‖ hM8 h0' h1' hγ' hcn
      refine le_trans (mul_le_mul_of_nonneg_left hs (Real.sqrt_nonneg _)) (le_of_eq_of_le ?_ he)
      rfl
    have hnorm : ∀ z : ℂ, ‖(√Y : ℂ) * z‖ = √Y * ‖z‖ := by
      intro z; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    set mainS := (1 / c) ^ (⟨1 / 2 - σ, γ⟩ : ℂ) * Complex.Gamma ⟨1 / 2 - σ, γ⟩ with hmainS
    set main0 := (1 / c) ^ (⟨1 / 2 - 0, 0⟩ : ℂ) * Complex.Gamma ⟨1 / 2 - 0, 0⟩ with hmain0
    have hEF : ‖F - (√Y : ℂ) * mainS‖ ≤ 16 * X := by
      rw [hFeq, ← mul_sub, hnorm]; exact herr σ γ h0 h1 hγ
    have hEF0 : ‖F0 - (√Y : ℂ) * main0‖ ≤ 16 * X := by
      rw [hF0eq, ← mul_sub, hnorm]; exact herr 0 0 le_rfl (by norm_num) (by simp; positivity)
    have hθ := L45_arg_bound c hcre
    have hs0 : (⟨1 / 2 - 0, 0⟩ : ℂ) = ((1 / 2 : ℝ) : ℂ) := by apply Complex.ext <;> simp
    have hre0 : main0.re = √π * ‖c‖ ^ (-(1 / 2) : ℝ) * Real.cos (Complex.arg (1 / c) * (1 / 2)) := by
      rw [hmain0, hs0, L45_main_re, Real.Gamma_one_half_eq]
    have hKlow : √Y * main0.re ≤ K + 16 * X := by
      have a := Complex.abs_re_le_norm (F0 - (√Y : ℂ) * main0)
      rw [Complex.sub_re, Complex.re_ofReal_mul] at a
      have := (abs_le.mp (a.trans hEF0)).1
      linarith
    have hcos := L45_cos_half (Complex.arg (1 / c)) hθ.le
    have hsY : 0 ≤ √Y := Real.sqrt_nonneg _
    constructor
    · -- (i)
      have hmF := L45_mainF_norm (1 / 2 - σ) γ (by linarith) (by linarith) c hcre
      have hi := L45_ineq_i σ ‖c‖ M h0 h1 hcpos hcn hM1
      have hm0low : √π * ‖c‖ ^ (-(1 / 2) : ℝ) * (7 / 10) ≤ main0.re := by
        rw [hre0]; apply mul_le_mul_of_nonneg_left hcos (by positivity)
      have h2 : ‖F‖ ≤ √Y * ‖mainS‖ + 16 * X := by
        have := norm_le_insert' F ((√Y : ℂ) * mainS)
        rw [hnorm] at this; linarith
      have h3 : ‖mainS‖ ≤ 11 * p * main0.re := by
        calc ‖mainS‖ ≤ _ := hmF
          _ ≤ _ := hi
          _ ≤ 11 * p * main0.re := by
            apply mul_le_mul_of_nonneg_left hm0low (by positivity)
      have h4 : √Y * ‖mainS‖ ≤ 11 * p * (√Y * main0.re) := by
        have := mul_le_mul_of_nonneg_left h3 hsY; linarith
      have h5 : 11 * p * (√Y * main0.re) ≤ 11 * p * (K + 16 * X) :=
        mul_le_mul_of_nonneg_left hKlow (by positivity)
      have h6 : 11 * p * (16 * X) ≤ 11 * (16 * X) := by
        have := mul_le_mul_of_nonneg_right hp1 (by positivity : (0:ℝ) ≤ 11 * (16 * X)); linarith
      have h7 : 11 * p * (K + 16 * X) = 11 * p * K + 11 * p * (16 * X) := by ring
      have h8 : (12 * C1 + 192) * X = 12 * (C1 * X) + 192 * X := by ring
      have h9 : 0 ≤ C1 * X := by positivity
      rw [h8]
      linarith
    · -- (ii)
      intro hγ0
      have hsS : (⟨1 / 2 - σ, γ⟩ : ℂ) = ((1 / 2 - σ : ℝ) : ℂ) := by
        apply Complex.ext <;> simp [hγ0]
      have hreS : mainS.re = Real.Gamma (1 / 2 - σ) * ‖c‖ ^ (-(1 / 2 - σ)) *
          Real.cos (Complex.arg (1 / c) * (1 / 2 - σ)) := by
        rw [hmainS, hsS, L45_main_re]
      have hii := L45_ineq_ii σ (Complex.arg (1 / c)) ‖c‖ M h0 h1 hθ.le hcpos hcn hM1 hL112
      have h2 : F.re ≤ √Y * mainS.re + 16 * X := by
        have a := Complex.abs_re_le_norm (F - (√Y : ℂ) * mainS)
        rw [Complex.sub_re, Complex.re_ofReal_mul] at a
        have := (abs_le.mp (a.trans hEF)).2
        linarith
      have h3 : mainS.re ≤ p * main0.re := by rw [hreS, hre0]; exact hii
      have h4 : √Y * mainS.re ≤ p * (√Y * main0.re) := by
        have := mul_le_mul_of_nonneg_left h3 hsY; linarith
      have h5 : p * (√Y * main0.re) ≤ p * (K + 16 * X) := mul_le_mul_of_nonneg_left hKlow hp0.le
      have h6 : p * (16 * X) ≤ 16 * X := by
        have := mul_le_mul_of_nonneg_right hp1 (by positivity : (0:ℝ) ≤ 16 * X); linarith
      have h7 : p * (K + 16 * X) = p * K + p * (16 * X) := by ring
      have h8 : (12 * C1 + 192) * X = 12 * (C1 * X) + 192 * X := by ring
      have h9 : 0 ≤ C1 * X := by positivity
      rw [h8]
      linarith


noncomputable def L6_e (t : ℝ) : ℂ := Complex.exp (2 * π * Complex.I * t)

lemma L6_e_add (a b : ℝ) : L6_e a * L6_e b = L6_e (a + b) := by
  unfold L6_e; rw [← Complex.exp_add]; push_cast; ring_nf

lemma L6_e_conj (a : ℝ) : (starRingEnd ℂ) (L6_e a) = L6_e (-a) := by
  unfold L6_e; rw [← Complex.exp_conj]; congr 1
  simp [Complex.conj_ofReal, map_ofNat]

lemma L6_e_cont (c : ℝ) : Continuous (fun ξ : ℝ => L6_e (c * ξ)) := by
  unfold L6_e; fun_prop

lemma L6_orth {Y : ℝ} (hY : 0 < Y) (m : ℤ) :
    ∫ ξ in (-(Y/2))..(Y/2), L6_e ((m:ℝ) * ξ / Y) = if m = 0 then (Y:ℂ) else 0 := by
  split_ifs with hm
  · subst hm; simp [L6_e]
  · have hc : (2 * π * Complex.I * (m:ℂ) / Y) ≠ 0 := by
      have : (m:ℂ) ≠ 0 := by exact_mod_cast hm
      have : (Y:ℂ) ≠ 0 := by exact_mod_cast hY.ne'
      have := Real.pi_pos.ne'
      simp_all [Complex.I_ne_zero]
    have h1 : (fun ξ : ℝ => L6_e ((m:ℝ) * ξ / Y)) =
        fun ξ : ℝ => Complex.exp ((2 * π * Complex.I * (m:ℂ) / Y) * ξ) := by
      funext ξ; unfold L6_e; congr 1; push_cast; ring
    rw [h1, integral_exp_mul_complex hc]
    have h2 : Complex.exp (2 * π * Complex.I * (m:ℂ) / Y * ((Y/2 : ℝ) : ℂ)) =
        Complex.exp (2 * π * Complex.I * (m:ℂ) / Y * ((-(Y/2) : ℝ) : ℂ)) := by
      have hY' : (Y:ℂ) ≠ 0 := by exact_mod_cast hY.ne'
      have : 2 * π * Complex.I * (m:ℂ) / Y * ((Y/2 : ℝ) : ℂ) =
          2 * π * Complex.I * (m:ℂ) / Y * ((-(Y/2) : ℝ) : ℂ) + (m:ℂ) * (2 * π * Complex.I) := by
        push_cast; field_simp; ring
      rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [h2, sub_self, zero_div]


lemma L6_parseval {Y : ℝ} (hY : 0 < Y) (f : ℕ → ℝ) (n : ℕ) :
    ∫ ξ in (-(Y/2))..(Y/2), ‖∑ k ∈ range n, (f k : ℂ) * L6_e (-(k:ℝ) * ξ / Y)‖ ^ 2
      = Y * ∑ k ∈ range n, f k ^ 2 := by
  apply Complex.ofReal_injective
  rw [← intervalIntegral.integral_ofReal]
  have hpt : ∀ ξ : ℝ, (((‖∑ k ∈ range n, (f k : ℂ) * L6_e (-(k:ℝ) * ξ / Y)‖ ^ 2 : ℝ)) : ℂ)
      = ∑ k ∈ range n, ∑ l ∈ range n, ((f k * f l : ℝ) : ℂ) *
          L6_e ((((l:ℤ) - (k:ℤ) : ℤ) : ℝ) * ξ / Y) := by
    intro ξ
    push_cast
    rw [← Complex.mul_conj', map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun l _ => ?_))
    rw [map_mul, Complex.conj_ofReal, L6_e_conj]
    have := L6_e_add (-(k:ℝ) * ξ / Y) (-(-(l:ℝ) * ξ / Y))
    have h2 : -(k:ℝ) * ξ / Y + -(-(l:ℝ) * ξ / Y) = ((l:ℝ) - k) * ξ / Y := by ring
    rw [h2] at this
    rw [← this]; ring
  simp_rw [hpt]
  have hint : ∀ (c : ℂ) (m : ℝ), IntervalIntegrable (fun ξ : ℝ => c * L6_e (m * ξ / Y))
      MeasureTheory.volume (-(Y/2)) (Y/2) := by
    intro c m
    apply Continuous.intervalIntegrable
    unfold L6_e; fun_prop
  rw [intervalIntegral.integral_finsetSum (fun k _ => ?_)]
  · simp_rw [intervalIntegral.integral_finsetSum (fun l _ => hint _ _)]
    simp_rw [intervalIntegral.integral_const_mul, L6_orth hY]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k hk => ?_)
    rw [Finset.sum_eq_single k]
    · simp; ring
    · intro l _ hlk
      have : (l:ℤ) - (k:ℤ) ≠ 0 := by omega
      simp [this]
    · intro h; exact absurd hk h
  · apply Continuous.intervalIntegrable
    unfold L6_e; fun_prop


noncomputable def L6_d (f : ℕ → ℝ) (k : ℕ) : ℝ := f k - if k = 0 then 0 else f (k - 1)

lemma L6_shift (f : ℕ → ℝ) (ξ Y : ℝ) (n : ℕ) :
    ∑ k ∈ range (n+1), (L6_d f k : ℂ) * L6_e (-(k:ℝ) * ξ / Y)
      = (1 - L6_e (-ξ/Y)) * ∑ k ∈ range n, (f k : ℂ) * L6_e (-(k:ℝ) * ξ / Y)
        + f n * L6_e (-(n:ℝ) * ξ / Y) := by
  induction n with
  | zero => simp [L6_d]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
    have h : L6_e (-ξ/Y) * L6_e (-(n:ℝ) * ξ / Y) = L6_e (-((n:ℝ)+1) * ξ / Y) := by
      rw [L6_e_add]; congr 1; ring
    simp only [L6_d, Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one,
      Complex.ofReal_sub]
    linear_combination (f n : ℂ) * h

lemma L6_weight {s : ℝ} (hs : |s| ≤ 1/2) : 16 * s ^ 2 ≤ ‖1 - L6_e s‖ ^ 2 := by
  have h1 : ‖1 - L6_e s‖ ^ 2 = 4 * Real.sin (π * s) ^ 2 := by
    have : L6_e s = Complex.exp (((2 * π * s : ℝ) : ℂ) * Complex.I) := by
      unfold L6_e; congr 1; push_cast; ring
    rw [this, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, Complex.I_im, Complex.ofReal_im, Complex.sub_im, Complex.one_im,
      Complex.add_im, Complex.mul_im, mul_zero, mul_one, sub_zero, zero_add, add_zero, zero_sub]
    have h2 : 2 * π * s = 2 * (π * s) := by ring
    rw [h2, Real.cos_two_mul, Real.sin_two_mul]
    have := Real.sin_sq_add_cos_sq (π * s)
    nlinarith [this]
  rw [h1]
  have key : ∀ u : ℝ, 0 ≤ u → u ≤ 1/2 → 2 * u ≤ Real.sin (π * u) := by
    intro u hu hu'
    have := Real.mul_le_sin (x := π * u) (by positivity) (by nlinarith [Real.pi_pos])
    have hp := Real.pi_pos
    calc 2 * u = 2 / π * (π * u) := by field_simp
      _ ≤ _ := this
  rcases le_total 0 s with h | h
  · have := key s h (by rw [abs_of_nonneg h] at hs; exact hs)
    nlinarith
  · have := key (-s) (by linarith) (by rw [abs_of_nonpos h] at hs; exact hs)
    rw [show π * -s = -(π*s) by ring, Real.sin_neg] at this
    nlinarith

lemma L6_wint {Y X : ℝ} (hY : 0 < Y) (hX : 0 < X) :
    ∫ ξ in (-(Y/2))..(Y/2), 1 / (1 + (Y^2/X^4) * ‖1 - L6_e (-ξ/Y)‖ ^ 2) ≤ π * X ^ 2 / 4 := by
  have hc : (4 / X^2) ≠ 0 := by positivity
  calc ∫ ξ in (-(Y/2))..(Y/2), 1 / (1 + (Y^2/X^4) * ‖1 - L6_e (-ξ/Y)‖ ^ 2)
      ≤ ∫ ξ in (-(Y/2))..(Y/2), (1 + (4 / X^2 * ξ) ^ 2)⁻¹ := by
        apply intervalIntegral.integral_mono_on (by linarith)
        · apply Continuous.intervalIntegrable
          apply Continuous.div continuous_const
          · unfold L6_e; fun_prop
          · intro x; positivity
        · apply Continuous.intervalIntegrable
          apply Continuous.inv₀ (by fun_prop)
          intro x; positivity
        intro ξ hξ
        have hs : |-ξ/Y| ≤ 1/2 := by
          rw [abs_le]; constructor
          · rw [le_div_iff₀ hY]; linarith [hξ.2]
          · rw [div_le_iff₀ hY]; linarith [hξ.1]
        have hw := L6_weight hs
        rw [one_div]
        apply inv_anti₀ (by positivity)
        have : (4 / X^2 * ξ) ^ 2 = (Y^2/X^4) * (16 * (-ξ/Y)^2) := by
          field_simp; ring
        rw [this]
        have : 0 ≤ Y^2/X^4 := by positivity
        nlinarith
    _ = (4/X^2)⁻¹ * (arctan (4/X^2 * (Y/2)) - arctan (4/X^2 * (-(Y/2)))) := by
        rw [intervalIntegral.integral_comp_mul_left (fun x => (1 + x^2)⁻¹) hc]
        rw [integral_inv_one_add_sq, smul_eq_mul]
    _ ≤ (4/X^2)⁻¹ * π := by
        gcongr
        have := Real.arctan_lt_pi_div_two (4/X^2 * (Y/2))
        have := Real.neg_pi_div_two_lt_arctan (4/X^2 * (-(Y/2)))
        linarith
    _ = π * X ^ 2 / 4 := by field_simp


lemma L6_amgm {p q B t : ℝ} (_hp : 0 ≤ p) (hq : 0 ≤ q) (hB : 0 ≤ B) (ht : 0 < t) :
    p ≤ t / 2 * (1 / (1 + B * q)) + 1 / (2 * t) * (p ^ 2 + B * (q * p ^ 2)) := by
  have hω : 0 < 1 + B * q := by positivity
  have e : t / 2 * (1 / (1 + B * q)) + 1 / (2 * t) * (p ^ 2 + B * (q * p ^ 2))
      = (t ^ 2 + (1 + B * q) ^ 2 * p ^ 2) / (2 * t * (1 + B * q)) := by
    field_simp
  rw [e, le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (t - (1 + B * q) * p)]

lemma L6_L1 {Y : ℝ} (hY : 0 < Y) (B t : ℝ) (hB : 0 ≤ B) (ht : 0 < t) (f : ℕ → ℝ) (n : ℕ)
    (hf : f (n+1) = 0) :
    ∫ ξ in (-(Y/2))..(Y/2), ‖∑ k ∈ range (n+1), (f k : ℂ) * L6_e (-(k:ℝ) * ξ / Y)‖
      ≤ t / 2 * (∫ ξ in (-(Y/2))..(Y/2), 1 / (1 + B * ‖1 - L6_e (-ξ/Y)‖ ^ 2))
        + 1 / (2 * t) * (Y * ∑ k ∈ range (n+1), f k ^ 2
            + B * (Y * ∑ k ∈ range (n+2), L6_d f k ^ 2)) := by
  set P : ℝ → ℂ := fun ξ => ∑ k ∈ range (n+1), (f k : ℂ) * L6_e (-(k:ℝ) * ξ / Y) with hP
  set Q : ℝ → ℂ := fun ξ => ∑ k ∈ range (n+2), (L6_d f k : ℂ) * L6_e (-(k:ℝ) * ξ / Y) with hQ
  have hQP : ∀ ξ, ‖Q ξ‖ ^ 2 = ‖1 - L6_e (-ξ/Y)‖ ^ 2 * ‖P ξ‖ ^ 2 := by
    intro ξ
    have := L6_shift f ξ Y (n+1)
    rw [hf] at this
    simp only [Complex.ofReal_zero, zero_mul, add_zero] at this
    simp only [hQ, hP, this, norm_mul, mul_pow]
  have cE : Continuous (fun ξ : ℝ => ‖1 - L6_e (-ξ/Y)‖ ^ 2) := by unfold L6_e; fun_prop
  have cP : Continuous P := by simp only [hP]; unfold L6_e; fun_prop
  have cQ : Continuous Q := by simp only [hQ]; unfold L6_e; fun_prop
  have hab : -(Y/2) ≤ Y/2 := by linarith
  have i1 : IntervalIntegrable (fun ξ => 1 / (1 + B * ‖1 - L6_e (-ξ/Y)‖ ^ 2))
      MeasureTheory.volume (-(Y/2)) (Y/2) := by
    apply Continuous.intervalIntegrable
    apply Continuous.div continuous_const (by fun_prop)
    intro x; positivity
  have i2 : IntervalIntegrable (fun ξ => ‖P ξ‖ ^ 2) MeasureTheory.volume (-(Y/2)) (Y/2) :=
    (by fun_prop : Continuous (fun ξ => ‖P ξ‖ ^ 2)).intervalIntegrable _ _
  have i3 : IntervalIntegrable (fun ξ => ‖Q ξ‖ ^ 2) MeasureTheory.volume (-(Y/2)) (Y/2) :=
    (by fun_prop : Continuous (fun ξ => ‖Q ξ‖ ^ 2)).intervalIntegrable _ _
  calc ∫ ξ in (-(Y/2))..(Y/2), ‖P ξ‖
      ≤ ∫ ξ in (-(Y/2))..(Y/2), (t / 2 * (1 / (1 + B * ‖1 - L6_e (-ξ/Y)‖ ^ 2))
          + 1 / (2 * t) * (‖P ξ‖ ^ 2 + B * ‖Q ξ‖ ^ 2)) := by
        apply intervalIntegral.integral_mono_on hab
        · exact (by fun_prop : Continuous (fun ξ => ‖P ξ‖)).intervalIntegrable _ _
        · exact (i1.const_mul _).add ((i2.add (i3.const_mul _)).const_mul _)
        intro ξ _
        rw [hQP]
        exact L6_amgm (norm_nonneg _) (by positivity) hB ht
    _ = t / 2 * (∫ ξ in (-(Y/2))..(Y/2), 1 / (1 + B * ‖1 - L6_e (-ξ/Y)‖ ^ 2))
        + 1 / (2 * t) * ((∫ ξ in (-(Y/2))..(Y/2), ‖P ξ‖ ^ 2)
          + B * ∫ ξ in (-(Y/2))..(Y/2), ‖Q ξ‖ ^ 2) := by
        rw [intervalIntegral.integral_add (i1.const_mul _) ((i2.add (i3.const_mul _)).const_mul _),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_add i2 (i3.const_mul _), intervalIntegral.integral_const_mul]
    _ = _ := by
        rw [hP, hQ, L6_parseval hY, L6_parseval hY]


noncomputable def L6_P (Y : ℝ) (f : ℕ → ℝ) (R : ℕ) (ξ : ℝ) : ℂ :=
  ∑ k ∈ range R, (f k : ℂ) * L6_e (-(k:ℝ) * ξ / Y)

noncomputable def L6_a (Y : ℝ) (f : ℕ → ℝ) (R : ℕ) : ℝ → ℂ :=
  Set.indicator (Set.Icc (-(Y/2)) (Y/2)) (fun ξ => (Y:ℂ)⁻¹ * L6_P Y f R ξ)

lemma L6_P_cont (Y : ℝ) (f : ℕ → ℝ) (R : ℕ) : Continuous (L6_P Y f R) := by
  unfold L6_P L6_e; fun_prop

lemma L6_a_int (Y : ℝ) (f : ℕ → ℝ) (R : ℕ) : MeasureTheory.Integrable (L6_a Y f R) := by
  unfold L6_a
  apply MeasureTheory.IntegrableOn.integrable_indicator _ measurableSet_Icc
  exact (continuous_const.mul (L6_P_cont Y f R)).integrableOn_Icc

lemma L6_a_norm {Y : ℝ} (hY : 0 < Y) (f : ℕ → ℝ) (R : ℕ) :
    ∫ ξ, ‖L6_a Y f R ξ‖ = Y⁻¹ * ∫ ξ in (-(Y/2))..(Y/2), ‖L6_P Y f R ξ‖ := by
  unfold L6_a
  simp_rw [norm_indicator_eq_indicator_norm]
  rw [MeasureTheory.integral_indicator measurableSet_Icc, MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith), ← intervalIntegral.integral_const_mul]
  congr 1; funext ξ
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hY.le]

lemma L6_repr {Y : ℝ} (hY : 0 < Y) (f : ℕ → ℝ) (R n : ℕ) (hn : n < R) :
    ∫ ξ, L6_a Y f R ξ * L6_e (ξ * n / Y) = f n := by
  unfold L6_a
  have h1 : (fun ξ => Set.indicator (Set.Icc (-(Y/2)) (Y/2))
      (fun ξ => (Y:ℂ)⁻¹ * L6_P Y f R ξ) ξ * L6_e (ξ * n / Y)) =
      Set.indicator (Set.Icc (-(Y/2)) (Y/2))
      (fun ξ => (Y:ℂ)⁻¹ * L6_P Y f R ξ * L6_e (ξ * n / Y)) := by
    funext ξ; by_cases h : ξ ∈ Set.Icc (-(Y/2)) (Y/2) <;> simp [h]
  rw [h1, MeasureTheory.integral_indicator measurableSet_Icc,
    MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
  have h2 : ∀ ξ : ℝ, (Y:ℂ)⁻¹ * L6_P Y f R ξ * L6_e (ξ * n / Y) =
      ∑ k ∈ range R, ((Y:ℂ)⁻¹ * f k) * L6_e ((((n:ℤ) - (k:ℤ) : ℤ) : ℝ) * ξ / Y) := by
    intro ξ
    unfold L6_P
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [mul_assoc, mul_assoc, L6_e_add, mul_assoc]
    congr 3; push_cast; ring
  simp_rw [h2]
  rw [intervalIntegral.integral_finsetSum (fun k _ => by
    apply Continuous.intervalIntegrable; unfold L6_e; fun_prop)]
  simp_rw [intervalIntegral.integral_const_mul, L6_orth hY]
  rw [Finset.sum_eq_single n]
  · have : (Y:ℂ) ≠ 0 := by exact_mod_cast hY.ne'
    simp; field_simp
  · intro k _ hkn
    have : (n:ℤ) - (k:ℤ) ≠ 0 := by omega
    simp [this]
  · intro h; exact absurd (Finset.mem_range.mpr hn) h


noncomputable def L6_w (Y : ℝ) (m : ℕ) : ℝ := exp (-(m / Y)) / √(m / Y)

lemma L6_w_nonneg (Y : ℝ) (m : ℕ) : 0 ≤ L6_w Y m := by
  unfold L6_w; positivity

lemma L6_w_le {Y : ℝ} (hY : 0 < Y) {m : ℕ} (hm : 1 ≤ m) : L6_w Y m ≤ √Y / √m := by
  unfold L6_w
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have h1 : exp (-(m / Y)) ≤ 1 := by rw [Real.exp_le_one_iff]; have := div_pos hm' hY; linarith
  have h2 : 0 < √(m / Y) := Real.sqrt_pos.mpr (div_pos hm' hY)
  calc exp (-(m / Y)) / √(m / Y) ≤ 1 / √(m / Y) := by gcongr
    _ = √Y / √m := by rw [Real.sqrt_div' _ hY.le]; field_simp

lemma L6_w_sq_le {Y : ℝ} (hY : 0 < Y) {m : ℕ} (hm : 1 ≤ m) : L6_w Y m ^ 2 ≤ Y / m := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have := L6_w_le hY hm
  have h0 := L6_w_nonneg Y m
  calc L6_w Y m ^ 2 ≤ (√Y / √m) ^ 2 := by gcongr
    _ = Y / m := by rw [div_pow, Real.sq_sqrt hY.le, Real.sq_sqrt hm'.le]

lemma L6_w_anti {Y : ℝ} (hY : 0 < Y) {m : ℕ} (hm : 1 ≤ m) : L6_w Y (m+1) ≤ L6_w Y m := by
  unfold L6_w
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have h2 : 0 < √(m / Y) := Real.sqrt_pos.mpr (div_pos hm' hY)
  push_cast
  apply div_le_div₀ (by positivity)
  · apply Real.exp_le_exp.mpr
    apply neg_le_neg; apply div_le_div_of_nonneg_right (by linarith) hY.le
  · exact h2
  · apply Real.sqrt_le_sqrt; apply div_le_div_of_nonneg_right (by linarith) hY.le

lemma L6_w_diff {Y X : ℝ} (hY : 0 < Y) (hX : 1 ≤ X) {m : ℕ} (hm : 1 ≤ m)
    (hmX : Y / X ^ 2 ≤ m) : L6_w Y m - L6_w Y (m+1) ≤ 2 * X ^ 3 / Y := by
  unfold L6_w
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  set s := √(m / Y) with hs
  set s' := √(((m+1:ℕ):ℝ) / Y) with hs'
  set E := exp (-(m / Y)) with hE
  set E' := exp (-(((m+1:ℕ):ℝ) / Y)) with hE'
  have spos : 0 < s := Real.sqrt_pos.mpr (div_pos hm' hY)
  have ssq : s ^ 2 = m / Y := Real.sq_sqrt (div_pos hm' hY).le
  have s'sq : s' ^ 2 = m / Y + 1 / Y := by
    rw [hs', Real.sq_sqrt (by positivity)]; push_cast; ring
  have s'pos : 0 < s' := by rw [hs']; apply Real.sqrt_pos.mpr; positivity
  have hss' : s ≤ s' := by nlinarith [div_pos one_pos hY]
  have hXs : 1 ≤ X * s := by
    have : 1 / X ^ 2 ≤ s ^ 2 := by
      rw [ssq, div_le_div_iff₀ (by positivity) hY]
      rw [div_le_iff₀ (by positivity)] at hmX; linarith
    have hX0 : 0 < X := by linarith
    have : 1 ≤ (X * s) ^ 2 := by
      rw [mul_pow]; rw [div_le_iff₀ (by positivity)] at this; linarith
    nlinarith [mul_pos hX0 spos]
  have hE1 : E ≤ 1 := by rw [hE, Real.exp_le_one_iff]; have := div_pos hm' hY; linarith
  have hE0 : 0 < E := Real.exp_pos _
  have hE'0 : 0 < E' := Real.exp_pos _
  have hEE' : E - E' ≤ 1 / Y := by
    have : E' = E * exp (-(1/Y)) := by
      rw [hE', hE, ← Real.exp_add]; congr 1; push_cast; ring
    rw [this]
    have h3 := Real.add_one_le_exp (-(1/Y))
    have h1 : 1 - exp (-(1/Y)) ≤ 1 / Y := by linarith
    have h0 : 0 ≤ 1 - exp (-(1/Y)) := by
      have : exp (-(1/Y)) ≤ 1 := by rw [Real.exp_le_one_iff]; have := div_pos one_pos hY; linarith
      linarith
    have := mul_le_mul hE1 h1 h0 zero_le_one
    linarith
  -- first piece
  have t1 : 1 / s - 1 / s' ≤ X ^ 3 / Y := by
    have e1 : 1 / s - 1 / s' = (1 / Y) / (s * s' * (s + s')) := by
      have key : (s' - s) * (s + s') = 1 / Y := by
        have : (s' - s) * (s + s') = s' ^ 2 - s ^ 2 := by ring
        rw [this, s'sq, ssq]; ring
      field_simp
      field_simp at key
      linear_combination key
    rw [e1, div_div, div_le_div_iff₀ (by positivity) hY]
    have : 1 ≤ X ^ 3 * s ^ 3 := by
      have := pow_le_pow_left₀ zero_le_one hXs 3
      rw [mul_pow] at this; simpa using this
    have h3 : s ^ 3 ≤ s * s' * (s + s') := by nlinarith [mul_pos spos spos]
    have hX3 : 0 ≤ X ^ 3 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h3 hX3]
  have t1' : 0 ≤ 1 / s - 1 / s' := by
    rw [sub_nonneg]; exact one_div_le_one_div_of_le spos hss'
  have t2 : 1 / s' ≤ X := by
    rw [div_le_iff₀ s'pos]; nlinarith
  have hX3 : X ≤ X ^ 3 := by nlinarith
  have : E / s - E' / s' = E * (1 / s - 1 / s') + (E - E') * (1 / s') := by
    field_simp; ring
  rw [this]
  have hEE'0 : 0 ≤ E - E' ∨ E - E' < 0 := le_or_gt 0 _
  have q1 : E * (1 / s - 1 / s') ≤ X ^ 3 / Y := by
    calc E * (1 / s - 1 / s') ≤ 1 * (1 / s - 1 / s') := by gcongr
      _ ≤ X ^ 3 / Y := by linarith
  have q2 : (E - E') * (1 / s') ≤ X ^ 3 / Y := by
    rcases hEE'0 with h | h
    · calc (E - E') * (1 / s') ≤ (1 / Y) * X := by
            apply mul_le_mul hEE' t2 (by positivity) (by positivity)
        _ ≤ X ^ 3 / Y := by rw [one_div_mul_eq_div]; gcongr
    · have : (E - E') * (1 / s') ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg h.le (by positivity)
      have : 0 ≤ X ^ 3 / Y := by positivity
      linarith
  have : 2 * X ^ 3 / Y = X ^ 3 / Y + X ^ 3 / Y := by ring
  linarith


noncomputable def L6_K (Y X : ℝ) : ℕ := ⌈Y / X ^ 2⌉₊

noncomputable def L6_c (Y X : ℝ) (N k : ℕ) : ℝ :=
  if k ≤ N then ((min k (L6_K Y X) : ℕ) : ℝ) / (L6_K Y X) * L6_w Y (max (L6_K Y X) k) else 0

lemma L6_K_pos {Y X : ℝ} (hY : 0 < Y) (hX : 1 ≤ X) : 1 ≤ L6_K Y X := by
  unfold L6_K; apply Nat.one_le_iff_ne_zero.mpr; apply Nat.pos_iff_ne_zero.mp
  apply Nat.ceil_pos.mpr; have : 0 < X := by linarith
  positivity

lemma L6_K_ge {Y X : ℝ} (hX : 1 ≤ X) : Y ≤ X ^ 2 * L6_K Y X := by
  have h := Nat.le_ceil (Y / X ^ 2)
  have : 0 < X ^ 2 := by positivity
  rw [div_le_iff₀ this] at h; unfold L6_K; linarith

lemma L6_K_lt {Y X : ℝ} (hY : 0 < Y) (hX : 1 ≤ X) : ((L6_K Y X : ℕ) : ℝ) - 1 < Y / X ^ 2 := by
  have : 0 < X := by linarith
  have := Nat.ceil_lt_add_one (show 0 ≤ Y / X ^ 2 by positivity)
  unfold L6_K; linarith

lemma L6_wK {Y X : ℝ} (hY : 0 < Y) (hX : 1 ≤ X) : L6_w Y (L6_K Y X) ≤ X := by
  have hK := L6_K_pos hY hX
  have hK' : (0:ℝ) < L6_K Y X := by exact_mod_cast hK
  refine (L6_w_le hY hK).trans ?_
  rw [div_le_iff₀ (Real.sqrt_pos.mpr hK')]
  have h := L6_K_ge (Y := Y) hX
  have : √Y ≤ √(X ^ 2 * L6_K Y X) := Real.sqrt_le_sqrt h
  rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by linarith)] at this
  exact this

lemma L6_c_sq_le {Y X : ℝ} (hY : 0 < Y) (hX : 1 ≤ X) (N k : ℕ) (hk : 1 ≤ k) :
    L6_c Y X N k ^ 2 ≤ Y / k := by
  unfold L6_c
  split_ifs with h
  · set K := L6_K Y X
    have hK := L6_K_pos hY hX
    have hK' : (0:ℝ) < K := by exact_mod_cast hK
    have r0 : (0:ℝ) ≤ ((min k K : ℕ) : ℝ) / K := by positivity
    have r1 : ((min k K : ℕ) : ℝ) / K ≤ 1 := by
      rw [div_le_one hK']; exact_mod_cast min_le_right k K
    have hm : 1 ≤ max K k := le_max_of_le_right hk
    have h1 := L6_w_sq_le hY hm
    have h0 := L6_w_nonneg Y (max K k)
    have h2 : Y / ((max K k : ℕ) : ℝ) ≤ Y / k := by
      apply div_le_div_of_nonneg_left hY.le (by exact_mod_cast hk)
      exact_mod_cast le_max_right K k
    calc (((min k K : ℕ) : ℝ) / K * L6_w Y (max K k)) ^ 2
        ≤ (1 * L6_w Y (max K k)) ^ 2 := by gcongr
      _ ≤ Y / k := by rw [one_mul]; linarith
  · have : (0:ℝ) ≤ Y / k := by positivity
    simpa using this

lemma L6_S0 {Y X : ℝ} (hY : 0 < Y) (hX : 1 ≤ X) (N : ℕ) :
    ∑ k ∈ range (N+1), L6_c Y X N k ^ 2 ≤ Y * (1 + log N) := by
  rw [Finset.sum_range_succ']
  have h0 : L6_c Y X N 0 = 0 := by simp [L6_c]
  rw [h0]
  have : ∑ k ∈ range N, L6_c Y X N (k+1) ^ 2 ≤ ∑ k ∈ range N, Y * (1 / ((k:ℝ) + 1)) := by
    apply Finset.sum_le_sum; intro k _
    have := L6_c_sq_le hY hX N (k+1) (by omega)
    push_cast at this; rw [mul_one_div]; exact this
  rw [← Finset.mul_sum] at this
  have hh := harmonic_le_one_add_log N
  have e : ((harmonic N : ℚ) : ℝ) = ∑ k ∈ range N, 1 / ((k:ℝ) + 1) := by
    simp [harmonic]
  rw [e] at hh
  have := mul_le_mul_of_nonneg_left hh hY.le
  simp; linarith


lemma L6_c_low {Y X : ℝ} {N k : ℕ} (hkK : k ≤ L6_K Y X) (hkN : k ≤ N) :
    L6_c Y X N k = (k:ℝ) / (L6_K Y X) * L6_w Y (L6_K Y X) := by
  unfold L6_c; rw [if_pos hkN, min_eq_left hkK, max_eq_left hkK]

lemma L6_c_high {Y X : ℝ} (hY : 0 < Y) (hX : 1 ≤ X) {N k : ℕ} (hkK : L6_K Y X ≤ k) (hkN : k ≤ N) :
    L6_c Y X N k = L6_w Y k := by
  have hK' : (0:ℝ) < L6_K Y X := by exact_mod_cast L6_K_pos hY hX
  unfold L6_c; rw [if_pos hkN, min_eq_right hkK, max_eq_right hkK, div_self hK'.ne', one_mul]

lemma L6_S1 {Y X : ℝ} (hY : 0 < Y) (hX : 1 ≤ X) (N : ℕ) (hKN : L6_K Y X ≤ N)
    (hYN : Y ≤ N) (hwN : L6_w Y N ≤ 1 / Y) :
    ∑ k ∈ range (N+2), L6_d (L6_c Y X N) k ^ 2 ≤ 4 * X ^ 4 / Y := by
  have hK := L6_K_pos hY hX
  have hKY := L6_K_ge (Y := Y) hX
  have hwK := L6_wK hY hX
  have hw2 := L6_w_sq_le hY hK
  set K := L6_K Y X with hKdef
  set c := L6_c Y X N with hc
  have hK' : (0:ℝ) < K := by exact_mod_cast hK
  have hX0 : 0 < X := by linarith
  rw [Finset.sum_range_succ', Finset.sum_range_succ]
  have hd0 : L6_d c 0 = 0 := by simp [L6_d, hc, L6_c]
  have hdS : ∀ k, L6_d c (k+1) = c (k+1) - c k := by intro k; simp [L6_d]
  simp only [hdS, hd0]
  have hcN1 : c (N+1) = 0 := by simp [hc, L6_c]
  have hcN : c N = L6_w Y N := L6_c_high hY hX hKN le_rfl
  rw [hcN1, hcN, ← Finset.sum_range_add_sum_Ico _ hKN]
  -- ramp part
  have r1 : ∑ k ∈ range K, (c (k+1) - c k) ^ 2 ≤ X ^ 4 / Y := by
    have : ∀ k ∈ range K, (c (k+1) - c k) ^ 2 = (L6_w Y K / K) ^ 2 := by
      intro k hk
      have hk' := Finset.mem_range.mp hk
      rw [hc, L6_c_low (by omega) (by omega), L6_c_low (by omega) (by omega)]
      rw [← hKdef]; push_cast; congr 1; field_simp; ring
    rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [div_pow, le_div_iff₀ hY]
    have h0 : (K:ℝ) * (L6_w Y K ^ 2 / K ^ 2) * Y ≤ Y * Y / K ^ 2 := by
      have : (K:ℝ) * (L6_w Y K ^ 2 / K ^ 2) = L6_w Y K ^ 2 / K := by field_simp
      rw [this]
      calc L6_w Y K ^ 2 / K * Y ≤ Y / K / K * Y := by gcongr
        _ = Y * Y / K ^ 2 := by ring
    have h1 : Y * Y / K ^ 2 ≤ X ^ 4 := by
      rw [div_le_iff₀ (by positivity)]
      have := mul_le_mul hKY hKY hY.le (by positivity)
      nlinarith
    linarith
  -- middle part
  have r2 : ∑ k ∈ Ico K N, (c (k+1) - c k) ^ 2 ≤ 2 * X ^ 4 / Y := by
    have hterm : ∀ k ∈ Ico K N, (c (k+1) - c k) ^ 2
        ≤ (2 * X ^ 3 / Y) * (L6_w Y k - L6_w Y (k+1)) := by
      intro k hk
      obtain ⟨hk1, hk2⟩ := Finset.mem_Ico.mp hk
      rw [hc, L6_c_high hY hX (by omega) (by omega), L6_c_high hY hX hk1 (by omega)]
      have hk1' : 1 ≤ k := le_trans hK hk1
      have a1 := L6_w_anti hY hk1'
      have hmX : Y / X ^ 2 ≤ k := by
        rw [div_le_iff₀ (by positivity)]
        have : (K:ℝ) ≤ k := by exact_mod_cast hk1
        nlinarith [sq_nonneg X]
      have a2 := L6_w_diff hY hX hk1' hmX
      have : (L6_w Y (k+1) - L6_w Y k) ^ 2 = (L6_w Y k - L6_w Y (k+1)) * (L6_w Y k - L6_w Y (k+1)) := by
        ring
      rw [this]
      exact mul_le_mul_of_nonneg_right a2 (by linarith)
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.mul_sum, Finset.sum_Ico_eq_sum_range]
    have tel := Finset.sum_range_sub' (fun i => L6_w Y (K + i)) (N - K)
    simp only [← add_assoc] at tel
    rw [tel]
    simp only [add_zero, Nat.add_sub_cancel' hKN]
    have := L6_w_nonneg Y N
    have h2 : (2 * X ^ 3 / Y) * (L6_w Y K - L6_w Y N) ≤ (2 * X ^ 3 / Y) * X := by
      gcongr; linarith
    calc _ ≤ (2 * X ^ 3 / Y) * X := h2
      _ = 2 * X ^ 4 / Y := by ring
  -- end part
  have r3 : (0 - L6_w Y N) ^ 2 ≤ X ^ 4 / Y := by
    have hN : 1 ≤ N := le_trans hK hKN
    have hw1 : L6_w Y N ≤ 1 := by
      refine (L6_w_le hY hN).trans ?_
      rw [div_le_one (Real.sqrt_pos.mpr (by exact_mod_cast hN))]
      exact Real.sqrt_le_sqrt hYN
    have h0 := L6_w_nonneg Y N
    have : (0 - L6_w Y N) ^ 2 ≤ 1 / Y := by
      calc (0 - L6_w Y N) ^ 2 = L6_w Y N * L6_w Y N := by ring
        _ ≤ 1 * (1 / Y) := mul_le_mul hw1 hwN h0 zero_le_one
        _ = 1 / Y := one_mul _
    have : 1 / Y ≤ X ^ 4 / Y := by
      gcongr; nlinarith [one_le_pow₀ (n := 4) hX]
    linarith
  have : 4 * X ^ 4 / Y = X ^ 4 / Y + 2 * X ^ 4 / Y + X ^ 4 / Y := by ring
  linarith


lemma L6_sqrt_sum (m : ℕ) : ∑ n ∈ Ico 1 (m+1), 1 / √(n:ℝ) ≤ 2 * √(m:ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Ico_succ_top (by omega), Nat.cast_add_one]
    set a := √(m:ℝ)
    set b := √((m:ℝ) + 1)
    have ha : 0 ≤ a := Real.sqrt_nonneg _
    have hb : 0 < b := Real.sqrt_pos.mpr (by positivity)
    have ha2 : a ^ 2 = m := Real.sq_sqrt (by positivity)
    have hb2 : b ^ 2 = m + 1 := Real.sq_sqrt (by positivity)
    have : 1 / b ≤ 2 * b - 2 * a := by
      rw [div_le_iff₀ hb]; nlinarith [sq_nonneg (a - b)]
    linarith

lemma L6_vsum {Y X : ℝ} (hY : 0 < Y) (hX : 1 ≤ X) (N : ℕ) :
    ∑ n ∈ Icc 1 N, |L6_w Y n - L6_c Y X N n| ≤ 4 * Y / X := by
  have hK := L6_K_pos hY hX
  have hKlt := L6_K_lt hY hX
  set K := L6_K Y X with hKdef
  have hK' : (0:ℝ) < K := by exact_mod_cast hK
  have hX0 : 0 < X := by linarith
  have hpt : ∀ n ∈ Icc 1 N, |L6_w Y n - L6_c Y X N n|
      ≤ if n ∈ Ico 1 K then 2 * √Y * (1 / √(n:ℝ)) else 0 := by
    intro n hn
    obtain ⟨hn1, hn2⟩ := Finset.mem_Icc.mp hn
    split_ifs with h
    · obtain ⟨_, hnK⟩ := Finset.mem_Ico.mp h
      rw [L6_c_low (by omega) hn2]
      have w1 := L6_w_le hY hn1
      have w2 := L6_w_le hY hK
      have w0 := L6_w_nonneg Y n
      have wK0 := L6_w_nonneg Y K
      have hn' : (0:ℝ) < n := by exact_mod_cast hn1
      have w3 : √Y / √(K:ℝ) ≤ √Y / √(n:ℝ) := by
        apply div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (Real.sqrt_pos.mpr hn')
        apply Real.sqrt_le_sqrt; exact_mod_cast hnK.le
      have r0 : (0:ℝ) ≤ (n:ℝ) / K := by positivity
      have r1 : (n:ℝ) / K ≤ 1 := by rw [div_le_one hK']; exact_mod_cast hnK.le
      have : (n:ℝ) / K * L6_w Y K ≤ L6_w Y K := by nlinarith
      have : 0 ≤ (n:ℝ) / K * L6_w Y K := by positivity
      rw [abs_le]; constructor
      · have : 2 * √Y * (1 / √(n:ℝ)) = 2 * (√Y / √(n:ℝ)) := by ring
        linarith
      · have : 2 * √Y * (1 / √(n:ℝ)) = 2 * (√Y / √(n:ℝ)) := by ring
        linarith
    · have hnK : K ≤ n := by
        by_contra hc; exact h (Finset.mem_Ico.mpr ⟨hn1, by omega⟩)
      rw [L6_c_high hY hX hnK hn2, sub_self, abs_zero]
  refine (Finset.sum_le_sum hpt).trans ?_
  rw [Finset.sum_ite_mem]
  have hsub : Icc 1 N ∩ Ico 1 K ⊆ Ico 1 K := Finset.inter_subset_right
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans ?_
  rw [← Finset.mul_sum]
  have hK1 : K = (K - 1) + 1 := by omega
  rw [hK1]
  refine (mul_le_mul_of_nonneg_left (L6_sqrt_sum (K-1)) (by positivity)).trans ?_
  have : ((K - 1 : ℕ) : ℝ) ≤ Y / X ^ 2 := by
    rw [Nat.cast_sub hK]; push_cast; linarith
  have h2 : √((K - 1 : ℕ) : ℝ) ≤ √Y / X := by
    calc √((K - 1 : ℕ) : ℝ) ≤ √(Y / X ^ 2) := Real.sqrt_le_sqrt this
      _ = √Y / X := by rw [Real.sqrt_div' _ (by positivity), Real.sqrt_sq hX0.le]
  calc 2 * √Y * (2 * √((K - 1 : ℕ) : ℝ)) ≤ 2 * √Y * (2 * (√Y / X)) := by gcongr
    _ = 4 * (√Y * √Y) / X := by ring
    _ = 4 * Y / X := by rw [Real.mul_self_sqrt hY.le]


lemma L6_main (N : ℕ) (hN : 2 ≤ N) (ε : ℝ) (hε : 0 < ε) (X : ℝ) (hX1 : 1 ≤ X) (hXM : X ≤ N) :
    ∃ v : ℕ → ℝ, ∃ a : ℝ → ℂ, MeasureTheory.Integrable a ∧
      ∑ n ∈ Icc 1 N, |v n| ≤ 4 * (N:ℝ) / X ∧
      ∫ ξ, ‖a ξ‖ ≤ (4 * (1 + 1/ε)) * (N:ℝ) ^ ε * X ∧
      ∀ n ∈ Icc 1 N, ((L6_w ((N:ℝ) / (2 * log N)) n - v n : ℝ) : ℂ)
        = ∫ ξ, a ξ * L6_e (ξ * n / ((N:ℝ) / (2 * log N))) := by
  set L := log (N:ℝ) with hL
  set Y := (N:ℝ) / (2 * L) with hYdef
  have hN' : (2:ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : (0:ℝ) < N := by linarith
  have hL2 : 1 ≤ 2 * L := by
    have := Real.log_two_gt_d9
    have : log 2 ≤ L := Real.log_le_log (by norm_num) hN'
    linarith
  have hLpos : 0 < L := by linarith
  have hY : 0 < Y := by positivity
  have hYN : Y ≤ N := by
    rw [hYdef, div_le_iff₀ (by positivity)]; nlinarith
  have hX0 : 0 < X := by linarith
  have hKN : L6_K Y X ≤ N := by
    unfold L6_K; apply Nat.ceil_le.mpr
    calc Y / X ^ 2 ≤ Y / 1 := by
          apply div_le_div_of_nonneg_left hY.le one_pos; nlinarith
      _ ≤ N := by rw [div_one]; exact hYN
  have hwN : L6_w Y N ≤ 1 / Y := by
    unfold L6_w
    have hNY : (N:ℝ) / Y = 2 * L := by rw [hYdef]; field_simp
    rw [hNY]
    have he : exp (-(2 * L)) = ((N:ℝ) * N)⁻¹ := by
      rw [Real.exp_neg, two_mul, Real.exp_add, hL, Real.exp_log hNpos]
    rw [he]
    have hs : 1 ≤ √(2 * L) := by rw [Real.one_le_sqrt]; exact hL2
    calc ((N:ℝ) * N)⁻¹ / √(2 * L) ≤ ((N:ℝ) * N)⁻¹ / 1 := by
          apply div_le_div_of_nonneg_left (by positivity) one_pos hs
      _ ≤ 1 / Y := by
          rw [div_one, ← one_div]
          apply one_div_le_one_div_of_le hY
          nlinarith
  set c := L6_c Y X N with hc
  have hcN1 : c (N+1) = 0 := by simp [hc, L6_c]
  refine ⟨fun n => L6_w Y n - c n, L6_a Y c (N+1), L6_a_int Y c (N+1), ?_, ?_, ?_⟩
  · refine (L6_vsum hY hX1 N).trans ?_
    gcongr
  · rw [L6_a_norm hY]
    have h1 := L6_L1 hY (Y^2/X^4) (Y/X) (by positivity) (by positivity) c N hcN1
    have hI := L6_wint hY hX0
    have hS0 := L6_S0 hY hX1 N
    have hS1 := L6_S1 hY hX1 N hKN hYN hwN
    have hJ : ∫ ξ in (-(Y/2))..(Y/2), ‖L6_P Y c (N+1) ξ‖
        ≤ Y / X / 2 * (π * X ^ 2 / 4)
          + 1 / (2 * (Y / X)) * (Y * (Y * (1 + L)) + Y ^ 2 / X ^ 4 * (Y * (4 * X ^ 4 / Y))) := by
      refine h1.trans ?_
      gcongr
    have hLe : L ≤ (N:ℝ) ^ ε / ε := Real.log_le_rpow_div hNpos.le hε
    have hNe : 1 ≤ (N:ℝ) ^ ε := Real.one_le_rpow (by linarith) hε.le
    have e1 : Y⁻¹ * (Y / X / 2 * (π * X ^ 2 / 4)
          + 1 / (2 * (Y / X)) * (Y * (Y * (1 + L)) + Y ^ 2 / X ^ 4 * (Y * (4 * X ^ 4 / Y))))
        = X * (π / 8 + (1 + L) / 2 + 2) := by
      field_simp; ring
    have hpi := Real.pi_lt_d2
    calc Y⁻¹ * ∫ ξ in (-(Y/2))..(Y/2), ‖L6_P Y c (N+1) ξ‖
        ≤ Y⁻¹ * (Y / X / 2 * (π * X ^ 2 / 4)
          + 1 / (2 * (Y / X)) * (Y * (Y * (1 + L)) + Y ^ 2 / X ^ 4 * (Y * (4 * X ^ 4 / Y)))) := by
          gcongr
      _ = X * (π / 8 + (1 + L) / 2 + 2) := e1
      _ ≤ X * (3 + (N:ℝ) ^ ε / ε) := by
          apply mul_le_mul_of_nonneg_left _ hX0.le; linarith
      _ ≤ (4 * (1 + 1/ε)) * (N:ℝ) ^ ε * X := by
          have : (N:ℝ) ^ ε / ε = (N:ℝ) ^ ε * (1/ε) := by ring
          rw [this]
          have : 0 ≤ (N:ℝ) ^ ε * (1/ε) := by positivity
          have : 0 ≤ 1/ε := by positivity
          nlinarith
  · intro n hn
    obtain ⟨_, hn2⟩ := Finset.mem_Icc.mp hn
    rw [L6_repr hY c (N+1) n (by omega)]
    push_cast; ring



/-- H1 Fourier approximation of the weight (Green Prop 12.1 item 6). -/
theorem L6 : ∃ C : ℝ, 0 ≤ C ∧ ∀ ε > (0 : ℝ), ∃ D : ℝ, ∀ᶠ N : ℕ in atTop,
  let M : ℝ := N
  let Y := M / (2 * log M)
  let w : ℕ → ℝ := fun n => exp (-(n / Y)) / √(n / Y)
  let e : ℝ → ℂ := fun t => Complex.exp (2 * π * Complex.I * t)
  let S := Icc 1 N
  ∀ X : ℝ, 1 ≤ X → X ≤ M → ∃ v : ℕ → ℝ, ∃ a : ℝ → ℂ, MeasureTheory.Integrable a ∧
    ∑ n ∈ S, |v n| ≤ C * M / X ∧ ∫ ξ, ‖a ξ‖ ≤ D * M ^ ε * X ∧
    ∀ n ∈ S, ((w n - v n : ℝ) : ℂ) = ∫ ξ, a ξ * e (ξ * n / Y) := by
  refine ⟨4, by norm_num, fun ε hε => ⟨4 * (1 + 1/ε), ?_⟩⟩
  filter_upwards [eventually_ge_atTop 2] with N hN
  intro M Y w e S X hX1 hXM
  exact L6_main N hN ε hε X hX1 hXM


end G65H1

theorem OMA.solution : OMA.R_Green65_green_65_variants_prime_minus_one_R1.H1 := by
  obtain ⟨C1, hC1, h1⟩ := G65H1.L1
  obtain ⟨C2, hC2, h2⟩ := G65H1.L2
  obtain ⟨C3, hC3, h3⟩ := G65H1.L3
  obtain ⟨C4, hC4, h4⟩ := G65H1.L45 ⟨C3, hC3, h3⟩
  obtain ⟨C6, hC6, h6⟩ := G65H1.L6
  refine ⟨C1 + C2 + C3 + C4 + C6, fun ε hε => ?_⟩
  obtain ⟨D, hD⟩ := h6 ε hε
  refine ⟨D, ?_⟩
  filter_upwards [h1, h2, h3, h4, hD, eventually_ge_atTop 1] with N a1 a2 a3 a4 a6 hN
  dsimp only at *
  have hp : (0 : ℝ) ≤ (N : ℝ) ^ (11 / 12 : ℝ) := by positivity
  refine ⟨?_, ?_, ?_⟩
  · exact a1.trans (by gcongr; linarith)
  · intro σ γ η hσ0 hσ1 hγ
    obtain ⟨b4, b5⟩ := a4 σ γ η hσ0 hσ1 hγ
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact (a2 σ hσ0 hσ1).trans (by gcongr; linarith)
    · intro hη
      exact (a3 σ γ η hσ0 hσ1 hγ hη).trans (by gcongr; linarith)
    · exact b4.trans (by gcongr; linarith)
    · intro hγ0
      exact (b5 hγ0).trans (by gcongr; linarith)
  · intro X hX1 hXM
    obtain ⟨v, a, ha, hv, hai, hid⟩ := a6 X hX1 hXM
    refine ⟨v, a, ha, hv.trans ?_, hai, hid⟩
    gcongr
    linarith
