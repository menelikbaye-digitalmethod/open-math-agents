import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H1_R1

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R1.H1.R1.H2.R2 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R1.H1.R1.H2
-- Credit: @tugayabdulla
--
-- The Mellin route to the additive-twist continuations. For an elliptic curve E over Q with
-- L-series coefficients a_n and a rational 0 <= r < 1, put F(y) = sum_n a_n e(n (r + i y)), the
-- q-expansion along the vertical line through the cusp r. Its Mellin transform is
-- (2 pi)^(-s) Gamma(s) sum_n a_n e(n r) n^(-s) on Re s > 3/2 (termwise Gamma integrals), and it is
-- entire and bounded on 0 <= Re s <= 2 as soon as F decays exponentially at infinity (automatic)
-- and faster than any power of y as y -> 0+.
-- H1: absolute convergence of the L-series on Re s > 3/2.
-- H2: rapid decay of F at each rational cusp r, the analytic input supplied by modularity
--     (F is a weight-two cusp form restricted to the vertical line through the cusp r).
-- The analysis (Mellin transform, Gamma integrals, termwise integration) is proved here.

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H1_R1_H2_R2

open Complex MeasureTheory Filter Asymptotics Set Topology

/-- Absolute convergence of the L-series on the half-plane `Re s > 3/2`. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic], ∀ s : ℂ, 3 / 2 < s.re →
    LSeriesSummable (fun n : ℕ ↦ (E.LFunction n : ℂ)) s

/-- Rapid decay at each rational cusp: the q-expansion along the vertical line through `r`
is `O(y ^ N)` as `y → 0+`, for every `N`. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic], ∀ r : ℚ, 0 ≤ r → r < 1 → ∀ N : ℕ,
    (fun y : ℝ => ∑' n : ℕ, (E.LFunction n : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * n * (((r : ℝ) : ℂ) + Complex.I * y)))
      =O[𝓝[>] 0] fun t : ℝ => t ^ (N : ℝ)

private lemma bot_aux (f : ℝ → ℂ)
    (hbot : ∀ N : ℕ, f =O[𝓝[>] 0] fun t : ℝ => t ^ (N : ℝ)) (N : ℕ) :
    f =O[𝓝[>] 0] (· ^ (-(-(N : ℝ)))) := by
  simpa only [neg_neg] using hbot N

private lemma conv_aux (f : ℝ → ℂ) (hc : ContinuousOn f (Ioi 0))
    (htop : f =O[atTop] fun t : ℝ => Real.exp (-Real.pi * t))
    (hbot : ∀ N : ℕ, f =O[𝓝[>] 0] fun t : ℝ => t ^ (N : ℝ)) (s : ℂ) (hs : -1 < s.re) :
    IntegrableOn (fun t : ℝ => t ^ (s.re - 1) * ‖f t‖) (Ioi 0) := by
  have hli : LocallyIntegrableOn f (Ioi 0) := hc.locallyIntegrableOn measurableSet_Ioi
  have h := mellinConvergent_of_isBigO_rpow_exp Real.pi_pos hli htop (bot_aux f hbot 1)
    (s := s) (by simpa using hs)
  rw [MellinConvergent,
    mellin_convergent_iff_norm Subset.rfl measurableSet_Ioi hli.aestronglyMeasurable] at h
  exact h

lemma mellin_entire_bounded (f : ℝ → ℂ) (hc : ContinuousOn f (Ioi 0))
    (htop : f =O[atTop] fun t : ℝ => Real.exp (-Real.pi * t))
    (hbot : ∀ N : ℕ, f =O[𝓝[>] 0] fun t : ℝ => t ^ (N : ℝ)) :
    Differentiable ℂ (mellin f) ∧
      ∃ M : ℝ, ∀ s : ℂ, s.re ∈ Icc (0 : ℝ) 2 → ‖mellin f s‖ ≤ M := by
  have hli : LocallyIntegrableOn f (Ioi 0) := hc.locallyIntegrableOn measurableSet_Ioi
  refine ⟨fun s => ?_, ?_⟩
  · obtain ⟨N, hN⟩ := exists_nat_gt (-s.re)
    exact mellin_differentiableAt_of_isBigO_rpow_exp Real.pi_pos hli htop (bot_aux f hbot N)
      (by linarith)
  · have h0 := conv_aux f hc htop hbot 0 (by simp)
    have h2 := conv_aux f hc htop hbot 2 (by norm_num)
    simp only [zero_re, zero_sub, re_ofNat] at h0 h2
    refine ⟨∫ t in Ioi 0, (t ^ (-1 : ℝ) * ‖f t‖ + t ^ ((2 : ℝ) - 1) * ‖f t‖), ?_⟩
    intro s hs
    rw [mellin]
    refine norm_integral_le_of_norm_le (h0.add h2) ?_
    refine (ae_restrict_mem measurableSet_Ioi).mono fun t ht => ?_
    have ht' : (0 : ℝ) < t := ht
    rw [norm_smul, norm_cpow_eq_rpow_re_of_pos ht', sub_re, one_re, ← add_mul]
    gcongr
    have e1 : (2 : ℝ) - 1 = 1 := by norm_num
    rw [e1]
    rcases le_total t 1 with h | h
    · exact le_add_of_le_of_nonneg
        (Real.rpow_le_rpow_of_exponent_ge ht' h (by linarith [hs.1])) (Real.rpow_nonneg ht'.le _)
    · exact le_add_of_nonneg_of_le (Real.rpow_nonneg ht'.le _)
        (Real.rpow_le_rpow_of_exponent_le h (by linarith [hs.2]))

private lemma norm_exp_two_pi_I_D (n : ℕ) (r : ℝ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * n * ((r : ℝ) : ℂ))‖ = 1 := by
  rw [Complex.norm_exp]
  simp

private lemma coeff_bound_D (a : ℕ → ℂ) (ha0 : a 0 = 0) (h2 : LSeriesSummable a 2) (n : ℕ) :
    ‖a n‖ ≤ (∑' k, ‖LSeries.term a 2 k‖) * (n : ℝ) ^ 2 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [ha0]
  have hle : ‖LSeries.term a 2 n‖ ≤ ∑' k, ‖LSeries.term a 2 k‖ :=
    h2.norm.le_tsum n (fun _ _ => norm_nonneg _)
  have hpos : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
  have heq : ‖LSeries.term a 2 n‖ = ‖a n‖ / (n : ℝ) ^ 2 := by
    rw [LSeries.norm_term_eq, if_neg hn]
    norm_num
  rw [heq, div_le_iff₀ hpos] at hle
  exact hle

lemma mellin_qser_eq (a : ℕ → ℂ) (r : ℝ) (ha0 : a 0 = 0)
    (hsum : ∀ s : ℂ, 3 / 2 < s.re → LSeriesSummable a s) (s : ℂ) (hs : 3 / 2 < s.re) :
    mellin (fun y : ℝ => ∑' n : ℕ, a n *
      Complex.exp (2 * Real.pi * Complex.I * n * ((r : ℂ) + Complex.I * y))) s =
      ((2 * Real.pi : ℝ) : ℂ) ^ (-s) * Complex.Gamma s *
        LSeries (fun n : ℕ => a n * Complex.exp (2 * Real.pi * Complex.I * n * ((r : ℝ) : ℂ))) s := by
  set b : ℕ → ℂ := fun n => a n * Complex.exp (2 * Real.pi * Complex.I * n * ((r : ℝ) : ℂ))
    with hb
  have hb0 : b 0 = 0 := by simp [hb, ha0]
  have hnb : ∀ n, ‖b n‖ = ‖a n‖ := fun n => by
    rw [hb]; dsimp only; rw [norm_mul, norm_exp_two_pi_I_D, mul_one]
  have hs0 : 0 < s.re := by linarith
  set p : ℕ → ℝ := fun n => 2 * Real.pi * n with hp
  have hpp : ∀ n, b n = 0 ∨ 0 < p n := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · exact Or.inl hb0
    · right; simp only [hp]; have : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
      positivity
  have h2 : LSeriesSummable a 2 := hsum 2 (by norm_num)
  set C := ∑' k, ‖LSeries.term a 2 k‖
  have hterm : ∀ (t : ℝ) (n : ℕ), a n *
      Complex.exp (2 * Real.pi * Complex.I * n * ((r : ℂ) + Complex.I * t)) =
      b n * ((Real.exp (-p n * t) : ℝ) : ℂ) := by
    intro t n
    rw [hb, hp]; dsimp only
    rw [Complex.ofReal_exp, mul_assoc (a n), ← Complex.exp_add]
    congr 2
    push_cast
    ring_nf
    rw [Complex.I_sq]
    ring
  have hF : ∀ t ∈ Ioi (0:ℝ), HasSum (fun n => b n * ((Real.exp (-p n * t) : ℝ) : ℂ))
      (∑' n : ℕ, a n *
        Complex.exp (2 * Real.pi * Complex.I * n * ((r : ℂ) + Complex.I * t))) := by
    intro t ht
    simp_rw [hterm t]
    apply Summable.hasSum
    have ht' : 0 < 2 * Real.pi * t := by
      have := Real.pi_pos; have : (0:ℝ) < t := ht; positivity
    refine Summable.of_norm_bounded
      ((Real.summable_pow_mul_exp_neg_nat_mul 2 ht').mul_left C) (fun n => ?_)
    rw [norm_mul, hnb, Complex.norm_real, Real.norm_eq_abs, Real.abs_exp]
    have : Real.exp (-p n * t) = Real.exp (-(2 * Real.pi * t) * n) := by
      rw [hp]; congr 1; ring
    rw [this, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (coeff_bound_D a ha0 h2 n) (Real.exp_pos _).le
  have h_sum : Summable fun n => ‖b n‖ / (p n) ^ s.re := by
    have hL := (hsum s hs).norm
    have := hL.mul_left (((2 * Real.pi) ^ s.re)⁻¹)
    refine this.congr (fun n => ?_)
    rw [LSeries.norm_term_eq, hnb]
    rcases eq_or_ne n 0 with rfl | hn
    · simp [ha0]
    rw [if_neg hn, hp]; dsimp only
    rw [Real.mul_rpow (by positivity) (Nat.cast_nonneg _)]
    field_simp
  have H := hasSum_mellin hpp hs0 hF h_sum
  rw [← H.tsum_eq, LSeries, ← tsum_mul_left]
  congr 1
  ext n
  rcases eq_or_ne n 0 with rfl | hn
  · simp [hb0]
  rw [LSeries.term_of_ne_zero hn, hp]
  dsimp only
  have hpi : (0:ℝ) ≤ 2 * Real.pi := by positivity
  rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hpi (Nat.cast_nonneg _),
    Complex.cpow_neg]
  push_cast
  have h1 : ((2:ℂ) * Real.pi) ^ s ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]; simp [Real.pi_ne_zero]
  have h2 : (n : ℂ) ^ s ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]; simp [hn]
  field_simp


lemma coeff_bound (a : ℕ → ℂ) (h : LSeriesSummable a 2) (ha0 : a 0 = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ‖a n‖ ≤ C * (n : ℝ) ^ 2 := by
  obtain ⟨B, hB⟩ := (h.tendsto_cofinite_zero.norm).bddAbove_range_of_cofinite
  refine ⟨max B 0, le_max_right _ _, fun n => ?_⟩
  rcases eq_or_ne n 0 with rfl | hn
  · simp [ha0]
  have h1 : ‖LSeries.term a 2 n‖ ≤ B := hB ⟨n, rfl⟩
  rw [LSeries.norm_term_eq, if_neg hn] at h1
  have hpos : (0 : ℝ) < (n : ℝ) ^ ((2 : ℂ).re) := by
    have : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
    positivity
  have h2 : (n : ℝ) ^ ((2 : ℂ).re) = (n : ℝ) ^ 2 := by
    norm_num
  rw [div_le_iff₀ hpos, h2] at h1
  exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))

private lemma norm_qterm (a : ℕ → ℂ) (r y : ℝ) (n : ℕ) :
    ‖a n * Complex.exp (2 * Real.pi * Complex.I * n * ((r : ℂ) + Complex.I * y))‖ =
      ‖a n‖ * Real.exp (-(2 * Real.pi * n * y)) := by
  rw [norm_mul, Complex.norm_exp]
  congr 2
  simp [mul_add, Complex.mul_re, Complex.mul_im]

private lemma qterm_bound (a : ℕ → ℂ) (r C δ y : ℝ) (hC : ∀ n : ℕ, ‖a n‖ ≤ C * (n : ℝ) ^ 2)
    (hy : δ ≤ y) (n : ℕ) :
    ‖a n * Complex.exp (2 * Real.pi * Complex.I * n * ((r : ℂ) + Complex.I * y))‖ ≤
      C * ((n : ℝ) ^ 2 * Real.exp (-(2 * Real.pi * δ) * n)) := by
  rw [norm_qterm, ← mul_assoc]
  apply mul_le_mul (hC n) _ (Real.exp_pos _).le ((norm_nonneg _).trans (hC n))
  apply Real.exp_le_exp.mpr
  have : (0 : ℝ) ≤ 2 * Real.pi * n := by positivity
  nlinarith

lemma qser_continuousOn (a : ℕ → ℂ) (r C : ℝ) (hC : ∀ n : ℕ, ‖a n‖ ≤ C * (n : ℝ) ^ 2) :
    ContinuousOn (fun y : ℝ => ∑' n : ℕ, a n *
      Complex.exp (2 * Real.pi * Complex.I * n * ((r : ℂ) + Complex.I * y))) (Ioi 0) := by
  intro y0 hy0
  have hy0' : (0 : ℝ) < y0 := hy0
  have hδ : (0 : ℝ) < 2 * Real.pi * (y0 / 2) := by positivity
  have hcont : ContinuousOn (fun y : ℝ => ∑' n : ℕ, a n *
      Complex.exp (2 * Real.pi * Complex.I * n * ((r : ℂ) + Complex.I * y))) (Ioi (y0 / 2)) := by
    refine continuousOn_tsum (u := fun n : ℕ =>
      C * ((n : ℝ) ^ 2 * Real.exp (-(2 * Real.pi * (y0 / 2)) * n))) (fun n => ?_)
      ((Real.summable_pow_mul_exp_neg_nat_mul 2 hδ).mul_left C) (fun n y hy => ?_)
    · fun_prop
    · exact qterm_bound a r C (y0 / 2) y hC (le_of_lt hy) n
  have hmem : Ioi (y0 / 2) ∈ 𝓝 y0 := Ioi_mem_nhds (by linarith)
  exact (hcont.continuousAt hmem).continuousWithinAt

lemma qser_isBigO_atTop (a : ℕ → ℂ) (r C : ℝ) (ha0 : a 0 = 0)
    (hC : ∀ n : ℕ, ‖a n‖ ≤ C * (n : ℝ) ^ 2) :
    (fun y : ℝ => ∑' n : ℕ, a n *
      Complex.exp (2 * Real.pi * Complex.I * n * ((r : ℂ) + Complex.I * y)))
      =O[atTop] fun t : ℝ => Real.exp (-Real.pi * t) := by
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have hs : Summable fun n : ℕ => C * ((n : ℝ) ^ 2 * Real.exp (-Real.pi * n)) :=
    (Real.summable_pow_mul_exp_neg_nat_mul 2 hpi).mul_left C
  set K := ∑' n : ℕ, C * ((n : ℝ) ^ 2 * Real.exp (-Real.pi * n)) with hK
  refine IsBigO.of_bound K ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with y hy
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  refine tsum_of_norm_bounded (hs.hasSum.mul_right (Real.exp (-Real.pi * y))) (fun n => ?_)
  rcases eq_or_ne n 0 with rfl | hn
  · simp [ha0]
  rw [norm_qterm]
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  calc ‖a n‖ * Real.exp (-(2 * Real.pi * n * y))
      ≤ (C * (n : ℝ) ^ 2) * Real.exp (-Real.pi * n + -Real.pi * y) := by
        apply mul_le_mul (hC n) _ (Real.exp_pos _).le ((norm_nonneg _).trans (hC n))
        apply Real.exp_le_exp.mpr
        have h1 : (n : ℝ) + y ≤ 2 * n * y := by nlinarith
        nlinarith
    _ = C * ((n : ℝ) ^ 2 * Real.exp (-Real.pi * n)) * Real.exp (-Real.pi * y) := by
        rw [Real.exp_add]; ring

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 E hE r hr0 hr1
  have ha0 : ((E.LFunction 0 : ℤ) : ℂ) = 0 := by simp
  obtain ⟨C, hC0, hC⟩ := coeff_bound (fun n : ℕ ↦ (E.LFunction n : ℂ)) (h1 E 2 (by norm_num)) ha0
  obtain ⟨hdiff, M, hM⟩ := mellin_entire_bounded _
    (qser_continuousOn (fun n : ℕ ↦ (E.LFunction n : ℂ)) (r : ℝ) C hC)
    (qser_isBigO_atTop (fun n : ℕ ↦ (E.LFunction n : ℂ)) (r : ℝ) C ha0 hC)
    (h2 E r hr0 hr1)
  exact ⟨_, hdiff, ⟨M, hM⟩, fun s hs =>
    mellin_qser_eq (fun n : ℕ ↦ (E.LFunction n : ℂ)) (r : ℝ) ha0 (h1 E) s hs⟩

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H1_R1_H2_R2
