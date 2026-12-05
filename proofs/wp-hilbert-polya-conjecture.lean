import OMAStatements.S_wp_hilbert_polya_conjecture
import Mathlib

namespace OMA.P_wp_hilbert_polya_conjecture

open OMA.S_wp_hilbert_polya_conjecture Complex MeasureTheory Set Filter
open scoped Topology Real Nat

/-! ### Part 1: Boundedness of spectrum of a bounded operator -/

private lemma hilbertPolyaSpectrum_bounded_of_has
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (hHP : HasHilbertPolyaSpectrum E) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ ρ ∈ nontrivialZetaZeros, |ρ.im| ≤ M := by
  obtain ⟨H, _, hspec⟩ := hHP
  by_cases hnt : Nontrivial E
  · refine ⟨‖H‖, norm_nonneg H, ?_⟩
    intro ρ hρ
    have hmem : (ρ.im : ℂ) ∈ spectrum ℂ H := by
      rw [hspec]
      exact ⟨ρ.im, ⟨ρ, hρ, rfl⟩, rfl⟩
    have hle : ‖(ρ.im : ℂ)‖ ≤ ‖H‖ := spectrum.norm_le_norm_of_mem hmem
    simpa [Complex.norm_real, Real.norm_eq_abs] using hle
  · rw [not_nontrivial_iff_subsingleton] at hnt
    refine ⟨0, le_rfl, ?_⟩
    intro ρ hρ
    have hmem : (ρ.im : ℂ) ∈ spectrum ℂ H := by
      rw [hspec]
      exact ⟨ρ.im, ⟨ρ, hρ, rfl⟩, rfl⟩
    have hunit : IsUnit (algebraMap ℂ (E →L[ℂ] E) (ρ.im : ℂ) - H) := by
      refine ⟨⟨0, 0, Subsingleton.elim _ _, Subsingleton.elim _ _⟩, Subsingleton.elim _ _⟩
    exact absurd hunit hmem

/-! ### Part 2: The entire completed zeta function `ξ` and its zeros / lower bound -/

private noncomputable def xi (s : ℂ) : ℂ :=
  s * (1 - s) * completedRiemannZeta₀ s - 1

private lemma differentiable_xi : Differentiable ℂ xi := by
  unfold xi
  exact ((differentiable_id.mul (differentiable_const 1 |>.sub differentiable_id)).mul
    differentiable_completedZeta₀).sub (differentiable_const 1)

private lemma xi_zero : xi 0 = -1 := by simp [xi]

private lemma xi_one : xi 1 = -1 := by simp [xi]

private lemma xi_one_sub (s : ℂ) : xi (1 - s) = xi s := by
  unfold xi
  rw [completedRiemannZeta₀_one_sub]
  ring

private lemma xi_eq_mul_completedRiemannZeta {s : ℂ} (h0 : s ≠ 0) (h1 : s ≠ 1) :
    xi s = s * (1 - s) * completedRiemannZeta s := by
  have h1s : 1 - s ≠ 0 := sub_ne_zero.mpr h1.symm
  unfold xi
  rw [completedRiemannZeta_eq]
  field_simp [h0, h1s]
  ring

private lemma xi_eq_zero_mem_nontrivial {s : ℂ} (hs : xi s = 0) :
    s ∈ nontrivialZetaZeros := by
  have h0 : s ≠ 0 := by rintro rfl; rw [xi_zero] at hs; norm_num at hs
  have h1 : s ≠ 1 := by rintro rfl; rw [xi_one] at hs; norm_num at hs
  have h1s : 1 - s ≠ 0 := sub_ne_zero.mpr h1.symm
  have hcomp : completedRiemannZeta s = 0 := by
    rw [xi_eq_mul_completedRiemannZeta h0 h1] at hs
    rcases mul_eq_zero.mp hs with h | h
    · rcases mul_eq_zero.mp h with rfl | h'
      · exact absurd rfl h0
      · exact absurd h' h1s
    · exact h
  have hzeta : riemannZeta s = 0 := by
    rw [riemannZeta_def_of_ne_zero h0, hcomp, zero_div]
  have hre_lt : s.re < 1 := by
    by_contra hge
    push Not at hge
    exact riemannZeta_ne_zero_of_one_le_re hge hzeta
  have hre_pos : 0 < s.re := by
    by_contra hle
    push Not at hle
    have hcomp' : completedRiemannZeta (1 - s) = 0 := by
      rw [completedRiemannZeta_one_sub, hcomp]
    have hzeta' : riemannZeta (1 - s) = 0 := by
      rw [riemannZeta_def_of_ne_zero h1s, hcomp', zero_div]
    have hre' : 1 ≤ (1 - s).re := by simp; linarith
    exact riemannZeta_ne_zero_of_one_le_re hre' hzeta'
  exact ⟨hzeta, hre_pos, hre_lt⟩

private lemma xi_lower_bound_even (n : ℕ) (hn : 2 ≤ n) :
    ((n - 1).factorial : ℝ) / Real.pi ^ n ≤ ‖xi ((2 * n : ℕ) : ℂ)‖ := by
  set s : ℂ := ((2 * n : ℕ) : ℂ)
  have hs0 : s ≠ 0 := by
    simp only [s, ne_eq, Nat.cast_eq_zero]; omega
  have hs1 : s ≠ 1 := by
    simp only [s, ne_eq, Nat.cast_eq_one]; omega
  have hre : 1 < s.re := by
    simp only [s, Complex.natCast_re]; exact_mod_cast (show 1 < 2 * n by omega)
  rw [xi_eq_mul_completedRiemannZeta hs0 hs1, completedZeta_eq_tsum_of_one_lt_re hre]
  have hs2 : s / 2 = (n : ℂ) := by
    simp only [s, Nat.cast_mul, Nat.cast_ofNat]
    ring
  have hneg_s2 : -s / 2 = (-(n : ℝ) : ℂ) := by
    simp only [s, Nat.cast_mul, Nat.cast_ofNat, Complex.ofReal_natCast]
    ring
  have hgam : Complex.Gamma (s / 2) = ((n - 1).factorial : ℂ) := by
    rw [hs2]
    have hsub : (n : ℂ) = ((n - 1 : ℕ) : ℂ) + 1 := by
      have : n = (n - 1) + 1 := by omega
      exact_mod_cast this
    rw [hsub, Complex.Gamma_nat_eq_factorial]
  have hpi : ‖(Real.pi : ℂ) ^ (-s / 2)‖ = (Real.pi ^ n)⁻¹ := by
    rw [hneg_s2, Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos]
    simp [Real.rpow_neg Real.pi_pos.le, Real.rpow_natCast]
  have htsum_ge : (1 : ℝ) ≤ ‖∑' k : ℕ, 1 / (k : ℂ) ^ s‖ := by
    have hterm : ∀ k : ℕ, 1 / (k : ℂ) ^ s = ((1 / (k : ℝ) ^ (2 * n) : ℝ) : ℂ) := by
      intro k
      simp only [s, Complex.cpow_natCast, Complex.ofReal_div, Complex.ofReal_one,
        Complex.ofReal_pow, Complex.ofReal_natCast]
    simp_rw [hterm]
    rw [← Complex.ofReal_tsum, Complex.norm_real, Real.norm_eq_abs]
    have hsum : Summable (fun k : ℕ => 1 / (k : ℝ) ^ (2 * n)) := by
      have hp : 1 < 2 * n := by omega
      exact (Real.summable_nat_pow_inv.mpr hp).congr (fun k => by simp [one_div])
    have h1_le : (1 : ℝ) ≤ ∑' k : ℕ, 1 / (k : ℝ) ^ (2 * n) := by
      have := Summable.le_tsum hsum 1 (fun k _ => by positivity)
      simpa using this
    exact le_trans h1_le (le_abs_self _)
  have hfac_ge : (1 : ℝ) ≤ ‖s * (1 - s)‖ := by
    have hnorm_s : ‖s‖ = (2 * n : ℝ) := by simp [s]
    have hnorm_1s : ‖1 - s‖ = (2 * n - 1 : ℝ) := by
      have : (1 - s) = -(((2 * n - 1 : ℕ) : ℝ) : ℂ) := by
        simp only [s, Complex.ofReal_natCast]
        have hcast : ((2 * n - 1 : ℕ) : ℂ) = (2 * n : ℂ) - 1 := by
          rw [Nat.cast_sub (by omega)]; push_cast; ring
        rw [hcast]; push_cast; ring
      rw [this, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [norm_mul, hnorm_s, hnorm_1s]
    have hn_r : (2 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith
  rw [norm_mul (s * (1 - s)), norm_mul ((Real.pi : ℂ) ^ (-s / 2) * Complex.Gamma (s / 2)),
    norm_mul ((Real.pi : ℂ) ^ (-s / 2)), hgam, hpi, Complex.norm_natCast, ← mul_assoc]
  rw [div_eq_mul_inv, mul_comm ((n - 1).factorial : ℝ)]
  have h1 : (Real.pi ^ n)⁻¹ * ((n - 1).factorial : ℝ) ≤
      ‖s * (1 - s)‖ * ((Real.pi ^ n)⁻¹ * ((n - 1).factorial : ℝ)) :=
    le_mul_of_one_le_left (by positivity) hfac_ge
  have h2 : ‖s * (1 - s)‖ * ((Real.pi ^ n)⁻¹ * ((n - 1).factorial : ℝ)) ≤
      ‖s * (1 - s)‖ * ((Real.pi ^ n)⁻¹ * ((n - 1).factorial : ℝ)) * ‖∑' k : ℕ, 1 / (k : ℂ) ^ s‖ :=
    le_mul_of_one_le_right (by positivity) htsum_ge
  linarith [h1, h2]

/-! ### Part 3: Upper growth bound on `completedRiemannZeta₀` and `ξ` -/

private lemma factorial_le_pow (n : ℕ) : (n.factorial : ℝ) ≤ (n : ℝ) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]
    have h1 : (n : ℝ) ^ n ≤ ((n + 1 : ℕ) : ℝ) ^ n := by
      gcongr; exact_mod_cast Nat.le_succ n
    calc ((n + 1 : ℕ) : ℝ) * (n.factorial : ℝ)
        ≤ ((n + 1 : ℕ) : ℝ) * (n : ℝ) ^ n := by gcongr
      _ ≤ ((n + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) ^ n := by gcongr
      _ = ((n + 1 : ℕ) : ℝ) ^ n * ((n + 1 : ℕ) : ℝ) := mul_comm _ _

private lemma exp_decay_pow_bound {p u : ℝ} (hp : 0 < p) (hu : 0 ≤ u) (M : ℕ) :
    u ^ M * Real.exp (-p * u) ≤ ((2 * (M : ℝ) / p) ^ M) * Real.exp (-(p / 2) * u) := by
  have h1 : (p / 2 * u) ^ M / (M.factorial : ℝ) ≤ Real.exp (p / 2 * u) :=
    Real.pow_div_factorial_le_exp (p / 2 * u) (by positivity) M
  have hfac : (M.factorial : ℝ) ≤ (M : ℝ) ^ M := factorial_le_pow M
  have h2 : u ^ M * Real.exp (-(p / 2) * u) ≤ (2 * (M : ℝ) / p) ^ M := by
    have hexp_pos : 0 < Real.exp (p / 2 * u) := Real.exp_pos _
    have hfac_pos : (0 : ℝ) < M.factorial := Nat.cast_pos.mpr (Nat.factorial_pos M)
    have hmul : (p / 2 * u) ^ M ≤ (M.factorial : ℝ) * Real.exp (p / 2 * u) :=
      ((div_le_iff₀ hfac_pos).mp h1).trans_eq (mul_comm _ _)
    rw [mul_pow] at hmul
    have hp2_pos : 0 < (p / 2) ^ M := by positivity
    have hdiv : u ^ M * Real.exp (-(p / 2) * u) ≤ (M.factorial : ℝ) / (p / 2) ^ M := by
      rw [show -(p / 2) * u = -(p / 2 * u) by ring, Real.exp_neg, le_div_iff₀ hp2_pos,
        show u ^ M * (Real.exp (p / 2 * u))⁻¹ * (p / 2) ^ M =
          ((p / 2) ^ M * u ^ M) * (Real.exp (p / 2 * u))⁻¹ by ring,
        mul_inv_le_iff₀ hexp_pos]
      exact hmul
    calc u ^ M * Real.exp (-(p / 2) * u)
        ≤ (M.factorial : ℝ) / (p / 2) ^ M := hdiv
      _ ≤ (M : ℝ) ^ M / (p / 2) ^ M := by gcongr
      _ = (2 * (M : ℝ) / p) ^ M := by
          rw [← div_pow]; congr 1; field_simp [hp.ne']
  have hexp_split : Real.exp (-p * u) = Real.exp (-(p / 2) * u) * Real.exp (-(p / 2) * u) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hexp_split, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le

private lemma f_modif_exp_bound :
    ∃ (C p : ℝ), 0 < C ∧ 0 < p ∧
      ∀ x : ℝ, 1 < x → ‖(HurwitzZeta.hurwitzEvenFEPair 0).f_modif x‖ ≤ C * Real.exp (-p * x) := by
  obtain ⟨p, hp, hO⟩ := HurwitzZeta.isBigO_atTop_evenKernel_sub 0
  rw [Asymptotics.isBigO_iff] at hO
  obtain ⟨C₁, hC₁⟩ := hO
  rw [Filter.eventually_atTop] at hC₁
  obtain ⟨T₀, hT₀⟩ := hC₁
  set T := max T₀ 2
  have hT_ge1 : 1 ≤ T := le_trans (by norm_num) (le_max_right T₀ 2)
  have hT_geT0 : T₀ ≤ T := le_max_left T₀ 2
  -- Continuous bound on compact [1, T]
  have hcont : ContinuousOn (fun x : ℝ => ‖HurwitzZeta.evenKernel 0 x - 1‖ * Real.exp (p * x))
      (Set.Icc 1 T) := by
    refine ContinuousOn.mul ?_ (by fun_prop)
    refine ContinuousOn.norm ?_
    have hsub : Set.Icc (1 : ℝ) T ⊆ Set.Ioi 0 := fun x hx => lt_of_lt_of_le zero_lt_one hx.1
    exact ((HurwitzZeta.continuousOn_evenKernel 0).mono hsub).sub continuousOn_const
  obtain ⟨C₂, hC₂⟩ := (isCompact_Icc.image_of_continuousOn hcont).isBounded.subset_closedBall 0
  set C := max (max C₁ C₂) 1
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨C, p, hC_pos, hp, fun x hx => ?_⟩
  have hfm : (HurwitzZeta.hurwitzEvenFEPair 0).f_modif x =
      ((HurwitzZeta.evenKernel 0 x - 1 : ℝ) : ℂ) := by
    simp only [WeakFEPair.f_modif, Pi.add_apply, indicator_of_mem (mem_Ioi.mpr hx),
      indicator_of_notMem (notMem_Ioo_of_ge hx.le), add_zero, HurwitzZeta.hurwitzEvenFEPair,
      Function.comp_apply, ↓reduceIte, Complex.ofReal_sub, Complex.ofReal_one]
  rw [hfm, Complex.norm_real]
  by_cases hxT : T ≤ x
  · have h1 := hT₀ x (le_trans hT_geT0 hxT)
    simp only [↓reduceIte, Real.norm_of_nonneg (Real.exp_pos _).le] at h1
    have hC1 : C₁ ≤ C := le_trans (le_max_left _ _) (le_max_left _ _)
    exact le_trans h1 (mul_le_mul_of_nonneg_right hC1 (Real.exp_pos _).le)
  · push Not at hxT
    have hxmem : x ∈ Set.Icc (1 : ℝ) T := ⟨hx.le, hxT.le⟩
    have hmem_img : ‖HurwitzZeta.evenKernel 0 x - 1‖ * Real.exp (p * x) ∈ Metric.closedBall 0 C₂ :=
      hC₂ ⟨x, hxmem, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_of_nonneg (by positivity)] at hmem_img
    have hC2 : C₂ ≤ C := le_trans (le_max_right _ _) (le_max_left _ _)
    have hle : ‖HurwitzZeta.evenKernel 0 x - 1‖ * Real.exp (p * x) ≤ C := le_trans hmem_img hC2
    rw [show -p * x = -(p * x) by ring, Real.exp_neg]
    exact (le_mul_inv_iff₀ (Real.exp_pos _)).mpr hle

private lemma xi_upper_bound :
    ∃ A : ℝ, 0 < A ∧ ∀ s : ℂ, ‖xi s‖ ≤ Real.exp (A * (‖s‖ + 4) * Real.sqrt (‖s‖ + 4)) := by
  obtain ⟨C, p, hC, hp, hfm_bd⟩ := f_modif_exp_bound
  set P := HurwitzZeta.hurwitzEvenFEPair 0
  have hint_exp : IntegrableOn (fun x : ℝ => Real.exp (-(p / 2) * x)) (Set.Ioi 1) :=
    integrableOn_exp_mul_Ioi (by linarith : -(p / 2) < 0) 1
  have hI_nonneg : 0 ≤ ∫ x in Set.Ioi (1 : ℝ), Real.exp (-(p / 2) * x) :=
    setIntegral_nonneg measurableSet_Ioi (fun _ _ => (Real.exp_pos _).le)
  set I₀ := ∫ x in Set.Ioi (1 : ℝ), Real.exp (-(p / 2) * x)
  have hcomp_bd : ∀ s : ℂ,
      let M : ℕ := ⌈‖s / 2‖⌉₊ + 2
      ‖completedRiemannZeta₀ s‖ ≤ C * (I₀ + 1) * (2 * (M : ℝ) / p) ^ M := by
    intro s M
    have hdef : completedRiemannZeta₀ s = mellin P.f_modif (s / 2) / 2 := rfl
    rw [hdef, norm_div, Complex.norm_ofNat]
    have hmell_conv : MellinConvergent P.f_modif (s / 2) :=
      P.isStrongFEPair_toStrongFEPair.hasMellin (s / 2) |>.1
    -- Bound ‖mellin P.f_modif w‖ ≤ 2 * C * (I₀ + 1) * (2 * M / p)^M
    set w := s / 2
    have hM_re1 : w.re - 1 ≤ (M : ℝ) := by
      have h1 : w.re ≤ ‖w‖ := Complex.re_le_norm w
      have h2 : ‖w‖ ≤ (⌈‖w‖⌉₊ : ℝ) := Nat.le_ceil ‖w‖
      have h3 : (M : ℝ) = (⌈‖w‖⌉₊ : ℝ) + 2 := by dsimp only [M, w]; push_cast; rfl
      linarith
    have hM_re2 : 3 / 2 - w.re ≤ (M : ℝ) := by
      have h1 : -w.re ≤ ‖w‖ := by
        have := Complex.abs_re_le_norm w; linarith [neg_le_abs w.re]
      have h2 : ‖w‖ ≤ (⌈‖w‖⌉₊ : ℝ) := Nat.le_ceil ‖w‖
      have h3 : (M : ℝ) = (⌈‖w‖⌉₊ : ℝ) + 2 := by dsimp only [M, w]; push_cast; rfl
      linarith
    -- Split integral over Ioi 0 into Ioo 0 1 and Ioi 1 (since {1} has measure 0)
    have hsub_ioi : Set.Ioi (1 : ℝ) ⊆ Set.Ioi (0 : ℝ) := Set.Ioi_subset_Ioi zero_le_one
    have hsub_ioo : Set.Ioo (0 : ℝ) 1 ⊆ Set.Ioi (0 : ℝ) := Set.Ioo_subset_Ioi_self
    have hsplit : mellin P.f_modif w =
        (∫ x in Set.Ioo (0 : ℝ) 1, (x : ℂ) ^ (w - 1) • P.f_modif x) +
        (∫ x in Set.Ioi (1 : ℝ), (x : ℂ) ^ (w - 1) • P.f_modif x) := by
      unfold mellin
      have hdisj : Disjoint (Set.Ioo (0 : ℝ) 1) (Set.Ioi (1 : ℝ)) :=
        Set.disjoint_left.mpr (fun x hx1 hx2 => not_lt.mpr hx1.2.le hx2)
      have hunion : ((Set.Ioo (0 : ℝ) 1 ∪ Set.Ioi (1 : ℝ) : Set ℝ)) =ᵐ[volume] Set.Ioi (0 : ℝ) := by
        have hdiff : Set.Ioi (0 : ℝ) \ (Set.Ioo (0 : ℝ) 1 ∪ Set.Ioi (1 : ℝ)) = {1} := by
          ext x; simp only [Set.mem_sdiff, Set.mem_Ioi, Set.mem_union, Set.mem_Ioo,
            Set.mem_singleton_iff]
          constructor
          · rintro ⟨hx0, hnot⟩
            push Not at hnot
            rcases lt_trichotomy x 1 with h | rfl | h
            · exact absurd h (hnot.1 hx0 |> not_lt.mpr)
            · rfl
            · exact absurd h (not_lt.mpr hnot.2)
          · rintro rfl; simp
        have hsub : Set.Ioo (0 : ℝ) 1 ∪ Set.Ioi (1 : ℝ) ⊆ Set.Ioi (0 : ℝ) :=
          Set.union_subset hsub_ioo hsub_ioi
        rw [MeasureTheory.ae_eq_set]
        exact ⟨by rw [Set.sdiff_eq_empty.mpr hsub, measure_empty], by rw [hdiff, measure_singleton]⟩
      rw [← setIntegral_congr_set hunion]
      exact setIntegral_union hdisj measurableSet_Ioi
        (hmell_conv.mono_set hsub_ioo)
        (hmell_conv.mono_set hsub_ioi)
    have hbd1 : ‖∫ x in Set.Ioi (1 : ℝ), (x : ℂ) ^ (w - 1) • P.f_modif x‖ ≤
        C * (2 * (M : ℝ) / p) ^ M * I₀ := by
      calc ‖∫ x in Set.Ioi (1 : ℝ), (x : ℂ) ^ (w - 1) • P.f_modif x‖
          ≤ ∫ x in Set.Ioi (1 : ℝ), ‖(x : ℂ) ^ (w - 1) • P.f_modif x‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ x in Set.Ioi (1 : ℝ), (C * (2 * (M : ℝ) / p) ^ M) * Real.exp (-(p / 2) * x) := by
            refine setIntegral_mono_on (hmell_conv.mono_set hsub_ioi).norm
              (hint_exp.const_mul _) measurableSet_Ioi (fun x hx => ?_)
            have hx0 : 0 < x := lt_trans zero_lt_one hx
            rw [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos hx0]
            have hre_sub : (w - 1).re = w.re - 1 := by simp
            rw [hre_sub]
            have hrpow : x ^ (w.re - 1) ≤ x ^ M := by
              rw [← Real.rpow_natCast x M]
              exact Real.rpow_le_rpow_of_exponent_le hx.le hM_re1
            calc x ^ (w.re - 1) * ‖P.f_modif x‖
                ≤ x ^ M * (C * Real.exp (-p * x)) :=
                  mul_le_mul hrpow (hfm_bd x hx) (norm_nonneg _) (by positivity)
              _ = C * (x ^ M * Real.exp (-p * x)) := by ring
              _ ≤ C * ((2 * (M : ℝ) / p) ^ M * Real.exp (-(p / 2) * x)) :=
                  mul_le_mul_of_nonneg_left (exp_decay_pow_bound hp hx0.le M) hC.le
              _ = (C * (2 * (M : ℝ) / p) ^ M) * Real.exp (-(p / 2) * x) := by ring
        _ = C * (2 * (M : ℝ) / p) ^ M * I₀ := by rw [integral_const_mul]
    have hbd2 : ‖∫ x in Set.Ioo (0 : ℝ) 1, (x : ℂ) ^ (w - 1) • P.f_modif x‖ ≤
        C * (2 * (M : ℝ) / p) ^ M := by
      have hint_const : IntegrableOn (fun _ : ℝ => C * (2 * (M : ℝ) / p) ^ M) (Set.Ioo (0 : ℝ) 1) :=
        integrableOn_const (by simp)
      calc ‖∫ x in Set.Ioo (0 : ℝ) 1, (x : ℂ) ^ (w - 1) • P.f_modif x‖
          ≤ ∫ x in Set.Ioo (0 : ℝ) 1, ‖(x : ℂ) ^ (w - 1) • P.f_modif x‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ _x in Set.Ioo (0 : ℝ) 1, C * (2 * (M : ℝ) / p) ^ M := by
            refine setIntegral_mono_on (hmell_conv.mono_set (fun x hx => hx.1)).norm
              hint_const measurableSet_Ioo (fun x hx => ?_)
            have hx0 : 0 < x := hx.1
            have hx1 : x < 1 := hx.2
            have hu1 : 1 < 1 / x := (one_lt_div hx0).mpr hx1
            have hu0 : 0 < 1 / x := div_pos one_pos hx0
            have hfe : P.f_modif x = (((1 / x) ^ (1 / 2 : ℝ) : ℝ) : ℂ) * P.f_modif (1 / x) := by
              have h1 := P.hf_modif_FE (1 / x) hu0
              rw [one_div_one_div] at h1
              have hgm : P.g_modif (1 / x) = P.f_modif (1 / x) := by
                have hsym : P.symm = P := HurwitzZeta.hurwitzEvenFEPair_zero_symm
                have : P.g_modif = P.symm.f_modif := rfl
                rw [this, hsym]
              rw [hgm] at h1
              simpa [P, HurwitzZeta.hurwitzEvenFEPair] using h1
            rw [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos hx0, hfe, norm_mul,
              Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hu0.le _)]
            have hre_sub : (w - 1).re = w.re - 1 := by simp
            rw [hre_sub]
            have hpow_eq : x ^ (w.re - 1) * (1 / x) ^ (1 / 2 : ℝ) = (1 / x) ^ (3 / 2 - w.re) := by
              rw [show x ^ (w.re - 1) = (1 / x) ^ (1 - w.re) by
                rw [one_div, Real.inv_rpow hx0.le, ← Real.rpow_neg hx0.le]; congr 1; ring]
              rw [← Real.rpow_add hu0]; congr 1; ring
            rw [← mul_assoc, hpow_eq]
            have hrpow : (1 / x) ^ (3 / 2 - w.re) ≤ (1 / x) ^ M := by
              rw [← Real.rpow_natCast (1 / x) M]
              exact Real.rpow_le_rpow_of_exponent_le hu1.le hM_re2
            have hdec := exp_decay_pow_bound hp hu0.le M
            have hexp_le1 : Real.exp (-(p / 2) * (1 / x)) ≤ 1 :=
              Real.exp_le_one_iff.mpr (by nlinarith [hu0, hp])
            calc (1 / x) ^ (3 / 2 - w.re) * ‖P.f_modif (1 / x)‖
                ≤ (1 / x) ^ M * (C * Real.exp (-p * (1 / x))) :=
                  mul_le_mul hrpow (hfm_bd (1 / x) hu1) (norm_nonneg _) (by positivity)
              _ = C * ((1 / x) ^ M * Real.exp (-p * (1 / x))) := by ring
              _ ≤ C * ((2 * (M : ℝ) / p) ^ M * Real.exp (-(p / 2) * (1 / x))) :=
                  mul_le_mul_of_nonneg_left hdec hC.le
              _ ≤ C * ((2 * (M : ℝ) / p) ^ M * 1) := by
                  gcongr
              _ = C * (2 * (M : ℝ) / p) ^ M := by ring
        _ = C * (2 * (M : ℝ) / p) ^ M := by
            rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo]
            norm_num
    have hsum_bd : ‖mellin P.f_modif w‖ ≤ C * (I₀ + 1) * (2 * (M : ℝ) / p) ^ M := by
      rw [hsplit]
      have htri := norm_add_le
        (∫ x in Set.Ioo (0 : ℝ) 1, (x : ℂ) ^ (w - 1) • P.f_modif x)
        (∫ x in Set.Ioi (1 : ℝ), (x : ℂ) ^ (w - 1) • P.f_modif x)
      linarith
    have hhalf : ‖mellin P.f_modif w‖ / 2 ≤ ‖mellin P.f_modif w‖ := by
      linarith [norm_nonneg (mellin P.f_modif w)]
    exact le_trans hhalf hsum_bd
  -- Now turn the polynomial-factorial bound into exp(A * (‖s‖ + 4) * sqrt(‖s‖ + 4))
  set K₀ := max (C * (I₀ + 1)) 1
  set B₀ := max (2 / p) 1
  set A := Real.log K₀ + 2 * Real.log B₀ + 4 + 2
  have hA_pos : 0 < A := by
    have h1 : 0 ≤ Real.log K₀ := Real.log_nonneg (le_max_right _ _)
    have h2 : 0 ≤ Real.log B₀ := Real.log_nonneg (le_max_right _ _)
    linarith
  refine ⟨A, hA_pos, fun s => ?_⟩
  set M : ℕ := ⌈‖s / 2‖⌉₊ + 2
  have hM_ge2 : 2 ≤ M := Nat.le_add_left 2 _
  have hM_pos : (0 : ℝ) < M := by positivity
  have hM_le : (M : ℝ) ≤ ‖s‖ + 4 := by
    have h1 : (⌈‖s / 2‖⌉₊ : ℝ) < ‖s / 2‖ + 1 := Nat.ceil_lt_add_one (norm_nonneg _)
    have h2 : ‖s / 2‖ = ‖s‖ / 2 := by rw [norm_div, Complex.norm_ofNat]
    have h3 : (M : ℝ) = (⌈‖s / 2‖⌉₊ : ℝ) + 2 := by simp [M]
    linarith [norm_nonneg s]
  have hlog_sqrt : ∀ x : ℝ, 0 < x → Real.log x ≤ 2 * Real.sqrt x := by
    intro x hx
    have hsq : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx.le
    have hspos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
    calc Real.log x = Real.log (Real.sqrt x ^ 2) := by rw [hsq]
      _ = 2 * Real.log (Real.sqrt x) := by rw [Real.log_pow]; ring
      _ ≤ 2 * (Real.sqrt x - 1) := by linarith [Real.log_le_sub_one_of_pos hspos]
      _ ≤ 2 * Real.sqrt x := by linarith
  have hs4_ge4 : 4 ≤ ‖s‖ + 4 := by linarith [norm_nonneg s]
  have hsqrt_ge2 : 2 ≤ Real.sqrt (‖s‖ + 4) := by
    rw [show (2 : ℝ) = Real.sqrt 4 by norm_num]
    exact Real.sqrt_le_sqrt hs4_ge4
  have hxi_le : ‖xi s‖ ≤ (‖s‖ + 2) ^ 2 * ‖completedRiemannZeta₀ s‖ + 1 := by
    unfold xi
    calc ‖s * (1 - s) * completedRiemannZeta₀ s - 1‖
        ≤ ‖s * (1 - s) * completedRiemannZeta₀ s‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = ‖s‖ * ‖1 - s‖ * ‖completedRiemannZeta₀ s‖ + 1 := by simp
      _ ≤ (‖s‖ + 2) ^ 2 * ‖completedRiemannZeta₀ s‖ + 1 := by
          have h1s : ‖1 - s‖ ≤ 1 + ‖s‖ := by
            calc ‖1 - s‖ ≤ ‖(1 : ℂ)‖ + ‖s‖ := norm_sub_le _ _
              _ = 1 + ‖s‖ := by simp
          have hprod : ‖s‖ * ‖1 - s‖ ≤ (‖s‖ + 2) ^ 2 := by
            nlinarith [norm_nonneg s, norm_nonneg (1 - s)]
          gcongr
  have hbase_le : 2 * (M : ℝ) / p ≤ B₀ * (‖s‖ + 4) := by
    have h1 : 2 / p ≤ B₀ := le_max_left _ _
    have : 2 * (M : ℝ) / p = (2 / p) * (M : ℝ) := by ring
    rw [this]
    exact mul_le_mul h1 hM_le hM_pos.le (by positivity)
  have hpow_le : (2 * (M : ℝ) / p) ^ M ≤ Real.exp ((Real.log B₀ + 2 * Real.sqrt (‖s‖ + 4)) * (‖s‖ + 4)) := by
    have hB0_pos : 0 < B₀ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hprod_pos : 0 < B₀ * (‖s‖ + 4) := by positivity
    calc (2 * (M : ℝ) / p) ^ M
        ≤ (B₀ * (‖s‖ + 4)) ^ M := pow_le_pow_left₀ (by positivity) hbase_le M
      _ = Real.exp ((M : ℝ) * Real.log (B₀ * (‖s‖ + 4))) := by
          rw [mul_comm (M : ℝ), Real.exp_mul, Real.exp_log hprod_pos, Real.rpow_natCast]
      _ ≤ Real.exp ((Real.log B₀ + 2 * Real.sqrt (‖s‖ + 4)) * (‖s‖ + 4)) := by
          apply Real.exp_le_exp.mpr
          rw [Real.log_mul hB0_pos.ne' (by linarith)]
          have hlog1 : Real.log (‖s‖ + 4) ≤ 2 * Real.sqrt (‖s‖ + 4) := hlog_sqrt _ (by linarith)
          have hlogB0_nn : 0 ≤ Real.log B₀ := Real.log_nonneg (le_max_right _ _)
          have hsum_nn : 0 ≤ Real.log B₀ + 2 * Real.sqrt (‖s‖ + 4) := by positivity
          calc (M : ℝ) * (Real.log B₀ + Real.log (‖s‖ + 4))
              ≤ (M : ℝ) * (Real.log B₀ + 2 * Real.sqrt (‖s‖ + 4)) := by gcongr
            _ ≤ (‖s‖ + 4) * (Real.log B₀ + 2 * Real.sqrt (‖s‖ + 4)) := by gcongr
            _ = (Real.log B₀ + 2 * Real.sqrt (‖s‖ + 4)) * (‖s‖ + 4) := mul_comm _ _
  have hK0_ge1 : 1 ≤ K₀ := le_max_right _ _
  have hcomp_exp : ‖completedRiemannZeta₀ s‖ ≤
      Real.exp (Real.log K₀ + (Real.log B₀ + 2 * Real.sqrt (‖s‖ + 4)) * (‖s‖ + 4)) := by
    calc ‖completedRiemannZeta₀ s‖
        ≤ C * (I₀ + 1) * (2 * (M : ℝ) / p) ^ M := hcomp_bd s
      _ ≤ K₀ * Real.exp ((Real.log B₀ + 2 * Real.sqrt (‖s‖ + 4)) * (‖s‖ + 4)) :=
          mul_le_mul (le_max_left _ _) hpow_le (by positivity) (by positivity)
      _ = Real.exp (Real.log K₀ + (Real.log B₀ + 2 * Real.sqrt (‖s‖ + 4)) * (‖s‖ + 4)) := by
          rw [Real.exp_add, Real.exp_log (by linarith)]
  have hpoly_exp : (‖s‖ + 2) ^ 2 + 1 ≤ Real.exp (2 * (‖s‖ + 4)) := by
    have h1 : (‖s‖ + 4) ^ 2 / 2 ≤ Real.exp (‖s‖ + 4) := by
      have := Real.pow_div_factorial_le_exp (‖s‖ + 4) (by linarith) 2
      simpa [Nat.factorial] using this
    have hexp2 : Real.exp (2 * (‖s‖ + 4)) = Real.exp (‖s‖ + 4) * Real.exp (‖s‖ + 4) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp2]
    have h2 : 1 ≤ Real.exp (‖s‖ + 4) := Real.one_le_exp (by linarith)
    nlinarith [norm_nonneg s]
  calc ‖xi s‖
      ≤ (‖s‖ + 2) ^ 2 * ‖completedRiemannZeta₀ s‖ + 1 := hxi_le
    _ ≤ ((‖s‖ + 2) ^ 2 + 1) *
          Real.exp (Real.log K₀ + (Real.log B₀ + 2 * Real.sqrt (‖s‖ + 4)) * (‖s‖ + 4)) := by
        have hexp_ge1 : 1 ≤ Real.exp (Real.log K₀ + (Real.log B₀ + 2 * Real.sqrt (‖s‖ + 4)) * (‖s‖ + 4)) := by
          apply Real.one_le_exp
          have h1 : 0 ≤ Real.log K₀ := Real.log_nonneg hK0_ge1
          have h2 : 0 ≤ Real.log B₀ := Real.log_nonneg (le_max_right _ _)
          nlinarith [Real.sqrt_nonneg (‖s‖ + 4)]
        nlinarith [hcomp_exp, norm_nonneg s]
    _ ≤ Real.exp (2 * (‖s‖ + 4)) *
          Real.exp (Real.log K₀ + (Real.log B₀ + 2 * Real.sqrt (‖s‖ + 4)) * (‖s‖ + 4)) := by
        gcongr
    _ = Real.exp (2 * (‖s‖ + 4) + Real.log K₀ + (Real.log B₀ + 2 * Real.sqrt (‖s‖ + 4)) * (‖s‖ + 4)) := by
        rw [← Real.exp_add]; ring_nf
    _ ≤ Real.exp (A * (‖s‖ + 4) * Real.sqrt (‖s‖ + 4)) := by
        apply Real.exp_le_exp.mpr
        have h1 : 0 ≤ Real.log K₀ := Real.log_nonneg hK0_ge1
        have h2 : 0 ≤ Real.log B₀ := Real.log_nonneg (le_max_right _ _)
        set u := ‖s‖ + 4
        set v := Real.sqrt u
        have hv2 : 2 ≤ v := hsqrt_ge2
        have hu4 : 4 ≤ u := hs4_ge4
        have huv : 1 ≤ u * v := by
          calc (1 : ℝ) ≤ 4 * 2 := by norm_num
            _ ≤ u * v := mul_le_mul hu4 hv2 (by norm_num) (by linarith only [hu4])
        have h1' : Real.log K₀ ≤ Real.log K₀ * u * v := by
          calc Real.log K₀ = Real.log K₀ * 1 := (mul_one _).symm
            _ ≤ Real.log K₀ * (u * v) := mul_le_mul_of_nonneg_left huv h1
            _ = Real.log K₀ * u * v := (mul_assoc _ _ _).symm
        have h2' : Real.log B₀ * u ≤ 2 * Real.log B₀ * u * v := by
          have hv1 : 1 ≤ 2 * v := by linarith only [hv2]
          calc Real.log B₀ * u = (Real.log B₀ * u) * 1 := (mul_one _).symm
            _ ≤ (Real.log B₀ * u) * (2 * v) :=
                mul_le_mul_of_nonneg_left hv1 (mul_nonneg h2 (by linarith only [hu4]))
            _ = 2 * Real.log B₀ * u * v := by ring
        have h3' : 2 * u ≤ 4 * u * v := by
          calc 2 * u = 2 * u * 1 := (mul_one _).symm
            _ ≤ 2 * u * (2 * v) := mul_le_mul_of_nonneg_left (by linarith only [hv2]) (by linarith only [hu4])
            _ = 4 * u * v := by ring
        have h4' : (Real.log B₀ + 2 * v) * u = Real.log B₀ * u + 2 * u * v := by ring
        have h5' : A * u * v = Real.log K₀ * u * v + 2 * Real.log B₀ * u * v + 4 * u * v + 2 * u * v := by
          dsimp only [A]; ring
        linarith only [h1', h2', h3', h4', h5']

/-! ### Part 4: Factoring out finitely many zeros of an entire function -/

private lemma factor_zero_at (f : ℂ → ℂ) (hf : Differentiable ℂ f) (h0 : ∃ w, f w ≠ 0) (a : ℂ) :
    ∃ (m : ℕ) (g : ℂ → ℂ), Differentiable ℂ g ∧ g a ≠ 0 ∧
      ∀ z, f z = (z - a) ^ m * g z := by
  have han : AnalyticOnNhd ℂ f Set.univ := fun z _ => hf.analyticAt z
  obtain ⟨w, hw⟩ := h0
  have hord_ne : analyticOrderAt f a ≠ ⊤ := by
    have hw_ord : analyticOrderAt f w ≠ ⊤ := by
      have : analyticOrderAt f w = 0 := (hf.analyticAt w).analyticOrderAt_eq_zero.mpr hw
      rw [this]; exact ENat.natCast_ne_top 0
    exact han.analyticOrderAt_ne_top_of_isPreconnected isPreconnected_univ (mem_univ w) (mem_univ a) hw_ord
  suffices ∀ (m : ℕ) (f : ℂ → ℂ), Differentiable ℂ f → analyticOrderAt f a = m →
      ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ g a ≠ 0 ∧ ∀ z, f z = (z - a) ^ m * g z by
    obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hord_ne
    obtain ⟨g, hg, hga, heq⟩ := this m f hf hm.symm
    exact ⟨m, g, hg, hga, heq⟩
  intro m
  induction m with
  | zero =>
    intro f hf hord
    refine ⟨f, hf, ?_, fun z => by simp⟩
    exact (hf.analyticAt a).analyticOrderAt_eq_zero.mp (by simpa using hord)
  | succ m ih =>
    intro f hf hord
    have hfa : f a = 0 := by
      by_contra hne
      have h0' : analyticOrderAt f a = 0 := (hf.analyticAt a).analyticOrderAt_eq_zero.mpr hne
      rw [h0'] at hord
      exact Nat.succ_ne_zero m (ENat.natCast_inj.mp hord.symm)
    let f₁ := dslope f a
    have hf₁ : Differentiable ℂ f₁ := by
      rw [← differentiableOn_univ]
      exact (Complex.differentiableOn_dslope Filter.univ_mem).mpr hf.differentiableOn
    have hmul : ∀ z, f z = (z - a) * f₁ z := by
      intro z
      have := sub_smul_dslope f a z
      rw [hfa, sub_zero, smul_eq_mul] at this
      exact this.symm
    have hord₁ : analyticOrderAt f₁ a = m := by
      have hfeq : f = (id - fun _ => a) * f₁ := by
        ext z; exact hmul z
      have hmul_ord := analyticOrderAt_mul
        ((differentiable_id.sub (differentiable_const a)).analyticAt a) (hf₁.analyticAt a)
      rw [← hfeq, hord] at hmul_ord
      have hlin : analyticOrderAt (id - fun _ : ℂ => a) a = 1 := by
        simp [Pi.sub_def]
      rw [hlin] at hmul_ord
      cases hk : analyticOrderAt f₁ a with
      | top => rw [hk] at hmul_ord; simp at hmul_ord
      | coe k =>
        rw [hk] at hmul_ord
        have hcast : ((m + 1 : ℕ) : ℕ∞) = ((1 + k : ℕ) : ℕ∞) := by simpa using hmul_ord
        have hnat : m + 1 = 1 + k := ENat.natCast_inj.mp hcast
        exact congrArg Nat.cast (by omega)
    obtain ⟨g, hg, hga, heq₁⟩ := ih f₁ hf₁ hord₁
    refine ⟨g, hg, hga, fun z => ?_⟩
    rw [hmul z, heq₁ z, pow_succ', mul_assoc]

private lemma factor_zeros (F : Finset ℂ) :
    ∀ (f : ℂ → ℂ), Differentiable ℂ f → (∃ w, f w ≠ 0) →
      (∀ z, f z = 0 → z ∈ F) →
      ∃ (P : Polynomial ℂ) (G : ℂ → ℂ), P.Monic ∧ Differentiable ℂ G ∧
        (∀ z, G z ≠ 0) ∧ (∀ z, f z = P.eval z * G z) := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    intro f hf _ hF
    refine ⟨1, f, Polynomial.monic_one, hf, fun z hz => ?_, fun z => by simp⟩
    exact absurd (hF z hz) (Finset.notMem_empty z)
  | @insert a F' ha ih =>
    intro f hf h0 hF
    obtain ⟨m, g, hg, hga, heq⟩ := factor_zero_at f hf h0 a
    have hg0 : ∃ w, g w ≠ 0 := ⟨a, hga⟩
    have hgF' : ∀ z, g z = 0 → z ∈ F' := by
      intro z hgz
      have hfz : f z = 0 := by rw [heq z, hgz, mul_zero]
      rcases Finset.mem_insert.mp (hF z hfz) with rfl | hz'
      · exact absurd hgz hga
      · exact hz'
    obtain ⟨Q, G, hQ_monic, hG_diff, hG_ne, hgeq⟩ := ih g hg hg0 hgF'
    refine ⟨(Polynomial.X - Polynomial.C a) ^ m * Q, G,
      (Polynomial.monic_X_sub_C a).pow m |>.mul hQ_monic, hG_diff, hG_ne, fun z => ?_⟩
    rw [heq z, hgeq z]
    simp [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, mul_assoc]

/-! ### Part 5: Entire logarithm and Borel–Carathéodory linear bound -/

private lemma exists_entire_log {G : ℂ → ℂ} (hG : Differentiable ℂ G) (hGne : ∀ z, G z ≠ 0) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ ∀ z, G z = Complex.exp (g z) := by
  have hh : Differentiable ℂ (fun z => deriv G z / G z) :=
    hG.deriv.div hG hGne
  obtain ⟨g₀, hg₀⟩ := hh.isExactOn_univ
  let g : ℂ → ℂ := fun z => g₀ z - g₀ 0 + Complex.log (G 0)
  have hg_deriv : ∀ z, HasDerivAt g (deriv G z / G z) z := by
    intro z
    have h1 := hg₀ z (mem_univ z)
    simpa [g] using (h1.sub_const (g₀ 0)).add_const (Complex.log (G 0))
  have hg_diff : Differentiable ℂ g := fun z => (hg_deriv z).differentiableAt
  have hprod_deriv : ∀ z, HasDerivAt (fun w => G w * Complex.exp (-g w)) 0 z := by
    intro z
    have h1 : HasDerivAt G (deriv G z) z := (hG z).hasDerivAt
    have h2 : HasDerivAt (fun w => Complex.exp (-g w))
        (Complex.exp (-g z) * -(deriv G z / G z)) z :=
      (hg_deriv z).neg.cexp
    have h3 := h1.mul h2
    have hzero : deriv G z * Complex.exp (-g z) + G z * (Complex.exp (-g z) * -(deriv G z / G z)) = 0 := by
      have hGz : G z ≠ 0 := hGne z
      field_simp [hGz]
      ring
    rwa [hzero] at h3
  have hconst : ∀ z, G z * Complex.exp (-g z) = G 0 * Complex.exp (-g 0) :=
    fun z => is_const_of_deriv_eq_zero (fun w => (hprod_deriv w).differentiableAt)
      (fun w => (hprod_deriv w).deriv) z 0
  refine ⟨g, hg_diff, fun z => ?_⟩
  have h0 : G 0 * Complex.exp (-g 0) = 1 := by
    have hg0_eq : g 0 = Complex.log (G 0) := by simp [g]
    rw [hg0_eq, Complex.exp_neg, Complex.exp_log (hGne 0), mul_inv_cancel₀ (hGne 0)]
  have hz := hconst z
  rw [h0] at hz
  calc G z = (G z * Complex.exp (-g z)) * Complex.exp (g z) := by
        rw [mul_assoc, Complex.exp_neg, inv_mul_cancel₀ (Complex.exp_ne_zero _), mul_one]
    _ = Complex.exp (g z) := by rw [hz, one_mul]

private lemma integral_exp_int_mul_I (m : ℤ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Complex.exp ((m : ℂ) * (θ : ℂ) * Complex.I) =
      if m = 0 then (2 * Real.pi : ℂ) else 0 := by
  split_ifs with hm
  · subst hm
    simp
  · have hne : (m : ℂ) * Complex.I ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr hm) Complex.I_ne_zero
    have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt (fun t : ℝ => Complex.exp ((m : ℂ) * (t : ℂ) * Complex.I) / ((m : ℂ) * Complex.I))
          (Complex.exp ((m : ℂ) * (θ : ℂ) * Complex.I)) θ := by
      intro θ _
      have h1 : HasDerivAt (fun t : ℝ => (m : ℂ) * (t : ℂ) * Complex.I) ((m : ℂ) * Complex.I) θ := by
        have := ((Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul (m : ℂ)).mul_const Complex.I
        simpa [Complex.ofRealCLM_apply] using this
      have h2 := (h1.cexp).div_const ((m : ℂ) * Complex.I)
      simpa [mul_div_cancel_right₀ _ hne] using h2
    have hint : IntervalIntegrable (fun θ : ℝ => Complex.exp ((m : ℂ) * (θ : ℂ) * Complex.I))
        volume 0 (2 * Real.pi) :=
      (Continuous.intervalIntegrable (by fun_prop) _ _)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have h2pi : Complex.exp ((m : ℂ) * ((2 * Real.pi : ℝ) : ℂ) * Complex.I) = 1 := by
      rw [show (m : ℂ) * ((2 * Real.pi : ℝ) : ℂ) * Complex.I = (m : ℂ) * (2 * Real.pi * Complex.I) by
        push_cast; ring]
      exact Complex.exp_int_mul_two_pi_mul_I m
    rw [h2pi]
    simp

private lemma entire_linear_of_re_bound {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    {A R₀ : ℝ} (hA : 0 < A) (hR₀ : 1 ≤ R₀)
    (hbd : ∀ z : ℂ, R₀ ≤ ‖z‖ → (g z).re ≤ A * (‖z‖ + 4) * Real.sqrt (‖z‖ + 4)) :
    ∃ c₀ c₁ : ℂ, ∀ z : ℂ, g z = c₀ + c₁ * z := by
  set p := cauchyPowerSeries g 0 1
  have hp : HasFPowerSeriesOnBall g p 0 ⊤ := hg.hasFPowerSeriesOnBall 0 (R := 1) zero_lt_one
  let c : ℕ → ℂ := fun k => p k (fun _ => 1)
  have hhasSum : ∀ z : ℂ, HasSum (fun k : ℕ => c k * z ^ k) (g z) := by
    intro z
    have h1 := hp.hasSum (y := z) (by simp)
    simp only [zero_add] at h1
    refine h1.congr_fun (fun k => ?_)
    have hsmul : p k (fun _ => z) = (z ^ k) • p k (fun _ => 1) := by
      have h := (p k).map_smul_univ (fun _ : Fin k => z) (fun _ : Fin k => (1 : ℂ))
      simp only [smul_eq_mul, mul_one, Finset.prod_const, Finset.card_fin] at h
      exact h
    rw [hsmul, smul_eq_mul, mul_comm]
  have hsummable_norm : ∀ R : ℝ, 0 ≤ R → Summable (fun k : ℕ => ‖c k‖ * R ^ k) := by
    intro R hR
    let r : NNReal := ⟨R, hR⟩
    have hrad : (r : ENNReal) < p.radius := lt_of_lt_of_le (ENNReal.coe_lt_top) hp.r_le
    have h1 := p.summable_norm_mul_pow hrad
    refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) h1
    have hle : ‖c k‖ ≤ ‖p k‖ := by
      have := (p k).le_opNorm (fun _ : Fin k => (1 : ℂ))
      simp only [c, norm_one, Finset.prod_const_one, mul_one] at this ⊢
      exact this
    exact mul_le_mul_of_nonneg_right hle (pow_nonneg hR k)
  -- Fourier coefficient formulas for Re(g(R e^{iθ}))
  have hint_re_zero : ∀ R : ℝ, 0 < R →
      ∫ θ in (0 : ℝ)..(2 * Real.pi), (g ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))).re =
        2 * Real.pi * (c 0).re := by
    intro R hR
    have hswap : ∫ θ in (0 : ℝ)..(2 * Real.pi), g ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) =
        2 * Real.pi * c 0 := by
      have hF_sum : ∀ θ : ℝ,
          HasSum (fun k : ℕ => c k * ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ k)
            (g ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) :=
        fun θ => hhasSum _
      have hdom : ∀ k : ℕ, ∀ θ : ℝ,
          ‖c k * ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ k‖ ≤ ‖c k‖ * R ^ k := by
        intro k θ
        rw [norm_mul, norm_pow, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR.le,
          Complex.norm_exp_ofReal_mul_I, mul_one]
      have hhas := intervalIntegral.hasSum_integral_of_dominated_convergence
        (fun k _ => ‖c k‖ * R ^ k)
        (fun k => (by fun_prop : Continuous (fun θ : ℝ => c k * ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ k)).aestronglyMeasurable)
        (fun k => Filter.Eventually.of_forall (fun θ _ => hdom k θ))
        (Filter.Eventually.of_forall (fun _ _ => hsummable_norm R hR.le))
        (intervalIntegrable_const (μ := volume) (a := 0) (b := 2 * Real.pi))
        (Filter.Eventually.of_forall (fun θ _ => hF_sum θ))
      rw [← hhas.tsum_eq]
      rw [tsum_eq_single 0]
      · simp
      · intro k hk
        have heq : (fun θ : ℝ => c k * ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ k) =
            (fun θ : ℝ => (c k * (R : ℂ) ^ k) * Complex.exp (((k : ℤ) : ℂ) * (θ : ℂ) * Complex.I)) := by
          ext θ
          rw [mul_pow, ← Complex.exp_nat_mul]
          push_cast; ring
        rw [heq, intervalIntegral.integral_const_mul, integral_exp_int_mul_I (k : ℤ)]
        simp [hk]
    have hre_int : (∫ θ in (0 : ℝ)..(2 * Real.pi), g ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))).re =
        ∫ θ in (0 : ℝ)..(2 * Real.pi), (g ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))).re := by
      have hcont : Continuous (fun θ : ℝ => g ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) :=
        hg.continuous.comp (by fun_prop)
      simpa [Complex.reCLM_apply] using
        (Complex.reCLM.intervalIntegral_comp_comm (hcont.intervalIntegrable 0 (2 * Real.pi))).symm
    rw [← hre_int, hswap]
    simp
  have hint_re_pos : ∀ (R : ℝ) (n : ℕ), 0 < R → 1 ≤ n →
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
          (((g ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))).re : ℝ) : ℂ) *
            Complex.exp ((-(n : ℤ) : ℂ) * (θ : ℂ) * Complex.I) =
        (Real.pi : ℂ) * c n * (R : ℂ) ^ n := by
    intro R n hR hn
    have hg_int : ∫ θ in (0 : ℝ)..(2 * Real.pi),
        g ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
          Complex.exp ((-(n : ℤ) : ℂ) * (θ : ℂ) * Complex.I) =
        2 * Real.pi * c n * (R : ℂ) ^ n := by
      have hF_sum : ∀ θ : ℝ,
          HasSum (fun k : ℕ => c k * ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ k *
              Complex.exp ((-(n : ℤ) : ℂ) * (θ : ℂ) * Complex.I))
            (g ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
              Complex.exp ((-(n : ℤ) : ℂ) * (θ : ℂ) * Complex.I)) :=
        fun θ => (hhasSum _).mul_right _
      have hdom : ∀ k : ℕ, ∀ θ : ℝ,
          ‖c k * ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ k *
              Complex.exp ((-(n : ℤ) : ℂ) * (θ : ℂ) * Complex.I)‖ ≤ ‖c k‖ * R ^ k := by
        intro k θ
        have hexp1 : ‖Complex.exp ((-(n : ℤ) : ℂ) * (θ : ℂ) * Complex.I)‖ = 1 := by
          have : (-(n : ℤ) : ℂ) * (θ : ℂ) * Complex.I = (((-(n : ℝ) * θ) : ℝ) : ℂ) * Complex.I := by
            push_cast; ring
          rw [this, Complex.norm_exp_ofReal_mul_I]
        rw [norm_mul, norm_mul, norm_pow, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR.le,
          Complex.norm_exp_ofReal_mul_I, hexp1, mul_one, mul_one]
      have hhas := intervalIntegral.hasSum_integral_of_dominated_convergence
        (fun k _ => ‖c k‖ * R ^ k)
        (fun k => (by fun_prop : Continuous (fun θ : ℝ => c k * ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ k *
          Complex.exp ((-(n : ℤ) : ℂ) * (θ : ℂ) * Complex.I))).aestronglyMeasurable)
        (fun k => Filter.Eventually.of_forall (fun θ _ => hdom k θ))
        (Filter.Eventually.of_forall (fun _ _ => hsummable_norm R hR.le))
        (intervalIntegrable_const (μ := volume) (a := 0) (b := 2 * Real.pi))
        (Filter.Eventually.of_forall (fun θ _ => hF_sum θ))
      rw [← hhas.tsum_eq, tsum_eq_single n]
      · have heq : (fun θ : ℝ => c n * ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ n *
            Complex.exp ((-(n : ℤ) : ℂ) * (θ : ℂ) * Complex.I)) =
            (fun _ => c n * (R : ℂ) ^ n) := by
          ext θ
          rw [mul_pow, ← Complex.exp_nat_mul]
          have hexp : Complex.exp ((n : ℂ) * ((θ : ℂ) * Complex.I)) *
              Complex.exp ((-(n : ℤ) : ℂ) * (θ : ℂ) * Complex.I) = 1 := by
            rw [← Complex.exp_add]
            have : (n : ℂ) * ((θ : ℂ) * Complex.I) + (-(n : ℤ) : ℂ) * (θ : ℂ) * Complex.I = 0 := by
              push_cast; ring
            rw [this, Complex.exp_zero]
          calc c n * ((R : ℂ) ^ n * Complex.exp ((n : ℂ) * ((θ : ℂ) * Complex.I))) *
                Complex.exp ((-(n : ℤ) : ℂ) * (θ : ℂ) * Complex.I)
              = c n * (R : ℂ) ^ n * (Complex.exp ((n : ℂ) * ((θ : ℂ) * Complex.I)) *
                Complex.exp ((-(n : ℤ) : ℂ) * (θ : ℂ) * Complex.I)) := by ring
            _ = c n * (R : ℂ) ^ n := by rw [hexp, mul_one]
        rw [heq, intervalIntegral.integral_const, sub_zero, Complex.real_smul]
        push_cast; ring
      · intro k hk
        have heq : (fun θ : ℝ => c k * ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ k *
            Complex.exp ((-(n : ℤ) : ℂ) * (θ : ℂ) * Complex.I)) =
            (fun θ : ℝ => (c k * (R : ℂ) ^ k) *
              Complex.exp ((((k : ℤ) - (n : ℤ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I)) := by
          ext θ
          rw [mul_pow, ← Complex.exp_nat_mul]
          calc c k * ((R : ℂ) ^ k * Complex.exp ((k : ℂ) * ((θ : ℂ) * Complex.I))) *
                Complex.exp ((-(n : ℤ) : ℂ) * (θ : ℂ) * Complex.I)
              = c k * (R : ℂ) ^ k * (Complex.exp ((k : ℂ) * ((θ : ℂ) * Complex.I)) *
                Complex.exp ((-(n : ℤ) : ℂ) * (θ : ℂ) * Complex.I)) := by ring
            _ = _ := by rw [← Complex.exp_add]; congr 2; push_cast; ring
        rw [heq, intervalIntegral.integral_const_mul, integral_exp_int_mul_I ((k : ℤ) - (n : ℤ))]
        have hne : (k : ℤ) - (n : ℤ) ≠ 0 := by omega
        simp [hne]
    have hconj_int : ∫ θ in (0 : ℝ)..(2 * Real.pi),
        starRingEnd ℂ (g ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) *
          Complex.exp ((-(n : ℤ) : ℂ) * (θ : ℂ) * Complex.I) = 0 := by
      have hF_sum : ∀ θ : ℝ,
          HasSum (fun k : ℕ => starRingEnd ℂ (c k * ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ k) *
              Complex.exp ((-(n : ℤ) : ℂ) * (θ : ℂ) * Complex.I))
            (starRingEnd ℂ (g ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) *
              Complex.exp ((-(n : ℤ) : ℂ) * (θ : ℂ) * Complex.I)) := by
        intro θ
        have h1 : HasSum (fun k : ℕ => starRingEnd ℂ (c k * ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ k))
            (starRingEnd ℂ (g ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))) :=
          (hhasSum _).map (starRingEnd ℂ) Complex.continuous_conj
        exact h1.mul_right _
      have hdom : ∀ k : ℕ, ∀ θ : ℝ,
          ‖starRingEnd ℂ (c k * ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ k) *
              Complex.exp ((-(n : ℤ) : ℂ) * (θ : ℂ) * Complex.I)‖ ≤ ‖c k‖ * R ^ k := by
        intro k θ
        have hexp1 : ‖Complex.exp ((-(n : ℤ) : ℂ) * (θ : ℂ) * Complex.I)‖ = 1 := by
          have : (-(n : ℤ) : ℂ) * (θ : ℂ) * Complex.I = (((-(n : ℝ) * θ) : ℝ) : ℂ) * Complex.I := by
            push_cast; ring
          rw [this, Complex.norm_exp_ofReal_mul_I]
        rw [norm_mul, RCLike.norm_conj, norm_mul, norm_pow, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg hR.le, Complex.norm_exp_ofReal_mul_I, hexp1, mul_one, mul_one]
      have hhas := intervalIntegral.hasSum_integral_of_dominated_convergence
        (fun k _ => ‖c k‖ * R ^ k)
        (fun k => (by fun_prop : Continuous (fun θ : ℝ => starRingEnd ℂ (c k * ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ k) *
          Complex.exp ((-(n : ℤ) : ℂ) * (θ : ℂ) * Complex.I))).aestronglyMeasurable)
        (fun k => Filter.Eventually.of_forall (fun θ _ => hdom k θ))
        (Filter.Eventually.of_forall (fun _ _ => hsummable_norm R hR.le))
        (intervalIntegrable_const (μ := volume) (a := 0) (b := 2 * Real.pi))
        (Filter.Eventually.of_forall (fun θ _ => hF_sum θ))
      rw [← hhas.tsum_eq]
      have hzero : ∀ k : ℕ,
          ∫ θ in (0 : ℝ)..(2 * Real.pi),
            starRingEnd ℂ (c k * ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ k) *
              Complex.exp ((-(n : ℤ) : ℂ) * (θ : ℂ) * Complex.I) = 0 := by
        intro k
        have heq : (fun θ : ℝ => starRingEnd ℂ (c k * ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ k) *
            Complex.exp ((-(n : ℤ) : ℂ) * (θ : ℂ) * Complex.I)) =
            (fun θ : ℝ => (starRingEnd ℂ (c k) * (R : ℂ) ^ k) *
              Complex.exp (((-((k : ℤ) + (n : ℤ)) : ℤ) : ℂ) * (θ : ℂ) * Complex.I)) := by
          ext θ
          rw [map_mul, map_pow, map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
          have hconj_e : starRingEnd ℂ ((θ : ℂ) * Complex.I) = -((θ : ℂ) * Complex.I) := by
            simp
          rw [hconj_e, mul_pow, ← Complex.exp_nat_mul]
          calc starRingEnd ℂ (c k) * ((R : ℂ) ^ k * Complex.exp ((k : ℂ) * -((θ : ℂ) * Complex.I))) *
                Complex.exp ((-(n : ℤ) : ℂ) * (θ : ℂ) * Complex.I)
              = starRingEnd ℂ (c k) * (R : ℂ) ^ k *
                  (Complex.exp ((k : ℂ) * -((θ : ℂ) * Complex.I)) *
                    Complex.exp ((-(n : ℤ) : ℂ) * (θ : ℂ) * Complex.I)) := by ring
            _ = _ := by rw [← Complex.exp_add]; congr 2; push_cast; ring
        rw [heq, intervalIntegral.integral_const_mul, integral_exp_int_mul_I (-((k : ℤ) + (n : ℤ)))]
        have hne : -((k : ℤ) + (n : ℤ)) ≠ 0 := by omega
        rw [if_neg hne, mul_zero]
      simp only [hzero, tsum_zero]
    have hsplit_re : (fun θ : ℝ => (((g ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))).re : ℝ) : ℂ) *
        Complex.exp ((-(n : ℤ) : ℂ) * (θ : ℂ) * Complex.I)) =
        (fun θ : ℝ => ((1 / 2 : ℂ) * (g ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
            Complex.exp ((-(n : ℤ) : ℂ) * (θ : ℂ) * Complex.I)) +
          (1 / 2 : ℂ) * (starRingEnd ℂ (g ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) *
            Complex.exp ((-(n : ℤ) : ℂ) * (θ : ℂ) * Complex.I)))) := by
      ext θ
      have hre_eq := Complex.re_eq_add_conj (g ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
      rw [hre_eq]; ring
    have hintA : IntervalIntegrable
        (fun θ : ℝ => (1 / 2 : ℂ) * (g ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
          Complex.exp ((-(n : ℤ) : ℂ) * (θ : ℂ) * Complex.I))) volume 0 (2 * Real.pi) :=
      ((hg.continuous.comp (by fun_prop)).mul (by fun_prop) |>.const_mul _).intervalIntegrable _ _
    have hintB : IntervalIntegrable
        (fun θ : ℝ => (1 / 2 : ℂ) * (starRingEnd ℂ (g ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) *
          Complex.exp ((-(n : ℤ) : ℂ) * (θ : ℂ) * Complex.I))) volume 0 (2 * Real.pi) :=
      (((Complex.continuous_conj.comp (hg.continuous.comp (by fun_prop))).mul
        (by fun_prop)).const_mul _).intervalIntegrable _ _
    rw [hsplit_re, intervalIntegral.integral_add hintA hintB,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hg_int, hconj_int]
    ring
  -- Deduce c n = 0 for all n ≥ 2
  have hc_zero : ∀ n : ℕ, 2 ≤ n → c n = 0 := by
    intro n hn
    by_contra hcn
    have hpos : 0 < ‖c n‖ := norm_pos_iff.mpr hcn
    -- For every R ≥ R₀, ‖c n‖ * R^2 ≤ ‖c n‖ * R^n ≤ 2 * (A * (R+4) * sqrt(R+4) - (c 0).re)
    have hkey : ∀ R : ℝ, R₀ ≤ R →
        ‖c n‖ * R ^ 2 ≤ 2 * (A * (R + 4) * Real.sqrt (R + 4) - (c 0).re) := by
      intro R hR
      have hR_pos : 0 < R := lt_of_lt_of_le (by linarith) hR
      have hR_ge1 : 1 ≤ R := le_trans hR₀ hR
      set M := A * (R + 4) * Real.sqrt (R + 4)
      have hM_int : ∫ θ in (0 : ℝ)..(2 * Real.pi),
          (M : ℂ) * Complex.exp ((-(n : ℤ) : ℂ) * (θ : ℂ) * Complex.I) = 0 := by
        have h := integral_exp_int_mul_I (-(n : ℤ))
        have hne : -(n : ℤ) ≠ 0 := by omega
        simp only [hne, ↓reduceIte, Int.cast_neg, Int.cast_natCast] at h
        rw [intervalIntegral.integral_const_mul]
        simp only [Int.cast_natCast, h, mul_zero]
      have hdiff_int : ∫ θ in (0 : ℝ)..(2 * Real.pi),
          (((M - (g ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))).re : ℝ) : ℂ) *
            Complex.exp ((-(n : ℤ) : ℂ) * (θ : ℂ) * Complex.I)) =
          -((Real.pi : ℂ) * c n * (R : ℂ) ^ n) := by
        have hfun : (fun θ : ℝ => (((M - (g ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))).re : ℝ) : ℂ) *
            Complex.exp ((-(n : ℤ) : ℂ) * (θ : ℂ) * Complex.I))) =
            (fun θ : ℝ => (M : ℂ) * Complex.exp ((-(n : ℤ) : ℂ) * (θ : ℂ) * Complex.I) -
              (((g ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))).re : ℝ) : ℂ) *
                Complex.exp ((-(n : ℤ) : ℂ) * (θ : ℂ) * Complex.I)) := by
          ext θ; push_cast; ring
        have hint1 : IntervalIntegrable
            (fun θ : ℝ => (M : ℂ) * Complex.exp ((-(n : ℤ) : ℂ) * (θ : ℂ) * Complex.I))
            volume 0 (2 * Real.pi) :=
          (by fun_prop : Continuous (fun θ : ℝ => (M : ℂ) * Complex.exp ((-(n : ℤ) : ℂ) * (θ : ℂ) * Complex.I))).intervalIntegrable _ _
        have hint2 : IntervalIntegrable
            (fun θ : ℝ => (((g ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))).re : ℝ) : ℂ) *
              Complex.exp ((-(n : ℤ) : ℂ) * (θ : ℂ) * Complex.I))
            volume 0 (2 * Real.pi) := by
          have hc1 : Continuous (fun θ : ℝ => g ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) :=
            hg.continuous.comp (by fun_prop)
          exact ((Complex.continuous_ofReal.comp (Complex.continuous_re.comp hc1)).mul
            (by fun_prop)).intervalIntegrable _ _
        rw [hfun, intervalIntegral.integral_sub hint1 hint2,
          hM_int, hint_re_pos R n hR_pos (by omega), zero_sub]
      have hnorm_lhs : ‖-((Real.pi : ℂ) * c n * (R : ℂ) ^ n)‖ = Real.pi * ‖c n‖ * R ^ n := by
        rw [norm_neg, norm_mul, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg Real.pi_pos.le, Real.norm_of_nonneg hR_pos.le]
      have hle_int : Real.pi * ‖c n‖ * R ^ n ≤
          ∫ θ in (0 : ℝ)..(2 * Real.pi), (M - (g ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))).re) := by
        rw [← hnorm_lhs, ← hdiff_int]
        calc ‖∫ θ in (0 : ℝ)..(2 * Real.pi),
              (((M - (g ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))).re : ℝ) : ℂ) *
                Complex.exp ((-(n : ℤ) : ℂ) * (θ : ℂ) * Complex.I))‖
            ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi),
              ‖(((M - (g ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))).re : ℝ) : ℂ) *
                Complex.exp ((-(n : ℤ) : ℂ) * (θ : ℂ) * Complex.I))‖ :=
              intervalIntegral.norm_integral_le_integral_norm (by positivity)
          _ = ∫ θ in (0 : ℝ)..(2 * Real.pi), (M - (g ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))).re) := by
              refine intervalIntegral.integral_congr (fun θ _ => ?_)
              have hz_norm : ‖(R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ = R := by
                rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hR_pos.le,
                  Complex.norm_exp_ofReal_mul_I, mul_one]
              have hnonneg : 0 ≤ M - (g ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))).re := by
                have := hbd _ (by rw [hz_norm]; exact hR)
                rw [hz_norm] at this; linarith
              have hexp1 : ‖Complex.exp ((-(n : ℤ) : ℂ) * (θ : ℂ) * Complex.I)‖ = 1 := by
                have : (-(n : ℤ) : ℂ) * (θ : ℂ) * Complex.I = (((-(n : ℝ) * θ) : ℝ) : ℂ) * Complex.I := by
                  push_cast; ring
                rw [this, Complex.norm_exp_ofReal_mul_I]
              rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hnonneg, hexp1, mul_one]
      have hint_val : ∫ θ in (0 : ℝ)..(2 * Real.pi),
          (M - (g ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))).re) =
          2 * Real.pi * (M - (c 0).re) := by
        have hint_g : IntervalIntegrable
            (fun θ : ℝ => (g ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))).re)
            volume 0 (2 * Real.pi) :=
          (Complex.continuous_re.comp (hg.continuous.comp (by fun_prop))).intervalIntegrable _ _
        rw [intervalIntegral.integral_sub intervalIntegrable_const hint_g,
            intervalIntegral.integral_const, sub_zero, smul_eq_mul, hint_re_zero R hR_pos]
        ring
      rw [hint_val] at hle_int
      have hpow_ge : R ^ 2 ≤ R ^ n := pow_le_pow_right₀ hR_ge1 hn
      have hpi_cancel : ‖c n‖ * R ^ n ≤ 2 * (M - (c 0).re) := by
        have hpi := Real.pi_pos
        nlinarith
      nlinarith
    -- Pick R large enough to contradict hkey!
    set R := max R₀ (max 16 (((8 * A + 2 * |(c 0).re| + 1) / ‖c n‖) ^ 2 + 1))
    have hR_geR0 : R₀ ≤ R := le_max_left _ _
    have hR_ge16 : 16 ≤ R := le_trans (le_max_left _ _) (le_max_right _ _)
    have hR_gt : ((8 * A + 2 * |(c 0).re| + 1) / ‖c n‖) ^ 2 < R := by
      have h1 : ((8 * A + 2 * |(c 0).re| + 1) / ‖c n‖) ^ 2 + 1 ≤ R :=
        le_trans (le_max_right _ _) (le_max_right _ _)
      linarith
    have hbdR := hkey R hR_geR0
    have hsqrt_le : Real.sqrt (R + 4) ≤ 2 * Real.sqrt R := by
      rw [show 2 * Real.sqrt R = Real.sqrt (4 * R) by
        rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by norm_num]]
      exact Real.sqrt_le_sqrt (by linarith)
    have hR4 : R + 4 ≤ 2 * R := by linarith
    have hrhs_le : 2 * (A * (R + 4) * Real.sqrt (R + 4) - (c 0).re) ≤
        (8 * A + 2 * |(c 0).re| + 1) * R * Real.sqrt R := by
      have h1 : A * (R + 4) * Real.sqrt (R + 4) ≤ 4 * A * R * Real.sqrt R := by
        have hmul : (R + 4) * Real.sqrt (R + 4) ≤ (2 * R) * (2 * Real.sqrt R) :=
          mul_le_mul hR4 hsqrt_le (Real.sqrt_nonneg _) (by linarith)
        nlinarith
      have h2 : -(c 0).re ≤ |(c 0).re| := neg_le_abs _
      have h3 : 1 ≤ R * Real.sqrt R := by
        have : 1 ≤ Real.sqrt R := by
          rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
        nlinarith
      nlinarith [abs_nonneg (c 0).re]
    have hsqrt_gt : (8 * A + 2 * |(c 0).re| + 1) / ‖c n‖ < Real.sqrt R := by
      have hnn : 0 ≤ (8 * A + 2 * |(c 0).re| + 1) / ‖c n‖ := by positivity
      rw [← Real.sqrt_sq hnn]
      exact Real.sqrt_lt_sqrt (by positivity) hR_gt
    have hstrict : (8 * A + 2 * |(c 0).re| + 1) * R * Real.sqrt R < ‖c n‖ * R ^ 2 := by
      have hmul : (8 * A + 2 * |(c 0).re| + 1) < ‖c n‖ * Real.sqrt R := by
        linarith [(div_lt_iff₀ hpos).mp hsqrt_gt]
      have hsq : Real.sqrt R * Real.sqrt R = R := Real.mul_self_sqrt (by linarith)
      have hposR : 0 < R * Real.sqrt R := mul_pos (by linarith) (Real.sqrt_pos.mpr (by linarith))
      have hstep : (8 * A + 2 * |(c 0).re| + 1) * (R * Real.sqrt R) <
          (‖c n‖ * Real.sqrt R) * (R * Real.sqrt R) :=
        mul_lt_mul_of_pos_right hmul hposR
      calc (8 * A + 2 * |(c 0).re| + 1) * R * Real.sqrt R
          = (8 * A + 2 * |(c 0).re| + 1) * (R * Real.sqrt R) := by ring
        _ < (‖c n‖ * Real.sqrt R) * (R * Real.sqrt R) := hstep
        _ = ‖c n‖ * R * (Real.sqrt R * Real.sqrt R) := by ring
        _ = ‖c n‖ * R ^ 2 := by rw [hsq]; ring
    linarith
  refine ⟨c 0, c 1, fun z => ?_⟩
  rw [← (hhasSum z).tsum_eq]
  rw [tsum_eq_sum (s := Finset.range 2) (fun k hk => ?_)]
  · simp [Finset.sum_range_succ]
  · simp only [Finset.mem_range, not_lt] at hk
    rw [hc_zero k hk, zero_mul]

/-! ### Part 6: Putting everything together to disprove `wp-hilbert-polya-conjecture` -/

private lemma factorial_beats_exp (C B : ℝ) (_hC : 0 < C) (hB : 1 ≤ B) :
    ∃ n : ℕ, 2 ≤ n ∧ C * B ^ n < ((n - 1).factorial : ℝ) := by
  -- For m ≥ M := ⌈2 * B⌉₊ + 1, (m)! / B^m grows by at least 2 at each step
  set M := ⌈2 * B⌉₊ + 2
  have hM_ge2 : 2 ≤ M := Nat.le_add_left 2 _
  have hM_gt : 2 * B ≤ (M : ℝ) := by
    have : 2 * B ≤ (⌈2 * B⌉₊ : ℝ) := Nat.le_ceil _
    have : (M : ℝ) = (⌈2 * B⌉₊ : ℝ) + 2 := by simp [M]
    linarith
  have hstep : ∀ k : ℕ, (2 : ℝ) ^ k * (((M - 1).factorial : ℝ) / B ^ M) ≤
      (((M + k - 1).factorial : ℝ) / B ^ (M + k)) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have h1 : M + (k + 1) - 1 = (M + k - 1) + 1 := by omega
      rw [h1, Nat.factorial_succ, Nat.cast_mul, pow_succ, show M + (k + 1) = (M + k) + 1 by omega,
        pow_succ]
      have hfac_ge : 2 * B ≤ (((M + k - 1) + 1 : ℕ) : ℝ) := by
        have : M ≤ (M + k - 1) + 1 := by omega
        exact le_trans hM_gt (by exact_mod_cast this)
      have hdiv_ge : (2 : ℝ) ≤ (((M + k - 1) + 1 : ℕ) : ℝ) / B :=
        (le_div_iff₀ (by linarith)).mpr hfac_ge
      calc (2 : ℝ) ^ k * 2 * (((M - 1).factorial : ℝ) / B ^ M)
          = 2 * ((2 : ℝ) ^ k * (((M - 1).factorial : ℝ) / B ^ M)) := by ring
        _ ≤ ((((M + k - 1) + 1 : ℕ) : ℝ) / B) * (((M + k - 1).factorial : ℝ) / B ^ (M + k)) :=
            mul_le_mul hdiv_ge ih (by positivity) (by positivity)
        _ = (((M + k - 1) + 1 : ℕ) : ℝ) * ((M + k - 1).factorial : ℝ) / (B ^ (M + k) * B) := by ring
  have hbase_pos : 0 < ((M - 1).factorial : ℝ) / B ^ M := by
    have : (0 : ℝ) < (M - 1).factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
    positivity
  obtain ⟨k, hk⟩ := exists_nat_gt (C / (((M - 1).factorial : ℝ) / B ^ M))
  have h2k : (k : ℝ) < (2 : ℝ) ^ k := by
    have : k < 2 ^ k := Nat.lt_two_pow_self
    exact_mod_cast this
  refine ⟨M + k, by omega, ?_⟩
  have hlt : C < (2 : ℝ) ^ k * (((M - 1).factorial : ℝ) / B ^ M) := by
    have h1 : C / (((M - 1).factorial : ℝ) / B ^ M) < (2 : ℝ) ^ k := lt_trans hk h2k
    exact (div_lt_iff₀ hbase_pos).mp h1
  have hle := hstep k
  have hcomb : C < (((M + k - 1).factorial : ℝ) / B ^ (M + k)) := lt_of_lt_of_le hlt hle
  exact (lt_div_iff₀ (by positivity)).mp hcomb

private lemma disproof_main :
    ¬ (∃ (E : Type) (iE : NormedAddCommGroup E) (ipE : InnerProductSpace ℂ E)
        (hc : CompleteSpace E), @HasHilbertPolyaSpectrum E iE ipE hc) := by
  rintro ⟨E, iE, ipE, hc, hHP⟩
  obtain ⟨M, hM_nn, hM_bd⟩ := @hilbertPolyaSpectrum_bounded_of_has E iE ipE hc hHP
  -- All zeros of xi lie in the compact box [0, 1] × [-M, M] ∩ riemannZetaZeros, hence finite!
  let box : Set ℂ := {z : ℂ | 0 ≤ z.re ∧ z.re ≤ 1 ∧ -M ≤ z.im ∧ z.im ≤ M}
  have hbox_compact : IsCompact box := by
    have heq : box = Complex.equivRealProdCLM.symm '' (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (-M) M) := by
      ext z
      simp only [box, mem_ofPred_eq, mem_image, mem_prod, mem_Icc]
      constructor
      · rintro ⟨h1, h2, h3, h4⟩
        refine ⟨(z.re, z.im), ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, ?_⟩
        exact Complex.ext (by simp) (by simp)
      · rintro ⟨⟨x, y⟩, ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, rfl⟩
        simp [h1, h2, h3, h4]
    rw [heq]
    exact (isCompact_Icc.prod isCompact_Icc).image Complex.equivRealProdCLM.symm.continuous
  have hfin : (box ∩ riemannZetaZeros).Finite := hbox_compact.inter_riemannZetaZeros_finite
  let F : Finset ℂ := hfin.toFinset
  have hF_cov : ∀ z : ℂ, xi z = 0 → z ∈ F := by
    intro z hz
    have hnt := xi_eq_zero_mem_nontrivial hz
    rw [Set.Finite.mem_toFinset]
    refine ⟨?_, hnt.1⟩
    have him := abs_le.mp (hM_bd z hnt)
    exact ⟨hnt.2.1.le, hnt.2.2.le, him.1, him.2⟩
  have hxi0 : ∃ w : ℂ, xi w ≠ 0 := ⟨0, by rw [xi_zero]; norm_num⟩
  obtain ⟨P, G, hP_monic, hG_diff, hG_ne, hxi_eq⟩ := factor_zeros F xi differentiable_xi hxi0 hF_cov
  obtain ⟨g, hg_diff, hG_exp⟩ := exists_entire_log hG_diff hG_ne
  obtain ⟨A, hA_pos, hxi_ub⟩ := xi_upper_bound
  -- For large ‖z‖, ‖P.eval z‖ ≥ 1, so ‖G z‖ ≤ ‖xi z‖ and Re(g z) ≤ A (‖z‖ + 4) √(‖z‖ + 4)
  have hP_large : ∃ R₀ : ℝ, 1 ≤ R₀ ∧ ∀ z : ℂ, R₀ ≤ ‖z‖ → 1 ≤ ‖P.eval z‖ := by
    -- If P.natDegree = 0, P = 1; otherwise leading term z^d dominates lower terms
    by_cases hd : P.natDegree = 0
    · have hP1 : P = 1 := Polynomial.eq_one_of_monic_natDegree_zero hP_monic hd
      refine ⟨1, le_rfl, fun z _ => by simp [hP1]⟩
    · set d := P.natDegree
      have hd_pos : 1 ≤ d := Nat.pos_of_ne_zero hd
      set S := ∑ k ∈ Finset.range d, ‖P.coeff k‖
      refine ⟨max 2 (S + 2), le_trans (by norm_num) (le_max_left _ _), fun z hz => ?_⟩
      have hz2 : 2 ≤ ‖z‖ := le_trans (le_max_left _ _) hz
      have hzS : S + 2 ≤ ‖z‖ := le_trans (le_max_right _ _) hz
      have hz1 : 1 ≤ ‖z‖ := by linarith
      have heval : P.eval z = z ^ d + ∑ k ∈ Finset.range d, P.coeff k * z ^ k := by
        rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, hP_monic.coeff_natDegree, one_mul,
          add_comm]
      have hlow : ‖∑ k ∈ Finset.range d, P.coeff k * z ^ k‖ ≤ S * ‖z‖ ^ (d - 1) := by
        calc ‖∑ k ∈ Finset.range d, P.coeff k * z ^ k‖
            ≤ ∑ k ∈ Finset.range d, ‖P.coeff k * z ^ k‖ := norm_sum_le _ _
          _ ≤ ∑ k ∈ Finset.range d, ‖P.coeff k‖ * ‖z‖ ^ (d - 1) := by
              refine Finset.sum_le_sum (fun k hk => ?_)
              rw [norm_mul, norm_pow]
              have hkd : k ≤ d - 1 := by simp only [Finset.mem_range] at hk; omega
              exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hz1 hkd) (norm_nonneg _)
          _ = S * ‖z‖ ^ (d - 1) := (Finset.sum_mul _ _ _).symm
      have htri : ‖z‖ ^ d - S * ‖z‖ ^ (d - 1) ≤ ‖P.eval z‖ := by
        rw [heval]
        have := norm_sub_norm_le (z ^ d) (-(∑ k ∈ Finset.range d, P.coeff k * z ^ k))
        rw [sub_neg_eq_add, norm_neg, norm_pow] at this
        linarith
      have hpow_split : ‖z‖ ^ d = ‖z‖ * ‖z‖ ^ (d - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hd_pos]
      have hpow_ge1 : 1 ≤ ‖z‖ ^ (d - 1) := one_le_pow₀ hz1
      rw [hpow_split] at htri
      nlinarith
  obtain ⟨R₀, hR₀_ge1, hP_ge1⟩ := hP_large
  have hre_bd : ∀ z : ℂ, R₀ ≤ ‖z‖ → (g z).re ≤ A * (‖z‖ + 4) * Real.sqrt (‖z‖ + 4) := by
    intro z hz
    have hGe : ‖G z‖ = Real.exp (g z).re := by rw [hG_exp z, Complex.norm_exp]
    have hGle : ‖G z‖ ≤ ‖xi z‖ := by
      have h1 : ‖xi z‖ = ‖P.eval z‖ * ‖G z‖ := by rw [hxi_eq z, norm_mul]
      rw [h1]
      exact le_mul_of_one_le_left (norm_nonneg _) (hP_ge1 z hz)
    have hexp_le : Real.exp (g z).re ≤ Real.exp (A * (‖z‖ + 4) * Real.sqrt (‖z‖ + 4)) := by
      rw [← hGe]; exact le_trans hGle (hxi_ub z)
    exact Real.exp_le_exp.mp hexp_le
  obtain ⟨c₀, c₁, hg_lin⟩ := entire_linear_of_re_bound hg_diff hA_pos hR₀_ge1 hre_bd
  -- Contradict super-exponential lower bound at s = 2 * n!
  set CP := ∑ k ∈ Finset.range (P.natDegree + 1), ‖P.coeff k‖
  set C₀ := (CP + 1) * Real.exp ‖c₀‖
  set B₀ := Real.pi * Real.exp (2 * ‖c₁‖ + P.natDegree + 2)
  have hC0_pos : 0 < C₀ := by positivity
  have hB0_ge1 : 1 ≤ B₀ := by
    have hpi : 1 ≤ Real.pi := by linarith [Real.pi_gt_three]
    have hexp : 1 ≤ Real.exp (2 * ‖c₁‖ + P.natDegree + 2) := Real.one_le_exp (by positivity)
    nlinarith
  obtain ⟨n, hn2, hcontra⟩ := factorial_beats_exp C₀ B₀ hC0_pos hB0_ge1
  have hlow := xi_lower_bound_even n hn2
  have hup : ‖xi ((2 * n : ℕ) : ℂ)‖ ≤ C₀ * (Real.exp (2 * ‖c₁‖ + P.natDegree + 2)) ^ n := by
    rw [hxi_eq, hG_exp, hg_lin, norm_mul, Complex.norm_exp]
    have hP_bd : ‖P.eval ((2 * n : ℕ) : ℂ)‖ ≤ (CP + 1) * (2 * (n : ℝ)) ^ P.natDegree := by
      rw [Polynomial.eval_eq_sum_range]
      have hn1 : (1 : ℝ) ≤ 2 * (n : ℝ) := by
        have h2n : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
        linarith
      calc ‖∑ k ∈ Finset.range (P.natDegree + 1), P.coeff k * ((2 * n : ℕ) : ℂ) ^ k‖
          ≤ ∑ k ∈ Finset.range (P.natDegree + 1), ‖P.coeff k * ((2 * n : ℕ) : ℂ) ^ k‖ := norm_sum_le _ _
        _ ≤ ∑ k ∈ Finset.range (P.natDegree + 1), ‖P.coeff k‖ * (2 * (n : ℝ)) ^ P.natDegree := by
            refine Finset.sum_le_sum (fun k hk => ?_)
            rw [norm_mul, norm_pow, Complex.norm_natCast, Nat.cast_mul, Nat.cast_ofNat]
            have hkd : k ≤ P.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
            exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hn1 hkd) (norm_nonneg _)
        _ = CP * (2 * (n : ℝ)) ^ P.natDegree := (Finset.sum_mul _ _ _).symm
        _ ≤ (CP + 1) * (2 * (n : ℝ)) ^ P.natDegree := by gcongr; linarith
    have hpow_exp : (2 * (n : ℝ)) ^ P.natDegree ≤ Real.exp (((P.natDegree : ℝ) + 2) * n) := by
      have h2n_le : 2 * (n : ℝ) ≤ Real.exp (n : ℝ) := by
        have hsum := Real.sum_le_exp_of_nonneg (Nat.cast_nonneg (α := ℝ) n) 3
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, zero_add] at hsum
        nlinarith
      have h4 : (2 * (n : ℝ)) ^ P.natDegree ≤ (Real.exp (n : ℝ)) ^ P.natDegree :=
        pow_le_pow_left₀ (by positivity) h2n_le P.natDegree
      rw [← Real.exp_nat_mul] at h4
      exact le_trans h4 (Real.exp_le_exp.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) n]))
    have hre_le : (c₀ + c₁ * ((2 * n : ℕ) : ℂ)).re ≤ ‖c₀‖ + 2 * ‖c₁‖ * n := by
      have h1 : (c₀ + c₁ * ((2 * n : ℕ) : ℂ)).re ≤ ‖c₀ + c₁ * ((2 * n : ℕ) : ℂ)‖ := Complex.re_le_norm _
      have h2 : ‖c₀ + c₁ * ((2 * n : ℕ) : ℂ)‖ ≤ ‖c₀‖ + ‖c₁‖ * (2 * (n : ℝ)) := by
        calc ‖c₀ + c₁ * ((2 * n : ℕ) : ℂ)‖
            ≤ ‖c₀‖ + ‖c₁ * ((2 * n : ℕ) : ℂ)‖ := norm_add_le _ _
          _ = ‖c₀‖ + ‖c₁‖ * (2 * (n : ℝ)) := by rw [norm_mul, Complex.norm_natCast]; push_cast; rfl
      linarith
    calc ‖P.eval ((2 * n : ℕ) : ℂ)‖ * Real.exp (c₀ + c₁ * ((2 * n : ℕ) : ℂ)).re
        ≤ ((CP + 1) * Real.exp (((P.natDegree : ℝ) + 2) * n)) * Real.exp (‖c₀‖ + 2 * ‖c₁‖ * n) := by
          apply mul_le_mul (le_trans hP_bd (mul_le_mul_of_nonneg_left hpow_exp (by positivity)))
            (Real.exp_le_exp.mpr hre_le) (Real.exp_pos _).le (by positivity)
      _ = C₀ * Real.exp ((2 * ‖c₁‖ + P.natDegree + 2) * n) := by
          dsimp only [C₀]
          rw [mul_assoc (CP + 1), ← Real.exp_add, mul_assoc (CP + 1), ← Real.exp_add]
          congr 2; ring
      _ = C₀ * (Real.exp (2 * ‖c₁‖ + P.natDegree + 2)) ^ n := by
          rw [← Real.exp_nat_mul]; congr 2; ring
  have hfinal : ((n - 1).factorial : ℝ) ≤ C₀ * B₀ ^ n := by
    have hpi_pos : 0 < Real.pi ^ n := by positivity
    have h1 : ((n - 1).factorial : ℝ) / Real.pi ^ n ≤
        C₀ * (Real.exp (2 * ‖c₁‖ + P.natDegree + 2)) ^ n := le_trans hlow hup
    have h2 := (div_le_iff₀ hpi_pos).mp h1
    calc ((n - 1).factorial : ℝ)
        ≤ C₀ * (Real.exp (2 * ‖c₁‖ + P.natDegree + 2)) ^ n * Real.pi ^ n := h2
      _ = C₀ * B₀ ^ n := by dsimp only [B₀]; rw [mul_pow]; ring
  linarith

end OMA.P_wp_hilbert_polya_conjecture

theorem OMA.disproof : ¬ (type_of% @OMA.S_wp_hilbert_polya_conjecture.main) :=
  OMA.P_wp_hilbert_polya_conjecture.disproof_main
